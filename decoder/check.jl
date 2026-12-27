# Test one omitted equality, or two proposals from a common group, on the
# original ranked presentation. The search is for an obstruction, not for a
# small encoding. No expanded grid or preselected sample is needed.
module Check
include("direct.jl")
include("reader.jl")
const Pt=Tuple{Int,Int}
const Vec=Set{Int}
const Basis=Dict{Int,Vec}
const Graph=Dict{Int,Tuple{Vec,Vec}}
le(a,b)=a[1]<=b[1] && a[2]<=b[2]
sup(a,b)=(max(a[1],b[1]),max(a[2],b[2]))

struct Space
    names::Vector{Int}
    pivots::Basis
end
function space(p,x)
    pivots=Basis()
    for j in eachindex(p.relations)
        le(p.relations[j],x) || continue
        v=Vec(p.columns[j])
        while !isempty(v)
            k=maximum(v)
            if !haskey(pivots,k)
                pivots[k]=v
                break
            end
            symdiff!(v,pivots[k])
        end
    end
    Space([j for (j,a) in pairs(p.generators) if le(a,x) && !haskey(pivots,j)],pivots)
end
function project(A,v)
    w=copy(v); out=Vec()
    while !isempty(w)
        k=maximum(w)
        if haskey(A.pivots,k)
            symdiff!(w,A.pivots[k])
        else
            push!(out,pop!(w,k))
        end
    end
    out
end

# Eliminate in the first coordinate of the graph of a linear map, recording
# the same operations in the second. Both arguments are consumed.
function reducepair!(B,u,v)
    while !isempty(u)
        k=maximum(u)
        haskey(B,k) || break
        a,b=B[k]
        symdiff!(u,a); symdiff!(v,b)
    end
    u,v
end
function apply(B,u)
    z,w=reducepair!(B,copy(u),Vec())
    @assert isempty(z)
    w
end

# A surviving generator g at a must have the same image as its proposed
# identification at b when both are sent to z = grade(g) join b. Determine
# the affine space of possible columns by elimination over F2.
function columns(V,p,g,b)
    Z=V(sup(p.generators[g],b))
    B=Graph(); kernel=Vec[]
    for i in V(b).names
        y,v=reducepair!(B,project(Z,Vec([i])),Vec([i]))
        if isempty(y)
            push!(kernel,v)
        else
            B[maximum(y)]=(y,v)
        end
    end
    y,v=reducepair!(B,project(Z,Vec([g])),Vec())
    isempty(y) ? (v,kernel) : nothing
end

# Enumerate only independent columns and keep the inverse at the same time.
# Returning true stops at the first choice that passes all remaining tests.
function choices(accept,V,p,a,b)
    idx=V(a).names
    families=[columns(V,p,g,b) for g in idx]
    any(isnothing,families) && return false
    F=Graph(); R=Graph()
    function extend(j)
        j>length(idx) && return accept(F,R)
        g=idx[j]; v,K=families[j]
        for mask in big(0):((big(1)<<length(K))-1)
            w=copy(v)
            for i in eachindex(K)
                isodd(mask>>(i-1)) && symdiff!(w,K[i])
            end
            u,t=reducepair!(R,copy(w),Vec([g]))
            isempty(u) && continue
            k=maximum(u)
            R[k]=(u,t);F[g]=(Vec([g]),w)
            extend(j+1) && return true
            delete!(R,k);delete!(F,g)
        end
        false
    end
    extend(1)
end

# A generator born at h gives a vector at every reachable endpoint.
# Propagate through original comparisons and the proposed identifications.
# Two routes to one endpoint must agree. Two routes ending at distinct
# grades must also agree at their join, including the original grade h.
function consistent(V,p,pts,moves)
    for (g,h) in pairs(p.generators)
        any(a->le(h,a),pts) || continue
        values=Dict{Pt,Vec}(h=>project(V(h),Vec([g])))
        queue=Pt[h]
        for a in queue
            for b in pts
                le(a,b) || continue
                z=project(V(b),values[a])
                if !haskey(values,b)
                    values[b]=z; push!(queue,b)
                elseif values[b]!=z
                    return false
                end
            end
            for (s,b,M) in moves
                s==a || continue
                z=apply(M,values[a])
                if !haskey(values,b)
                    values[b]=z;push!(queue,b)
                elseif values[b]!=z
                    return false
                end
            end
        end
        for i in eachindex(queue),j=1:i-1
            x,y=queue[i],queue[j]
            Z=V(sup(x,y))
            project(Z,values[x])==project(Z,values[y]) || return false
        end
    end
    true
end

# For a comparison of labels label(a) <= label(b), a single pivot cut
# with head <= a and tail >= b gives the failed inclusion in Section 7.7.
function cut(H,a,b)
    for (i,l,t) in H
        b[1]<abs(i)<=a[1] && l<=a[2] && b[2]<t && return (Int(i),Int(l),Int(t)-1)
    end
    nothing
end
function problem(p,H,K)
    cache=Dict{Pt,Space}()
    V(x)=get!(() -> space(p,x),cache,x)
    function test(pairs)
        @assert 1<=length(pairs)<=2
        pts=unique(Pt[x for ab in pairs for x in ab])
        @assert all(a->le((0,0),a) && le(a,(p.nx,p.ny)),pts)
        n=length(pts)
        reach=[le(a,b) || (a,b) in pairs || (b,a) in pairs for a in pts,b in pts]
        for k=1:n,i=1:n,j=1:n
            reach[i,j]|=reach[i,k] && reach[k,j]
        end
        for i=1:n,j=1:n
            i==j && continue
            reach[i,j] || continue
            a,b=pts[i],pts[j]
            c=cut(H,a,b)
            c===nothing || return "x pivot $c contradicts the forced comparison $a to $b"
            c=cut(K,reverse(a),reverse(b))
            c===nothing || return "y pivot $c contradicts the forced comparison $a to $b"
            if reach[j,i] && length(V(a).names)!=length(V(b).names)
                return "different dimensions at $a and $b"
            end
        end
        ranks=Dict{Pt,Tuple{Int,Pt,Pt}}()
        for i=1:n,j=1:n
            a,b=pts[i],pts[j]
            le(a,b) || continue
            key=(findfirst(k->reach[i,k] && reach[k,i],1:n),findfirst(k->reach[j,k] && reach[k,j],1:n))
            B=Graph()
            for g in V(a).names
                z,_=reducepair!(B,project(V(b),Vec([g])),Vec())
                isempty(z) || (B[maximum(z)]=(z,Vec()))
            end
            d=length(B)
            r,x,y=get!(ranks,key,(d,a,b))
            d==r || return "rank $d from $a to $b differs from rank $r from $x to $y"
        end
        moves=Tuple{Pt,Pt,Graph}[]
        function visit(i)
            i>length(pairs) && return true
            a,b=pairs[i]
            choices(V,p,a,b) do F,R
                push!(moves,(a,b,F),(b,a,R))
                ok=consistent(V,p,pts,moves) && visit(i+1)
                pop!(moves);pop!(moves)
                ok
            end
        end
        visit(1) ? nothing : "no choice of isomorphisms passes the generator comparisons"
    end
    test
end

# Check the two hypotheses of the counting lemma directly on exported grades.
# This optional check visits every pair and can be expensive on large samples.
function cover(check,p,r,sample,groups)
    X=[(num(t,"x"),num(t,"y")) for t in table(sample)]
    A=Set(X)
    @assert length(A)==length(X) && all(a->le((0,0),a) && le(a,(p.nx,p.ny)),A)
    lists=Dict{Int,Set{Tuple{Pt,Pt}}}()
    for t in table(groups)
        a=(num(t,"x"),num(t,"y")); b=(num(t,"u"),num(t,"v"))
        @assert a!=b && a in A && b in A
        push!(get!(lists,num(t,"group"),Set{Tuple{Pt,Pt}}()),minmax(a,b))
    end
    @assert length(X)-length(lists)>=num(r,"L")
    proposals=Set{Tuple{Pt,Pt}}()
    joint=omitted=0
    for group in values(lists)
        G=collect(group)
        union!(proposals,G)
        for i in eachindex(G),j in 1:i-1
            check([G[i],G[j]])===nothing && error("Unproved incompatibility: $(G[i]), $(G[j])")
            joint+=1
        end
    end
    for i in eachindex(X),j in 1:i-1
        ab=minmax(X[i],X[j])
        ab in proposals && continue
        check([ab])===nothing && error("Unproved exclusion: $ab")
        omitted+=1
    end
    println("Checked $omitted omitted pairs and $joint incompatibilities.")
    println("Grades = ",length(X),", groups = ",length(lists),". Certified lower bound = ",length(X)-length(lists),".")
end

function main(args)
    full=length(args)==4 && args[2]=="--cover"
    full || length(args) in (5,9) || error("julia decoder/check.jl FILE x y u v [x2 y2 u2 v2]\n       julia decoder/check.jl FILE --cover grades.csv groups.csv")
    r=only(filter(a->a["file"]==args[1],index()))
    root=get(ENV,"COMPRESSEDFENC_DATA",joinpath(@__DIR__,".."))
    p,H,K=loadgrid(root,r,nothing)
    check=problem(p,H,K)
    full && return cover(check,p,r,args[3],args[4])
    a=parse.(Int,args[2:end])
    proposals=[((a[i],a[i+1]),(a[i+2],a[i+3])) for i=1:4:length(a)]
    result=check(proposals)
    println(result===nothing ? "No exclusion found." : "Excluded by "*result*".")
end
end
if abspath(PROGRAM_FILE)==@__FILE__
    Check.main(ARGS)
end
