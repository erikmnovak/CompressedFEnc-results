module JW
const Mat=Vector{UInt64}
const Arcs=Dict{Tuple{Int,Int},Mat}
id(d)=UInt64[UInt64(1)<<(i-1) for i=1:d]
function arc!(A,i,j,M)
    @assert get!(A,(i,j),M)==M
end
# Process each row in increasing x. An earlier free generator never becomes
# free again once it is a pivot. Reduce every pivot term in every input column.
function grid(p)
    X,Y=p.nx,p.ny
    perm=sortperm(p.generators)
    ren=invperm(perm)
    G=p.generators[perm]
    R=sortperm(p.relations)
    labels=zeros(Int,X+1,Y+1)
    basis=Vector{Int}[]
    A=Arcs()
    for y=0:Y
        piv=Dict{Int,BitSet}();free=BitSet()
        a=b=1
        for x=0:X
            while a<=length(G) && first(G[a])==x
                last(G[a])<=y && push!(free,a)
                a+=1
            end
            while b<=length(R) && first(p.relations[R[b]])==x
                r=R[b];b+=1
                last(p.relations[r])<=y || continue
                B=BitSet(ren[p.columns[r]])
                while !isempty(B)
                    t=last(B)
                    if haskey(piv,t)
                        symdiff!(B,piv[t])
                    else
                        @assert t in free
                        delete!(free,t);piv[t]=B;break
                    end
                end
            end
            bs=collect(free)
            @assert length(bs)<=64
            function reduce_map(old)
                M=Mat()
                for j in old
                    u=UInt64(0);B=BitSet([j])
                    while !isempty(B)
                        t=last(B)
                        if haskey(piv,t)
                            symdiff!(B,piv[t])
                        else
                            @assert t in free
                            u ⊻= UInt64(1)<<(searchsortedfirst(bs,t)-1)
                            delete!(B,t)
                        end
                    end
                    push!(M,u)
                end
                M
            end
            if x==0 || bs!=last(basis)
                push!(basis,bs)
                x==0 || arc!(A,length(basis)-1,length(basis),reduce_map(basis[end-1]))
            end
            labels[x+1,y+1]=length(basis)
            if y>0
                src=labels[x+1,y]
                arc!(A,src,length(basis),reduce_map(basis[src]))
            end
        end
    end
    length.(basis),A,labels
end
@inline function act(M,w)
    v=zero(UInt64)
    while w!=0
        v ⊻= M[trailing_zeros(w)+1]
        w &= w-1
    end
    v
end
compose(B,A)=UInt64[act(B,w) for w in A]
function agrees(C,t,B,A)
    for q in eachindex(A)
        act(B,A[q])==(t==0 ? zero(UInt64) : C.maps[t][q]) || return false
    end
    true
end
struct Closure
    up::Vector{BitVector}
    dn::Vector{BitVector}
    into::Vector{Vector{Int}}
    out::Vector{Vector{Int}}
    loc::Matrix{Int32}
    maps::Vector{Mat}
end
function record!(C,i,j,M)
    h=C.loc[i,j]
    if h!=0
        @assert M==C.maps[h]
    elseif !all(iszero,M)
        push!(C.maps,M);C.loc[i,j]=length(C.maps)
        push!(C.into[j],i);push!(C.out[i],j)
    end
end
function closegraph(d,A)
    n=length(d)
    C=Closure([falses(n) for i=1:n],[falses(n) for i=1:n],[Int[] for i=1:n],[Int[] for i=1:n],zeros(Int32,n,n),Mat[])
    adj=[Int[] for i=1:n];indeg=zeros(Int,n)
    for ((i,j),M) in A
        @assert length(M)==d[i] && (d[j]==64 || all(w->w>>d[j]==0,M))
        if i==j
            @assert M==id(d[i])
        else
            push!(adj[i],j);indeg[j]+=1
        end
    end
    order=findall(iszero,indeg)
    for i in order,j in adj[i]
        indeg[j]-=1
        indeg[j]==0 && push!(order,j)
    end
    @assert length(order)==n
    for i in Iterators.reverse(order)
        C.up[i][i]=true;record!(C,i,i,id(d[i]))
        for j in adj[i]
            C.up[i] .|= C.up[j]
            M=A[(i,j)]
            for k in C.out[j]
                B=C.maps[C.loc[j,k]]
                if C.loc[i,k]!=0
                    @assert agrees(C,C.loc[i,k],B,M)
                else
                    record!(C,i,k,compose(B,M))
                end
            end
        end
        # Every route to k begins at one of these j. A zero continuation
        # from j must agree with any other, possibly nonzero, route from i.
        for j in adj[i], k in C.out[i]
            if C.up[j][k]
                @assert C.loc[j,k]!=0
                @assert agrees(C,C.loc[i,k],C.maps[C.loc[j,k]],A[(i,j)])
            end
        end
        for k in findall(C.up[i]);C.dn[k][i]=true;end
    end
    C
end
@inline function same(C,a,b)
    a==b || (a!=0 && b!=0 && C.maps[a]==C.maps[b])
end
function compatible(C,x,y)
    for s in C.into[x]
        C.dn[y][s] && !same(C,C.loc[s,x],C.loc[s,y]) && return false
    end
    for t in C.out[x]
        C.up[y][t] && !same(C,C.loc[x,t],C.loc[y,t]) && return false
    end
    true
end
# s<=x and y<=t. If s<=y or x<=t, agreement already follows from
# compatibility. Check all remaining nonzero direct maps and all potentially
# nonzero products, including products which must vanish.
function cross(C,x,y)
    for s in findall(C.dn[x] .& .!C.dn[y])
        for t in C.out[s]
            C.up[y][t] && !C.up[x][t] && (C.loc[s,x]==0 || C.loc[y,t]==0) && return false
        end
    end
    for s in C.into[x]
        C.dn[y][s] && continue
        for t in C.out[y]
            C.up[x][t] && continue
            if C.up[s][t]
                agrees(C,C.loc[s,t],C.maps[C.loc[y,t]],C.maps[C.loc[s,x]]) || return false
            end
        end
    end
    true
end
function connect!(C,x,y)
    C.up[x][y] && return
    for s in C.into[x], t in C.out[y]
        C.up[s][t] && continue
        record!(C,s,t,compose(C.maps[C.loc[y,t]],C.maps[C.loc[s,x]]))
    end
    for s in findall(C.dn[x]);C.up[s] .|= C.up[y];end
    for t in findall(C.up[y]);C.dn[t] .|= C.dn[x];end
end
function mergeable(C,x,y,live)
    if C.up[x][y] || C.up[y][x]
        a,b=C.up[x][y] ? (x,y) : (y,x)
        C.loc[a,b]==0 && !isempty(C.out[a]) && return false
        for k in findall(C.up[a])
            live[k] && k!=a && k!=b && C.dn[b][k] && return false
        end
    end
    compatible(C,x,y) && compatible(C,y,x) && cross(C,x,y) && cross(C,y,x)
end
function verify(d,A,owner)
    D=fill(-1,maximum(owner));B=Arcs()
    for i in eachindex(d)
        j=owner[i];@assert D[j] in (-1,d[i]);D[j]=d[i]
    end
    @assert minimum(D)>=0
    for ((i,j),M) in A;arc!(B,owner[i],owner[j],M);end
    C=closegraph(D,B)
    length(D),length(B),sum(count,C.up)
end
end
