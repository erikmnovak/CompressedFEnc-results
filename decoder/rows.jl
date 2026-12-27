module Rows
# Each horizontal interval is named by the leading generator of its vector.
module Both
import ...Direct.Marks as E
struct Bars
    starts::Vector{Int}
    ids::Vector{Vector{Int}}
    dim::Vector{Int}
    birth::Vector{Int}
    death::Vector{Int}
    basis::Vector{Vector{E.Item}}
end
function bars(P,gi,ix,ri,y,lim)
    X=P.nx;G=P.generators;R=P.relations
    b=zeros(Int,length(G));d=fill(X+1,length(G))
    U=[E.Item[] for _ in G];w=E.Work(length(G))
    for k in ri
        x,t=R[k];t>y && continue
        for i in P.columns[k]
            z=ix[i];E.change!(w,E.bucket(z),E.mask(z))
        end
        while true
            z=E.pivot(w);z==0 && break
            if d[z]>X
                d[z]=x;U[z]=E.take!(w,U[z]);break
            end
            for (j,u) in U[z];E.change!(w,j,u);end
        end
    end
    events=Tuple{Int,Int}[]
    for (i,g) in enumerate(gi)
        x,t=G[g];t>y && continue
        b[i]=x
        d[i]==X+1 && push!(U[i],(E.bucket(i),E.mask(i)))
        @assert x<=d[i]
        x==d[i] && continue
        push!(events,(x,i))
        d[i]<=X && push!(events,(d[i],-i))
    end
    sort!(events)
    starts=[0];ids=[Int[]];dim=[0];cur=Set{Int}()
    for k=1:length(events)
        x,i=events[k]
        if i>0;push!(cur,i);else;delete!(cur,-i);end
        if k==length(events) || events[k+1][1]!=x
            push!(starts,x);push!(dim,length(cur))
            push!(ids,length(cur)<=lim ? sort!(collect(cur)) : Int[])
        end
    end
    Bars(starts,ids,dim,b,d,U)
end
# Expand the lower interval vector in the triangular basis of the upper row.
function arrows(A,B,X)
    w=E.Work(length(A.birth))
    pairs=Set{Tuple{Int,Int}}();out=[Int[] for _ in A.birth]
    mass=zeros(Int,X+2)
    for g in eachindex(A.birth)
        x=A.birth[g]
        (x==0 || x==A.death[g]) && continue
        for (j,u) in A.basis[g];E.change!(w,j,u);end
        while true
            z=E.pivot(w);z==0 && break
            @assert 0<B.birth[z]<=x
            if B.death[z]>x
                @assert B.death[z]<=A.death[g]
                push!(pairs,(g,z));push!(out[g],z);mass[x+1]+=1;mass[B.death[z]+1]-=1
            end
            for (j,u) in B.basis[z];E.change!(w,j,u);end
        end
    end
    pairs,cumsum(cumsum(mass)),out
end
end

# Replay the submitted equalities from the input diagram, without the search.
# A sparse binary matrix is the sorted list of its nonzero (input,output)
# interval names. They refer to the row bases, never to neighboring indices.
const Col=UInt64
const Mat=Vector{Col}
pack(a,b)=(Col(a)<<32)|Col(b)
left(e)=Int(e>>32)
right(e)=Int(e&0xffffffff)
function parity!(v)
    issorted(v) || sort!(v)
    k=0
    for w in v
        if k>0 && v[k]==w;k-=1
        else;k+=1;v[k]=w;end
    end
    resize!(v,k)
end
# Compare P with the restriction of Q to source intervals alive at x.
function same(P,Q,birth,x)
    k=0
    for v in Q
        if birth[left(v)]<=x
            k+=1
            k<=length(P) && P[k]==v || return false
        end
    end
    k==length(P)
end
function readwitness(file,A)
    text=readlines(file)
    @assert first(text)=="from_row,from_start,to_row,to_start,columns"
    records=Tuple{Int,Int,Int,Int,Vector{UInt128}}[]
    for line in Iterators.drop(text,1)
        r=split(line,',',keepempty=true);@assert length(r)==5
        s,x,t,y=parse.(Int,r[1:4]);s+=1;t+=1
        @assert 1<=s<t<=length(A)
        i=searchsortedfirst(A[s].starts,x);j=searchsortedfirst(A[t].starts,y)
        @assert A[s].starts[i]==x && A[t].starts[j]==y
        M=isempty(r[5]) ? UInt128[] : parse.(UInt128,split(r[5],'.'))
        @assert length(M)==A[s].dim[i]==A[t].dim[j]<=128
        @assert all(c->(c>>length(M))==0,M)
        push!(records,(s,i,t,j,M))
    end
    records
end
function inverse(U)
    n=length(U)
    bit(j)=one(UInt128)<<(j-1)
    V=copy(U);M=[bit(j) for j=1:n]
    for j=1:n
        p=first(k for k=j:n if V[k]&bit(j)!=0)
        V[p],V[j]=V[j],V[p];M[p],M[j]=M[j],M[p]
        for k=1:n
            if k!=j && V[k]&bit(j)!=0
                V[k]⊻=V[j];M[k]⊻=M[j]
            end
        end
    end
    @assert all(foldl(⊻,(U[k] for k=1:n if isodd(M[j]>>(k-1)));init=UInt128(0))==bit(j) for j=1:n)
    M
end
struct Jump
    s::Int
    i::Int
    M::Vector{UInt128}
end
# Each edge is inspected from each source row. At a run reached earlier
# compare against its stored map, restricted along that source row.
function propagate(A,V,base,J,s)
    n=base[end];C=A[s]
    seen=zeros(Int,n)
    maps=Vector{Mat}(undef,n)
    todo=Tuple{Int,Int}[];buf=Col[]
    nv=ne=0
    for k in reverse(eachindex(C.dim))
        x=C.starts[k];u=base[s]+k
        @assert seen[u]==0
        seen[u]=k
        maps[u]=[pack(g,g) for g in C.ids[k]]
        push!(todo,(s,k))
        while !isempty(todo)
            t,i=pop!(todo)
            a=base[t]+i
            nv+=1;P=maps[a]
            B=A[t]
            for e in 1:2+length(J[a])
                empty!(buf)
                if e==1
                    i==length(B.dim) && continue
                    h=t;j=i+1
                    for p in P
                        B.death[right(p)]>B.starts[j] && push!(buf,p)
                    end
                elseif e==2
                    t==length(A) && continue
                    h=t+1;z=B.starts[i];H=A[h]
                    j=searchsortedlast(H.starts,z)
                    for p in P,l in V[t][right(p)]
                        H.death[l]>z && push!(buf,pack(left(p),l))
                    end
                    parity!(buf)
                else
                    q=J[a][e-2];h=q.s;j=q.i
                    for p in P
                        l=searchsortedfirst(B.ids[i],right(p))
                        @assert B.ids[i][l]==right(p)
                        v=q.M[l]
                        while v!=0
                            push!(buf,pack(left(p),A[h].ids[j][trailing_zeros(v)+1]))
                            v&=v-1
                        end
                    end
                    parity!(buf)
                end
                b=base[h]+j
                ne+=1
                if seen[b]==0
                    maps[b]=copy(buf);seen[b]=k
                    push!(todo,(h,j))
                else
                    @assert seen[b]>=k && same(buf,maps[b],C.birth,x)
                end
            end
        end
    end
    nv,ne
end
# Acyclicity of the graph of classes after contracting just the listed
# pairs. This also checks that no further identifications are forced.
function checkorder(A,base,label)
    n=base[end]
    adj=[Int[] for _ in 1:n];incoming=zeros(Int,n)
    function edge(a,b)
        u=label[a];v=label[b]
        if u!=v
            push!(adj[u],v)
            incoming[v]+=1
        end
    end
    for (s,B) in pairs(A),i in eachindex(B.dim)
        a=base[s]+i
        i<length(B.dim) && edge(a,a+1)
        if s<length(A)
            j=searchsortedlast(A[s+1].starts,B.starts[i])
            edge(a,base[s+1]+j)
        end
    end
    todo=findall(iszero,incoming)
    while !isempty(todo)
        for v in adj[pop!(todo)]
            incoming[v]-=1
            incoming[v]==0 && push!(todo,v)
        end
    end
    @assert all(iszero,incoming)
end
function validate(P,A,rec;exact=false)
    @assert all(length(B.ids[i])==B.dim[i] for B in A for i in eachindex(B.ids))
    V=[Both.arrows(A[i],A[i+1],P.nx)[3] for i in 1:P.ny]
    base=cumsum([0;[length(B.dim) for B in A]])
    J=[Jump[] for _ in 1:base[end]]
    parent=collect(1:base[end])
    function root(u)
        while u!=parent[u];u=parent[u];end
        u
    end
    for (s,i,t,j,M) in rec
        a=base[s]+i;b=base[t]+j
        r=root(a);w=root(b);@assert r!=w
        parent[w]=r
        push!(J[a],Jump(t,j,M));push!(J[b],Jump(s,i,inverse(M)))
    end
    @assert count(i->parent[i]==i,eachindex(parent))==base[end]-length(rec)
    exact && checkorder(A,base,root.(1:base[end]))
    stats=[propagate(A,V,base,J,s) for s in eachindex(A)]
    base[end]-length(rec),sum(first,stats),sum(last,stats)
end

function check(p,file)
    gi=sortperm(p.generators);ix=invperm(gi);ri=sortperm(p.relations)
    A=[Both.bars(p,gi,ix,ri,y,typemax(Int)) for y=0:p.ny]
    joins=readwitness(file,A)
    first(validate(p,A,joins;exact=true))
end
end
