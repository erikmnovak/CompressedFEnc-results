module Assignment
using ..Binary: Mat, Word, Arcs, mul, eye, inversemap, verify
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
                    u=Word(0);B=BitSet([j])
                    while !isempty(B)
                        t=last(B)
                        if haskey(piv,t)
                            symdiff!(B,piv[t])
                        else
                            @assert t in free
                            u ⊻= Word(1)<<(searchsortedfirst(bs,t)-1)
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

# The Multi Cover assignment uses the bases of the free generators
# ordered by grade, separately for each maximal horizontal run.
function check(p,r)
    d,A,labels=grid(p)
    own=parse.(Int,split(r["owners"],'|'))
    T=[isempty(s) ? Word[] : parse.(Word,split(s,':')) for s in split(r["transports"],'|';keepempty=true)]
    @assert length(d)==length(own)==length(T)==parse(Int,r["runs"])
    @assert length.(T)==d && sort(unique(own))==1:parse(Int,r["labels"])
    W=inversemap.(T)
    D=fill(-1,maximum(own));B=Arcs()
    for i in eachindex(d)
        u=own[i]
        @assert D[u] in (-1,d[i]) && all(v->(v>>d[i])==0,T[i])
        D[u]=d[i]
    end
    for ((i,j),M) in A
        u=own[i];v=own[j]
        L=mul(T[j],mul(M,W[i]))
        if u==v
            @assert L==eye(d[i])
        else
            arc!(B,u,v,L)
        end
    end
    verify(D,B)
    length(D)
end
end
