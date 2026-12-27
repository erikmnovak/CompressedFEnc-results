module Binary
# Matrices over F2 are lists of columns. Bit i-1 is the coefficient of basis vector i.
const Word=UInt128
const Mat=Vector{Word}
const Arcs=Dict{Tuple{Int,Int},Mat}
eye(d)=Word[Word(1)<<(i-1) for i=1:d]
const EMPTY=Word[]
function applyvector(M,v)
    z=Word(0)
    while v!=0
        z⊻=M[trailing_zeros(v)+1];v&=v-1
    end
    z
end
mul(B,A)=Word[applyvector(B,v) for v in A]
function eliminate(M)
    piv=zeros(Word,128);inv=similar(piv);rank=0
    for (i,v0) in pairs(M)
        w=Word(1)<<(i-1);v=v0
        while v!=0
            t=trailing_zeros(v)+1
            if piv[t]==0
                piv[t]=v;inv[t]=w;rank+=1;break
            end
            v⊻=piv[t];w⊻=inv[t]
        end
    end
    piv,inv,rank
end
rk(M)=isempty(M) ? 0 : length(M)==1 ? Int(M[1]!=0) : last(eliminate(M))
function inversemap(M)
    length(M)==0 && return EMPTY
    length(M)==1 && (@assert M[1]==1;return M)
    piv,inv,r=eliminate(M)
    @assert length(M)==r<=128
    B=eye(r)
    for i=1:r
        v=B[i];w=Word(0)
        while v!=0
            t=trailing_zeros(v)+1;@assert t<=r
            v⊻=piv[t];w⊻=inv[t]
        end
        B[i]=w
    end
    @assert mul(B,M)==mul(M,B)==eye(r)
    B
end
function atop(d,A)
    m=length(d);ind=zeros(Int,m);adj=[Int[] for i=1:m]
    for ((i,j),M) in A
        @assert i!=j && length(M)==d[i] && (d[j]==128 || all(v->(v>>d[j])==0,M))
        push!(adj[i],j);ind[j]+=1
    end
    foreach(sort!,adj)
    Q=findall(iszero,ind)
    for i in Q,j in adj[i]
        ind[j]-=1;ind[j]==0 && push!(Q,j)
    end
    @assert length(Q)==m
    adj,Q
end
# By reverse induction, paths with the same first step already agree.
# For distinct first steps it suffices to compare at the minimal common upper bounds.
function verify(d,A)
    adj,top=atop(d,A);n=length(d);k=invperm(top)
    reach=[falses(n) for i in 1:n]
    function along(i,j,y)
        B=A[i,j]
        while j!=y
            all(iszero,B) && return B
            nextvertex=first(w for w in adj[j] if reach[w][k[y]])
            B=mul(A[j,nextvertex],B);j=nextvertex
        end
        B
    end
    z=0
    for i in reverse(top)
        S=adj[i]
        reach[i][k[i]]=true
        for (a,u) in pairs(S)
            reach[i].|=reach[u]
            for b in 1:a-1
                v=S[b]
                X=reach[u].&reach[v]
                while true
                    r=findfirst(X);r===nothing && break
                    y=top[r]
                    @assert along(i,u,y)==along(i,v,y) (i,u,v,y)
                    X .&= .!reach[y]
                    z+=1
                end
            end
        end
    end
    z
end
end
