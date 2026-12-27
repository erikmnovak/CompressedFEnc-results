# Alternative storage for the F2 basis. A single mutable column has a
# dense vector of words. A vector of nonempty word masks lists its nonzeros.
# Basis columns are lists of pairs (word index, word). No fill or work cap.
const Item=Tuple{Int,UInt64}
struct Work
    z::Vector{UInt64}
    bits::Vector{UInt64}
    top::Vector{UInt64}
    hi::Base.RefValue{Int}
end
function Work(n::Int)
    a=cld(n,64);b=cld(a,64)
    Work(zeros(UInt64,a),zeros(UInt64,b),zeros(UInt64,cld(b,64)),Ref(0))
end
@inline bucket(i)=1+((i-1)>>6)
@inline mask(i)=one(UInt64)<<((i-1)&63)
@inline function change!(w,j,x)
    @inbounds begin
        a=w.z[j];b=a⊻x;w.z[j]=b
        !iszero(a) && !iszero(b) && return
        h=bucket(j);u=w.bits[h];v=u⊻mask(j);w.bits[h]=v
        !iszero(u) && !iszero(v) && return
        k=bucket(h);w.top[k]⊻=mask(h);w.hi[]=max(k,w.hi[])
    end
end
@inline function pivot(w)
    @inbounds begin
        k=w.hi[]
        while k>0 && w.top[k]==0;k-=1;end
        w.hi[]=k
        k==0 && return 0
        h=64k-leading_zeros(w.top[k])
        j=64h-leading_zeros(w.bits[h])
        64j-leading_zeros(w.z[j])
    end
end
function take!(w,col)
    empty!(col)
    @inbounds for k in 1:w.hi[]
        u=w.top[k]
        while u!=0
            h=64k-63+trailing_zeros(u);u&=u-1
            v=w.bits[h]
            while v!=0
                j=64h-63+trailing_zeros(v);v&=v-1
                push!(col,(j,w.z[j]));w.z[j]=0
            end
            w.bits[h]=0
        end
        w.top[k]=0
    end
    w.hi[]=0
    col
end
function scan(P,axis,T,events,raw)
    X,Y=axis==1 ? (P.nx,P.ny) : (P.ny,P.nx)
    G=axis==1 ? P.generators : reverse.(P.generators)
    R=axis==1 ? P.relations : reverse.(P.relations)
    gi=sortperm(G);ri=sortperm(R);ix=invperm(gi)
    born=G[gi]
    weights=fill(Y+1,length(G))
    basis=[Item[] for _ in G];tmp=Item[];w=Work(length(G))
    ranges=[Pt[] for _=1:X]
    ops=0;changes=0;j=i=1
    for a=1:X
        while j<=length(ri) && R[ri[j]][1]==a
            c=ri[j];j+=1
            b=R[c][2];k=b
            for u in P.columns[c]
                h=ix[u];change!(w,bucket(h),mask(h))
            end
            while true
                h=pivot(w)
                h==0 && break
                if k<weights[h]
                    @assert born[h][1]<=a && born[h][2]<=k
                    changes+=1
                    if born[h][1]<a
                        push!(ranges[a],(k,weights[h]));push!(raw,(-a,k,weights[h]))
                    end
                    k,weights[h]=weights[h],k
                    tmp,basis[h]=basis[h],take!(w,tmp)
                    isempty(tmp) && break
                    for (id,z) in tmp;change!(w,id,z);end
                    ops+=length(tmp)
                end
                col=basis[h]
                for (id,z) in col; change!(w,id,z);end
                ops+=length(col)
            end
            if axis==1 && b<k
                push!(events,(a,b,-1))
                if k<=Y
                    push!(events,(a,k,1))
                    push!(T,(a-1,k-1))
                end
            end
        end
        while i<=length(born) && born[i][1]==a
            b=born[i][2]
            if b<weights[i];push!(ranges[a],(b,weights[i]));push!(raw,(a,b,weights[i]));end
            i+=1
        end
    end
    @assert j==1+length(ri) && i==1+length(gi)
    Bad(ranges,Y),ops,changes
end
