module Rips
import ..Direct
using ..Binary: Word, Mat as Map, Arcs, eye, mul, inversemap, verify
edges(P)=Direct.marks(P)
function flags(X,Y,h,v)
    H=falses(X+1,Y+1); V=copy(H); D=zeros(Int,X+1,Y+1)
    for (a,b,c) in h
        H[abs(a)+1,b+1:c].=true;D[abs(a)+1,b+1:c].+=sign(a)
    end
    for (a,b,c) in v
        V[b+1:c,abs(a)+1].=true
    end
    H,V,cumsum(D,dims=1)
end
struct Cell
    names::Vector{Int}
    v::Vector{UInt32}
end
function cells(P,M)
    X,Y=size(M);g=length(P.generators)
    from=[Int[] for _=1:X];rels=[Int[] for _=1:X]
    for (i,(x,y)) in pairs(P.generators);push!(from[x+1],i);end
    for (i,(x,y)) in pairs(P.relations);push!(rels[x+1],i);end
    nil=Cell(Int[],zeros(UInt32,g));R=fill(nil,X,Y)
    @assert maximum(M)<=31
    for y=2:Y
        active=falses(g)
        piv=[Int[] for _ in 1:g]
        for x=2:X
            dirty=false
            for a in from[x]
                P.generators[a][2]<y || continue
                active[a]=true;dirty=true
            end
            for a in rels[x]
                P.relations[a][2]<y || continue
                v=BitSet(P.columns[a])
                while !isempty(v)
                    j=last(v)
                    if isempty(piv[j])
                        piv[j]=collect(v);active[j]=false;dirty=true
                        break
                    end
                    symdiff!(v,piv[j])
                end
            end
            if M[x,y]==0;continue;end
            if !dirty;R[x,y]=R[x-1,y];continue;end
            A=findall(active);@assert length(A)==M[x,y]
            d=zeros(UInt32,g)
            for (k,j) in pairs(A);d[j]=one(UInt32)<<(k-1);end
            for j=1:g
                for h in piv[j]
                    h==j || (d[j]⊻=d[h])
                end
            end
            R[x,y]=Cell(A,d)
        end
    end
    R
end
@inline function insertpivot!(w::UInt64,T,kmin=0)
    while w!=0
        k=64-leading_zeros(w)
        k<=kmin && break
        if iszero(T[k]); T[k]=w;break;end
        w⊻=T[k]
    end
    w
end
@inline function forbid(s,a,b,t,T,ranktest)
    (isempty(s.names)||isempty(t.names)) && return false
    fill!(T,0)
    r1=r2=r=0
    for i in s.names
        z=insertpivot!((UInt64(a.v[i])<<32)|t.v[i],T,32)
        0<z<(UInt64(1)<<32) && return true
        r1+=!iszero(z)
    end
    for i in b.names
        r2+=!iszero(insertpivot!(UInt64(t.v[i]),T))
    end
    for i in s.names
        !iszero(insertpivot!(UInt64(t.v[i]),T)) && return true
    end
    (!ranktest || r1+r2<=length(a.names)) && return false
    fill!(T,0)
    for i in s.names
        r+=!iszero(insertpivot!(UInt64(t.v[i]),T))
    end
    r<r1+r2-length(a.names)
end
function structure(P)
    h,v=edges(P); H,V,M=flags(P.nx,P.ny,h,v);D=H .| V;D[1]=true
    R=cells(P,M);X,Y=size(M)
    NX=zeros(Int,X,Y);NY=similar(NX)
    for y=Y:-1:1,x=X:-1:1
        NX[x,y]=x==X||H[x+1,y] ? x+1 : NX[x+1,y]
        NY[x,y]=y==Y||V[x,y+1] ? y+1 : NY[x,y+1]
    end
    (;H,V,M,D,R,NX,NY,T=zeros(UInt64,64))
end
function rel(S,a,b,ranktest=true)
    x,j=a;u,i=b
    (x>u || i>j || S.M[x,j]!=S.M[u,i]) && return false
    x==u && return S.NY[x,i]>j
    i==j && return S.NX[x,j]>u
    A=S.R[x,j];B=S.R[u,i];T=S.T
    z=i
    while z<=j
        forbid(S.R[x,z],A,B,S.R[u,z],T,ranktest) && return false
        z=min(S.NY[x,z],S.NY[u,z])
    end
    z=x
    while z<=u
        forbid(S.R[z,i],B,A,S.R[z,j],T,ranktest) && return false
        z=min(S.NX[z,i],S.NX[z,j])
    end
    true
end
function graph(S,pts,ranktest=true)
    adj=[Int[] for x in pts]
    for (k,(x,y)) in pairs(pts)
        for l in k+1:length(pts)
            z=pts[l]
            z[2]<=y && rel(S,(x,y),z,ranktest) && push!(adj[k],l)
        end
    end
    adj
end
function groupD(S)
    classes=[Tuple{Int,Int}[] for i=0:maximum(S.M)]
    for a in findall(S.D);push!(classes[S.M[a]+1],Tuple(a));end
    for group in classes;sort!(group;by=p->(p[1],-p[2]));end
    classes
end

# Match a left copy of each element to a right copy. Return an antichain
# and a partition into chains, certified by direct inspection.
function matchorder(adj;extract=false)
    n=length(adj);left=zeros(Int,n);right=zeros(Int,n)
    dist=zeros(Int,n);q=zeros(Int,n)
    function augment(u)
        for v in adj[u]
            a=right[v]
            if a==0 || (dist[a]==dist[u]+1 && augment(a))
                left[u]=v;right[v]=u
                return true
            end
        end
        dist[u]=-1
        false
    end
    while true
        fill!(dist,-1);tail=0
        for u=1:n
            if left[u]==0;tail+=1;q[tail]=u;dist[u]=0;end
        end
        head=1;more=false
        while head<=tail
            u=q[head];head+=1
            for v in adj[u]
                a=right[v]
                if a==0
                    more=true
                elseif dist[a]<0
                    tail+=1;q[tail]=a;dist[a]=dist[u]+1
                end
            end
        end
        more || break
        progress=false
        for u=1:n
            left[u]==0 && augment(u) && (progress=true)
        end
        @assert progress
    end
    w=count(iszero,left)
    extract || return w
    A=[u for u=1:n if dist[u]>=0 && (right[u]==0 || dist[right[u]]<0)]
    @assert length(A)>=w
    mark=falses(n);mark[A].=true
    @assert all(i->all(j->!mark[j],adj[i]),A)
    (;width=w,anti=A,left,right)
end

# Decide a link used in a chain cover. A transport is represented as two
# echelon bases for the graph of a linear isomorphism, one in each direction.
function reducepair(U,V,x,y=0)
    while !iszero(x)
        i=trailing_zeros(x)+1
        iszero(U[i]) && break
        x⊻=U[i];y⊻=V[i]
    end
    x,y
end
function adjoin!(U,V,x,y)
    x,y=reducepair(U,V,x,y)
    if x==0;return iszero(y);end
    i=trailing_zeros(x)+1;U[i]=x;V[i]=y
    true
end
function equations(S,a,b)
    x,y=a;u,v=b
    src=S.R[x,y];dst=S.R[u,v]
    L=Tuple{Vector{Int},Vector{Int},Vector{Int}}[]
    z=x<u ? v : u
    while z<=(x<u ? y : x)
        P=x<u ? S.R[x,z] : S.R[z,y]
        Q=x<u ? S.R[u,z] : S.R[z,v]
        if !isempty(P.names) && !isempty(Q.names)
            push!(L,(Int.(src.v[P.names]),Int.(Q.v[dst.names]),Int.(Q.v[P.names])))
        end
        z=x<u ? min(S.NY[x,z],S.NY[u,z]) : min(S.NX[z,y],S.NX[z,v])
    end
    L
end
@inline function mult(M,w)
    ans=0
    while w!=0
        ans⊻=M[1+trailing_zeros(w)]
        w&=w-1
    end
    ans
end
function fits(U,V,L)
    for (A,B,H) in L
        for k in eachindex(A)
            z,q=reducepair(U,V,A[k])
            z==0 && mult(B,q)!=H[k] && return false
        end
    end
    true
end
function tryextend(U,V,W,Z,L,K,nulls,quot,repr,budget)
    budget[]<=0 && return -1
    a=findfirst(iszero,U)
    a===nothing && return 1
    i=1<<(a-1)
    z,j=reducepair(quot,repr,L[end][3][a])
    @assert z==0
    for mask=0:(1<<length(nulls))-1
        budget[]-=1;budget[]<0 && return -1
        h=j⊻mult(nulls,mask)
        r,t=reducepair(W,Z,h,i)
        iszero(r) && continue
        b=trailing_zeros(r)+1
        U[a]=i;V[a]=h;W[b]=r;Z[b]=t
        if fits(U,V,L) && fits(W,Z,K)
            f=tryextend(U,V,W,Z,L,K,nulls,quot,repr,budget)
            f==0 || return f
        end
        U[a]=V[a]=W[b]=Z[b]=0
    end
    0
end
function single(S,a,b;cap=30000)
    x,j=a;u,i=b
    x==u || i==j || S.M[a...]<=1 || return fulltest(S,a,b,cap)
    1
end
function fulltest(S,a,b,cap)
    x,j=a;u,i=b
    L=equations(S,a,b);K=equations(S,b,a)
    d=S.M[a...];E=[1<<(t-1) for t=1:d]
    fits(E,E,L) && fits(E,E,K) && return 1
    U=zeros(Int,d);V=copy(U);W=copy(U);Z=copy(U)
    for k in S.R[x,i].names
        y=Int(S.R[x,j].v[k]);z=Int(S.R[u,i].v[k])
        (adjoin!(U,V,y,z) && adjoin!(W,Z,z,y)) || return 0
    end
    (fits(U,V,L) && fits(W,Z,K)) || return 0
    quot=zeros(Int,32);repr=copy(quot);nulls=Int[]
    F=Int.(S.R[u,j].v[S.R[u,i].names])
    G=Int.(S.R[u,j].v[S.R[x,j].names])
    for k=1:d
        z,v=reducepair(quot,repr,F[k],E[k])
        z==0 ? push!(nulls,v) : adjoin!(quot,repr,z,v)
    end
    push!(L,(E,F,G))
    tryextend(U,V,W,Z,L,K,nulls,quot,repr,Ref(cap))
end
function refine(S,g,adj)
    refused=0
    while true
        o=matchorder(adj;extract=true)
        bad=0;unsure=0
        for (i,j) in pairs(o.left)
            j==0 && continue
            v=single(S,g[i],g[j])
            if v==0
                filter!(!=(j),adj[i]);bad+=1
            elseif v<0
                unsure+=1
            end
        end
        refused+=bad
        bad==0 && return o,refused,unsure
    end
end

const Pt=Tuple{Int,Int}
le(a,b)=a[1]<=b[1] && a[2]<=b[2]
function maprank(S,a,b)
    fill!(S.T,0)
    z=0
    for g in S.R[a...].names
        z+=!iszero(insertpivot!(UInt64(S.R[b...].v[g]),S.T))
    end
    z
end
function clashes(S,x,a,y,b,mode)
    a==b && return true
    if mode==1
        return (le(x,y)&&le(b,a)) || (le(y,x)&&le(a,b))
    end
    forward=back=false
    s=-1
    for p in (x,a),q in (y,b)
        if le(p,q)
            back && return true
            forward=true
            r=maprank(S,p,q)
            s>=0 && s!=r && return true
            s=r
        elseif le(q,p)
            forward && return true
            back=true
            r=maprank(S,q,p)
            s>=0 && s!=r && return true
            s=r
        end
    end
    false
end
function anchors(S;flip=false,extra=true)
    A=Pt[];B=Pt[];L=Vector{Pt}[]
    for g in groupD(S)
        adj=graph(S,g)
        if extra
            refine(S,g,adj)
        end
        inv=[Int[] for _ in g]
        for u in eachindex(adj),v in adj[u];push!(inv[v],u);end
        T=matchorder(flip ? inv : adj;extract=true).anti
        keep=falses(length(g));keep[T].=true
        append!(A,g[T])
        for j in eachindex(g)
            keep[j] && continue
            poss=[g[q] for q in [adj[j];inv[j]] if keep[q]]
            if extra
                filter!(p->(p[1]<g[j][1] ? single(S,p,g[j]) : single(S,g[j],p))!=0,poss)
            end
            push!(B,g[j]);push!(L,poss)
        end
    end
    A,B,L
end
may(S,x,y)=S.M[x...]==S.M[y...] && (rel(S,x,y)||rel(S,y,x))
function combine(S,A,B,L,mode)
    size=length.(L)
    order=sortperm(size)
    out=Tuple{Int,Int}[]
    occupied=Set{Int}()
    for (k,i) in pairs(order)
        x=B[i]
        i in occupied && continue
        if isempty(L[i])
            push!(out,(i,0))
            for (t,p) in pairs(B)
                may(S,x,p) && push!(occupied,t)
            end
            continue
        end
        for l=k+1:length(order)
            j=order[l];y=B[j]
            j in occupied && continue
            if mode==1 && !le(x,y) && !le(y,x);continue;end
            if may(S,x,y) || !clashes(S,x,L[i][1],y,L[j][1],mode);continue;end
            if all(clashes(S,x,a,y,b,mode) for a in L[i],b in L[j])
                push!(out,(i,j))
                for (t,p) in pairs(B)
                    (may(S,x,p) || may(S,y,p)) && push!(occupied,t)
                end
                break
            end
        end
    end
    length(A)+length(out),out
end
# Repeat the pair checks on the much smaller sample actually used.
function checkrips(S,A,B,L,chosen,mode)
    Y=[i for edge in chosen for i in edge if i!=0]
    @assert allunique(Y)
    for (i,x) in pairs(A),j=i+1:length(A)
        y=A[j]
        if may(S,x,y)
            u,v=x[1]<=y[1] ? (x,y) : (y,x)
            @assert single(S,u,v)==0
        end
    end
    for (k,i) in pairs(Y)
        x=B[i]
        for l=k+1:length(Y);@assert !may(S,x,B[Y[l]]);end
        for a in A
            if may(S,x,a) && !(a in L[i])
                p,q=x[1]<=a[1] ? (x,a) : (a,x)
                @assert single(S,p,q)==0
            end
        end
    end
    for (i,j) in chosen
        if j==0;@assert isempty(L[i]);continue;end
        for a in L[i],b in L[j]
            @assert clashes(S,B[i],a,B[j],b,mode)
        end
    end
    length(A)+length(Y)-count(e->e[2]!=0,chosen)
end

include("transport.jl")
end
