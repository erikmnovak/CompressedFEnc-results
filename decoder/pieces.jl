module Pieces
import ..Direct.Marks as WP
import ..Certificates.DualGrid as D
using ..Binary: Word, Mat, Arcs, EMPTY, inversemap, mul, eye, atop, verify
const Pt=Tuple{Int,Int}
struct Active
    n::Int
    maxend::Vector{Int}
    left::Vector{Int}
    ids::Vector{Int}
    loc::Vector{Int}
end
function Active(born)
    m=length(born);n=nextpow(2,max(1,m));perm=sortperm(last.(born))
    Active(n,zeros(Int,2n),last.(born[perm]),perm,invperm(perm))
end
function setend!(a,i,t)
    j=a.loc[i];p=a.n+j-1
    a.maxend[p]=t>a.left[j] ? t : 0
    while p>1
        p>>=1;v=max(a.maxend[2p],a.maxend[2p+1])
        a.maxend[p]==v && break
        a.maxend[p]=v
    end
end
function report!(ans,a,y,hi,k,l,r)
    (a.maxend[k]<=y || l>hi) && return
    if l==r
        push!(ans,a.ids[l]);return
    end
    m=(l+r)>>1
    report!(ans,a,y,hi,2k,l,m);report!(ans,a,y,hi,2k+1,m+1,r)
end
function free!(ans,a,y)
    empty!(ans)
    report!(ans,a,y,searchsortedlast(a.left,y),1,1,a.n)
    @assert length(ans)<=128
    sort!(ans)
end
function project!(w,basis,weight,src,tgt,y)
    isempty(src) && return EMPTY
    ans=zeros(Word,length(src))
    for (i,g) in pairs(src)
        WP.change!(w,WP.bucket(g),WP.mask(g))
        while true
            h=WP.pivot(w);h==0 && break
            if weight[h]<=y
                for (k,z) in basis[h];WP.change!(w,k,z);end
            else
                j=searchsortedfirst(tgt,h);@assert tgt[j]==h
                ans[i]|=Word(1)<<(j-1)
                WP.change!(w,WP.bucket(h),WP.mask(h))
            end
        end
    end
    ans
end
struct Band
    i::Int
    a::Int
    b::Int
    free::Vector{Int}
end
function quotient(P,h,v,N)
    X,Y=P.nx,P.ny
    G=P.generators;L=P.relations
    gi=sortperm(G);ri=sortperm(L);order=invperm(gi);born=G[gi]
    m=length(G);active=Active(born);weight=fill(Y+1,m);basis=[WP.Item[] for _=1:m]
    w=WP.Work(m);tmp=WP.Item[]
    pos=rel=1
    runprev=Band[]
    sub=Vector{Tuple{Int,Mat}}[];cut=Tuple{Int,Int,Mat}[]
    dim=Int[];sites=Pt[]
    ys=Int[];live=Int[]
    for x=0:X
        while rel<=length(ri) && L[ri[rel]][1]==x
            c=ri[rel];rel+=1;k=L[c][2]
            for u in P.columns[c]
                z=order[u];WP.change!(w,WP.bucket(z),WP.mask(z))
            end
            while true
                z=WP.pivot(w);z==0 && break
                if k<weight[z]
                    @assert born[z][1]<=x && born[z][2]<=k
                    k,weight[z]=weight[z],k;setend!(active,z,weight[z])
                    tmp,basis[z]=basis[z],WP.take!(w,tmp)
                    isempty(tmp) && break
                    for (a,b) in tmp;WP.change!(w,a,b);end
                end
                for (a,b) in basis[z];WP.change!(w,a,b);end
            end
        end
        while pos<=m && born[pos][1]==x
            setend!(active,pos,weight[pos]);pos+=1
        end
        cur=Band[]
        empty!(ys);push!(ys,0)
        for y=1:Y;v[x+1,y] && push!(ys,y);end
        push!(ys,Y+1)
        k=1
        for j in 1:length(ys)-1
            a=ys[j];b=ys[j+1]-1
            free!(live,active,a)
            i=length(dim)+1
            push!(dim,length(live));push!(sub,Tuple{Int,Mat}[]);push!(sites,(x,a))
            B=Band(i,a,b,copy(live))
            if !isempty(cur)
                A=last(cur)
                push!(cut,(A.i,i,project!(w,basis,weight,A.free,B.free,a)))
            end
            push!(cur,B)
            while k<=length(runprev)
                A=runprev[k];y=max(A.a,a);z=min(A.b,b)
                @assert y<=z
                free!(live,active,y)
                @assert length(live)==dim[i]
                M=project!(w,basis,weight,A.free,live,y)
                if live!=B.free
                    T=project!(w,basis,weight,B.free,live,y)
                    M=mul(inversemap(T),M)
                end
                split=h[x,y+1]
                @assert all(l->h[x,l+1]==split,y:z)
                if split
                    push!(cut,(A.i,i,M))
                else
                    @assert dim[A.i]==dim[i]
                    push!(sub[A.i],(i,M));push!(sub[i],(A.i,inversemap(M)))
                end
                A.b>b && break
                k+=1
                A.b==b && break
            end
        end
        @assert k>length(runprev)
        runprev=cur
    end
    labels=zeros(Int,length(dim));d=Int[];reps=Pt[]
    maps=Vector{Mat}(undef,length(dim));todo=Int[]
    for i in eachindex(dim)
        labels[i]==0 || continue
        push!(d,dim[i]);push!(reps,sites[i]);labels[i]=length(d);maps[i]=eye(dim[i])
        push!(todo,i)
        while !isempty(todo)
            u=pop!(todo)
            for (j,M) in sub[u]
                T=mul(M,maps[u])
                if labels[j]==0
                    labels[j]=length(d);maps[j]=T;push!(todo,j)
                else
                    @assert labels[j]==length(d) && maps[j]==T
                end
            end
        end
    end
    @assert length(d)==N
    inv=inversemap.(maps)
    A=Arcs()
    for (i,j,M) in cut
        a,b=labels[i],labels[j]
        @assert a!=b
        Q=mul(inv[j],mul(M,maps[i]))
        @assert get!(A,(a,b),Q)==Q
    end
    adj,top=atop(d,A)
    (;d,A,reps,adj,top)
end
function readjoins(f)
    lines=readlines(f);@assert first(lines)=="from_piece,to_piece,columns"
    js=Tuple{Int,Int,Mat}[]
    for r in Iterators.drop(lines,1)
        i,j,c=split(r,',',keepempty=true)
        push!(js,(parse(Int,i),parse(Int,j),isempty(c) ? Word[] : parse.(Word,split(c,'.'))))
    end
    js
end
# Verify the selected isomorphisms as a single system. No search data is used.
function identify(H,js)
    n=length(H.d);ad=[Tuple{Int,Mat}[] for i in 1:n]
    for (a,b,S) in js
        @assert 1<=a<=n && 1<=b<=n && a!=b
        @assert H.d[a]==H.d[b]==length(S)
        @assert all(v->(v>>length(S))==0,S)
        R=inversemap(S);@assert mul(R,S)==eye(length(S))==mul(S,R)
        push!(ad[a],(b,S));push!(ad[b],(a,R))
    end
    owners=zeros(Int,n);frame=Vector{Mat}(undef,n);d=Int[]
    for i in 1:n
        owners[i]!=0 && continue
        queue=[i];push!(d,H.d[i]);frame[i]=eye(H.d[i]);owners[i]=length(d)
        for u in queue,(v,S) in ad[u]
            T=mul(S,frame[u])
            if owners[v]==0
                owners[v]=length(d);frame[v]=T;push!(queue,v)
            else
                @assert owners[v]==length(d) && frame[v]==T
            end
        end
    end
    @assert length(d)==n-length(js)
    inv=inversemap.(frame)
    A=Arcs()
    for ((a,b),M) in H.A
        u=owners[a];v=owners[b]
        B=mul(inv[b],mul(M,frame[a]))
        if u==v
            @assert B==eye(d[u])
        else
            @assert get!(A,(u,v),B)==B
        end
    end
    d,A
end
# A block is immutable once published. Share identical blocks on an inclusion.
const nw=32
const zeroset=zeros(UInt64,nw)
struct Mask
    n::Int
    cells::Vector{Vector{UInt64}}
end
Mask(n)=Mask(n,fill(zeroset,cld(n,64nw)))
function Base.getindex(m::Mask,i::Int)
    j=cld(i,64);b=cld(j,nw)
    ((m.cells[b][j-(b-1)*nw]>>((i-1)&63))&1)==1
end
function mark!(m::Mask,i)
    j=cld(i,64);b=cld(j,nw)
    c=copy(m.cells[b]);c[j-(b-1)*nw]|=one(UInt64)<<((i-1)&63)
    m.cells[b]=c
end
function combine!(m::Mask,h::Mask)
    @inbounds for k in eachindex(m.cells)
        a=m.cells[k];b=h.cells[k]
        (a===b || b===zeroset) && continue
        if a===zeroset
            m.cells[k]=b;continue
        end
        x=y=zero(UInt64)
        @simd for j=1:nw
            x|=b[j]&~a[j]
            y|=a[j]&~b[j]
        end
        if x!=0
            m.cells[k]=y==0 ? b : a.|b
        end
    end
end
function bits(a::Mask,b::Mask,diff=false)
    x=falses(a.n);cnt=length(x.chunks)
    @inbounds for k in eachindex(a.cells)
        l=a.cells[k];r=b.cells[k]
        (l===zeroset || (diff ? l===r : r===zeroset)) && continue
        s=(k-1)*nw
        @simd for j=1:min(nw,cnt-s)
            x.chunks[s+j]=l[j]&(diff ? ~r[j] : r[j])
        end
    end
    x
end
function overlap(m::Mask,x)
    y=similar(x)
    @inbounds for j in eachindex(x.chunks)
        k=cld(j,nw)
        y.chunks[j]=x.chunks[j]&m.cells[k][j-(k-1)*nw]
    end
    y
end
function trim!(x,m::Mask)
    @inbounds for k in eachindex(m.cells)
        cell=m.cells[k];cell===zeroset && continue
        s=(k-1)*nw
        @simd for j=1:min(nw,length(x.chunks)-s)
            x.chunks[s+j]&=~cell[j]
        end
    end
end
function higher(x,a::Mask,b::Mask)
    @inbounds for k in eachindex(a.cells)
        l=a.cells[k];r=b.cells[k]
        (l===zeroset || l===r) && continue
        s=(k-1)*nw
        for j=1:min(nw,length(x.chunks)-s)
            z=x.chunks[s+j]&l[j]&~r[j]
            z==0 || return 64*(s+j-1)+trailing_zeros(z)+1
        end
    end
    nothing
end

function checkcompact(d,A)
    adj,top=atop(d,A);n=length(d);k=invperm(top)
    reach=[Mask(n) for i in 1:n]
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
        mark!(reach[i],k[i])
        for (a,u) in pairs(S)
            combine!(reach[i],reach[u])
            for b in 1:a-1
                v=S[b]
                X=bits(reach[u],reach[v])
                while true
                    r=findfirst(X);r===nothing && break
                    y=top[r]
                    @assert along(i,u,y)==along(i,v,y) (i,u,v,y)
                    trim!(X,reach[y])
                    z+=1
                end
            end
        end
    end
    z
end

# Recover incidence and stalk dimensions of the connected pieces, without choosing bases.
function shape(P,h,v,n,V)
    X,Y=P.nx,P.ny
    changes=[Pt[] for _ in 0:X+1]
    for (i,a,b) in V
        push!(changes[a+1],(abs(i),sign(i)))
        push!(changes[b+1],(abs(i),-sign(i)))
    end
    delta=zeros(Int,Y)
    parent=collect(1:count(v)+X+1)
    N=length(parent)
    function leader(i)
        while parent[i]!=i
            parent[i]=parent[parent[i]]
            i=parent[i]
        end
        i
    end
    function link(i,j)
        a=leader(i);b=leader(j)
        parent[max(a,b)]=min(a,b)
    end
    bnds=Pt[];sizehint!(bnds,3N)
    sizes=zeros(Int,N)
    prev=NTuple{3,Int}[]
    sid=0
    for x=0:X
        for (y,s) in changes[x+1];delta[y]+=s;end
        cur=NTuple{3,Int}[]
        k=1;z=0;dim=0
        for stop=1:Y+1
            if stop<=Y && !v[x+1,stop]
                @assert delta[stop]==0
                continue
            end
            sid+=1
            sizes[sid]=dim
            push!(cur,(sid,z,stop))
            z>0 && push!(bnds,(sid-1,sid))
            while k<=length(prev)
                i,a,b=prev[k]
                l=max(z,a);r=min(stop,b)
                @assert l<r
                cut=h[x,l+1]
                @assert all(y->h[x,y]==cut,l+1:r)
                if cut
                    push!(bnds,(i,sid))
                else
                    @assert sizes[i]==dim
                    link(i,sid)
                end
                b>stop && break
                k+=1
                b==stop && break
            end
            z=stop
            stop<=Y && (dim+=delta[stop])
            @assert dim>=0
        end
        @assert k>length(prev)
        prev=cur
    end
    @assert N==sid
    owner=zeros(Int,N);d=Int[]
    for i=1:N
        p=leader(i)
        if i==p
            push!(d,sizes[i]);owner[i]=length(d)
        else
            owner[i]=owner[p]
        end
    end
    @assert length(d)==n
    adj=[Int[] for _=1:n]
    for (i,j) in bnds
        u=owner[i];w=owner[j]
        @assert u!=w
        push!(adj[u],w)
    end
    for t in adj;sort!(t);unique!(t);end
    pred=[Int[] for _=1:n]
    for i=1:n,j in adj[i];push!(pred[j],i);end
    deg=length.(pred)
    top=findall(iszero,deg)
    @assert length(top)==1
    for i in top,j in adj[i]
        deg[j]-=1
        deg[j]==0 && push!(top,j)
    end
    @assert length(top)==n && count(isempty,adj)==1
    (;d,adj,pred,owner,top)
end
function initial(P)
    h=falses(P.nx,P.ny+1);v=falses(P.nx+1,P.ny)
    V=NTuple{3,Int32}[]
    for (a,t) in ((1,h),(2,v))
        list=a==2 ? V : NTuple{3,Int32}[]
        WP.scan(P,a,Pt[],NTuple{3,Int}[],list)
        for (k,l,r) in list,y in l+1:r
            if a==1;t[abs(k),y]=true;else;t[y,abs(k)]=true;end
        end
    end
    h,v,V
end

function cone(S,anchor,dir)
    @assert dir in (:up,:down)
    adj=dir==:down ? S.pred : S.adj
    queue=[anchor]
    keep=falses(length(S.d));keep[anchor]=true
    for i in queue,j in adj[i]
        keep[j] && continue
        keep[j]=true;push!(queue,j)
    end
    keep
end

# For a filter I compute the least element of I above x for every x.
# Dualize for an ideal. All reachability queries are made before the joins.
function gates(S,keep,dir,H)
    up=dir==:up
    n=length(H.d);ids=findall(keep)
    @assert n>0 && length(ids)==n
    all(keep) && return true
    to=invperm(H.top)
    reach=[Mask(n) for _ in 1:n]
    for u in reverse(H.top)
        mark!(reach[u],to[u])
        for v in H.adj[u];combine!(reach[u],reach[v]);end
    end
    gate=zeros(Int,length(keep));gate[ids]=1:n
    adj=up ? S.adj : S.pred
    for i in (up ? Iterators.reverse(S.top) : S.top)
        if keep[i]
            @assert all(j->keep[j],adj[i])
            continue
        end
        a=0
        for j in adj[i]
            b=gate[j]
            @assert b!=0
            if a==0 || (up ? to[b]<to[a] : to[a]<to[b]);a=b;end
        end
        a==0 && return false
        for j in adj[i]
            b=gate[j]
            (up ? reach[a][to[b]] : reach[b][to[a]]) || return false
        end
        gate[i]=a
    end
    true
end

# Restrict the old reduction to whole connected components.
function restrictdiagram(obj,keep)
    (;P,h,v,S)=obj
    N=count(keep)
    band=0
    X,Y=P.nx,P.ny
    G=P.generators;L=P.relations
    gi=sortperm(G);ri=sortperm(L);order=invperm(gi);born=G[gi]
    m=length(G);active=Active(born);weight=fill(Y+1,m);basis=[WP.Item[] for _=1:m]
    w=WP.Work(m);tmp=WP.Item[]
    pos=rel=1
    runprev=Band[]
    sub=Vector{Tuple{Int,Mat}}[];cut=Tuple{Int,Int,Mat}[]
    dim=Int[];sites=Pt[]
    ys=Int[];live=Int[]
    for x=0:X
        while rel<=length(ri) && L[ri[rel]][1]==x
            c=ri[rel];rel+=1;k=L[c][2]
            for u in P.columns[c]
                z=order[u];WP.change!(w,WP.bucket(z),WP.mask(z))
            end
            while true
                z=WP.pivot(w);z==0 && break
                if k<weight[z]
                    @assert born[z][1]<=x && born[z][2]<=k
                    k,weight[z]=weight[z],k;setend!(active,z,weight[z])
                    tmp,basis[z]=basis[z],WP.take!(w,tmp)
                    isempty(tmp) && break
                    for (a,b) in tmp;WP.change!(w,a,b);end
                end
                for (a,b) in basis[z];WP.change!(w,a,b);end
            end
        end
        while pos<=m && born[pos][1]==x
            setend!(active,pos,weight[pos]);pos+=1
        end
        cur=Band[]
        empty!(ys);push!(ys,0)
        for y=1:Y;v[x+1,y] && push!(ys,y);end
        push!(ys,Y+1)
        k=1
        for j in 1:length(ys)-1
            a=ys[j];b=ys[j+1]-1
            band+=1
            if keep[S.owner[band]]
                free!(live,active,a)
                i=length(dim)+1
                push!(dim,length(live));push!(sub,Tuple{Int,Mat}[]);push!(sites,(x,a))
                B=Band(i,a,b,copy(live))
                if !isempty(cur) && last(cur).i!=0
                    A=last(cur)
                    push!(cut,(A.i,i,project!(w,basis,weight,A.free,B.free,a)))
                end
            else
                i=0;B=Band(0,a,b,Int[])
            end
            push!(cur,B)
            while k<=length(runprev)
                A=runprev[k];y=max(A.a,a);z=min(A.b,b)
                @assert y<=z
                if A.i!=0 && i!=0
                    free!(live,active,y)
                    @assert length(live)==dim[i]
                    M=project!(w,basis,weight,A.free,live,y)
                    if live!=B.free
                        T=project!(w,basis,weight,B.free,live,y)
                        M=mul(inversemap(T),M)
                    end
                    split=h[x,y+1]
                    @assert all(l->h[x,l+1]==split,y:z)
                    if split
                        push!(cut,(A.i,i,M))
                    else
                        @assert dim[A.i]==dim[i]
                        push!(sub[A.i],(i,M));push!(sub[i],(A.i,inversemap(M)))
                    end
                end
                A.b>b && break
                k+=1
                A.b==b && break
            end
        end
        @assert k>length(runprev)
        runprev=cur
    end
    labels=zeros(Int,length(dim));d=Int[];reps=Pt[]
    maps=Vector{Mat}(undef,length(dim));todo=Int[]
    for i in eachindex(dim)
        labels[i]==0 || continue
        push!(d,dim[i]);push!(reps,sites[i]);labels[i]=length(d);maps[i]=eye(dim[i])
        push!(todo,i)
        while !isempty(todo)
            u=pop!(todo)
            for (j,M) in sub[u]
                T=mul(M,maps[u])
                if labels[j]==0
                    labels[j]=length(d);maps[j]=T;push!(todo,j)
                else
                    @assert labels[j]==length(d) && maps[j]==T
                end
            end
        end
    end
    @assert length(d)==N && band==length(S.owner) && d==S.d[keep]
    inv=inversemap.(maps)
    A=Arcs()
    for (i,j,M) in cut
        a,b=labels[i],labels[j]
        @assert a!=b
        Q=mul(inv[j],mul(M,maps[i]))
        @assert get!(A,(a,b),Q)==Q
    end
    adj,top=atop(d,A)
    ids=findall(keep)
    for (i,j) in pairs(ids)
        @assert ids[adj[i]]==[q for q in S.adj[j] if keep[q]]
    end
    (;d,A,reps,adj,top)
end

function route!(h,v,r,paths,westward)
    used=copy(r.used)
    X,Y=size(used)
    sinks=Set(r.sinks);sources=Set(r.sources)
    function cut(p,q)
        i,j=p
        if q==(i-1,j);v[i,j]=true
        else;@assert q==(i,j+1);h[i,j+1]=true;end
    end
    for p in paths
        @assert first(p) in sinks && last(p) in sources
        delete!(sinks,first(p));delete!(sources,last(p))
        for q in p[2:end-1];@assert !used[q...];used[q...]=true;end
        for k in 2:length(p);cut(p[k-1],p[k]);end
    end
    for (S,d) in ((sinks,1),(sources,-1)),p in sort!(collect(S))
        i,j=p
        west=westward(i,j,d)
        while true
            q=west ? (i-d,j) : (i,j+d)
            if d==1;cut((i,j),q);else;cut(q,(i,j));end
            i,j=q
            if i==0 || j==0 || i>X || j>Y || used[i,j];break;end
            used[i,j]=true
        end
    end
    z=D.explicit(h,v)
    @assert isempty(z.sinks) && isempty(z.sources)
    @assert z.B==r.B-length(paths)
    z.B
end

function readroutes(p)
    lines=readlines(p)
    @assert first(lines)=="start_x,start_y,steps"
    routes=Vector{Pt}[]
    for s in Iterators.drop(lines,1)
        x,y,w=split(s,',')
        a=parse(Int,x);b=parse(Int,y)
        r=Pt[(a,b)];@assert !isempty(w)
        for z in w
            @assert z=='N' || z=='W'
            if z=='N';b+=1;else;a-=1;end
            push!(r,(a,b))
        end
        push!(routes,r)
    end
    routes
end
function check(P,dir)
    base=joinpath(dir,"identifications")
    spec=split(strip(read(base*".spec",String)),',')
    policy=parse(Int,spec[1])
    @assert policy in 0:4
    paths=readroutes(base*".routes")
    h,v,V=initial(P)
    r=D.explicit(h,v)
    bits=policy==4 ? strip(read(base*".bits",String)) : ""
    @assert all(in("01"),bits)
    k=0
    function westward(i,j,d)
        if policy==4
            k+=1
            return bits[k]=='1'
        end
        policy==0 || (policy==2 && isodd(i+j)) || (policy==3 && d==1)
    end
    n=route!(h,v,r,paths,westward)
    @assert k==length(bits)
    if length(spec)==2
        H=quotient(P,h,v,n)
    else
        @assert length(spec)==3
        direction=Symbol(spec[2]); anchor=parse(Int,spec[3])
        S=shape(P,h,v,n,V)
        keep=cone(S,anchor,direction)
        @assert maximum(S.d[keep])<=128
        H=restrictdiagram((;P,h,v,S),keep)
        @assert gates(S,keep,direction,H)
    end
    @assert maximum(H.d)<=128
    test(d,A)=length(d)>70000 ? checkcompact(d,A) : verify(d,A)
    test(H.d,H.A)
    joins=readjoins(base*".csv")
    d,A=identify(H,joins)
    test(d,A)
    n-length(H.d)+length(d)
end
end
