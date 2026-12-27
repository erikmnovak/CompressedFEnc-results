module LT
const Pair2=Tuple{Int,Int}
struct Tile
    l::Int
    r::Int
    b::Int
    t::Int
    v::Int
end
coords(a::Tile)=(a.l,a.b)
swap(a::Tile)=Tile(a.b,a.t,a.l,a.r,a.v)
orient(T,axis)=axis==1 ? T : swap.(T)
width(T)=maximum(q->q.r,T)
height(T)=maximum(q->q.t,T)

# Segment maxima. Locations can also store the priority of a point in another order.
struct Tree
    n::Int
    data::Vector{Int}
    function Tree(m)
        n=nextpow(2,m)
        new(n,zeros(Int,2n))
    end
end
function put!(tree,j,z)
    d=tree.data
    i=tree.n+j-1
    d[i]=z
    while i>1
        i>>=1
        d[i]=max(d[2i],d[2i+1])
    end
end
function peak(tree,l,r)
    a=tree.n+l-1
    b=tree.n+r-1
    v=0
    while a<=b
        if isodd(a)
            v=max(v,tree.data[a])
            a+=1
        end
        if iseven(b)
            v=max(v,tree.data[b])
            b-=1
        end
        a>>=1
        b>>=1
    end
    v
end
function nextkey(tree,j)
    z=peak(tree,j,tree.n)
    iszero(z) ? 0 : tree.n+1-z
end
setkey!(tree,j,on)=put!(tree,j,on ? tree.n+1-j : 0)

# Adjacent rectangles on either side of each internal cut. Intervals are inclusive.
function sidepairs(T,axis)
    S=orient(T,axis)
    X=width(S)
    left=sort!([(a.r+1,a.b,i) for (i,a) in pairs(S) if a.r<X])
    right=sort!([(a.l,a.b,i) for (i,a) in pairs(S) if a.l>1])
    out=NTuple{5,Int}[]
    i=j=1
    while i<=length(left)
        x,y,u=left[i]
        z,w,v=right[j]
        lo,hi=max(y,w),min(S[u].t,S[v].t)
        @assert x==z && lo<=hi
        push!(out,(x,lo,hi,u,v))
        i+=(hi==S[u].t)
        j+=(hi==S[v].t)
    end
    @assert j==length(right)+1
    out
end
# Offline point location for all samples, including endpoints used by the diagram.
function lookup(T,points)
    X,Y=width(T),height(T)
    starts=[Int[] for _=1:X]
    ends=[Int[] for _=1:X+1]
    queries=[Int[] for _=1:X]
    for (i,a) in pairs(T)
        push!(starts[a.l],i)
        push!(ends[a.r+1],i)
    end
    for (i,p) in pairs(points)
        push!(queries[p[1]],i)
    end
    tree=Tree(Y)
    who=zeros(Int,Y)
    out=zeros(Int,length(points))
    for x=1:X
        for i in ends[x]
            put!(tree,T[i].b,0)
        end
        for i in starts[x]
            b=T[i].b
            put!(tree,b,b)
            who[b]=i
        end
        for i in queries[x]
            y=points[i][2]
            a=who[peak(tree,1,y)]
            @assert T[a].l<=x<=T[a].r && T[a].b<=y<=T[a].t
            out[i]=a
        end
    end
    out
end

# Each strip is a list of (lower band, upper band, old label), in vertical order.
# The center column contains the attained pairs. Fill outwards only at the extrema.
end
const Pt=Tuple{Int,Int}
const Tri=NTuple{3,Int}
const Box=NTuple{5,Int}
function runs(w)
    a=sort!([(abs(Int(i)),Int(b)+1,Int(c)) for (i,b,c) in w])
    out=Tri[]
    for (i,b,c) in a
        @assert b<=c
        if !isempty(out) && out[end][1]==i && b<=out[end][3]+1
            out[end]=(i,out[end][2],max(c,out[end][3]))
        else
            push!(out,(i,b,c))
        end
    end
    out
end
span(w)=sum(a->a[3]-a[2]+1,w;init=0)

# A run whose top or bottom changes must touch one of the two rows of a
# toggled cut. A fixed run can split horizontally only at a marked edge.
function tiles(X,Y,H,V)
    flip=[Int[] for _=1:X+1]
    for (y,b,c) in V
        push!(flip[b],y);push!(flip[c+1],y)
    end
    split=[Pt[] for _=1:X]
    for (x,b,t) in H;push!(split[x+1],(b,t));end
    active=LT.Tree(Y); prev=LT.Tree(Y)
    present=falses(Y);present[Y]=true
    LT.setkey!(active,Y,true);LT.put!(prev,Y,Y)
    start=ones(Int,Y);bottom=ones(Int,Y)
    out=LT.Tile[];touched=Int[];used=falses(Y)
    function touch(y)
        t=LT.nextkey(active,y)
        if !used[t];used[t]=true;push!(touched,t);end
        t
    end
    function collectends(x)
        empty!(touched)
        for y in flip[x];touch(y);touch(y+1);end
        for (a,b) in split[x]
            while a<=b;a=touch(a)+1;end
        end
    end
    for x=1:X
        if x>1
            collectends(x)
            for t in touched
                push!(out,LT.Tile(start[t],x-1,bottom[t],t,0));used[t]=false
            end
        end
        for y in flip[x]
            present[y]=!present[y]
            LT.setkey!(active,y,present[y]);LT.put!(prev,y,present[y] ? y : 0)
        end
        collectends(x)
        for t in touched
            start[t]=x;bottom[t]=LT.peak(prev,1,t-1)+1;used[t]=false
        end
    end
    for t in findall(present);push!(out,LT.Tile(start[t],X,bottom[t],t,0));end
    @assert sum(a->(a.r-a.l+1)*(a.t-a.b+1),out)==X*Y
    out
end
function deficits(w)
    result=ntuple(_->Pt[],4)
    for (i,a,b) in w
        k=i>0 ? 0 : 2
        push!(result[k+1],(abs(i),a+1));push!(result[k+2],(abs(i),b))
    end
    foreach(sort!,result)
    result
end
function defect(w,i,j)
    ntuple(k->searchsortedlast(w[2k-1],(i,j))-searchsortedfirst(w[2k],(i,j))+1,2)
end
function template(X,Y,h,v)
    H=runs(h);V=runs(v)
    T=tiles(X,Y,H,V)
    prev=zeros(Int,length(T))
    adj=[Tri[] for _ in T]
    for (axis,w) in ((1,h),(2,v))
        D=deficits(w)
        for (a,lo,hi,i,j) in LT.sidepairs(T,axis)
            b,k=defect(D,a-1,lo)
            @assert (b,k)==defect(D,a-1,hi)
            push!(adj[i],(j,b,k))
            if axis==1 && b+k==0 && T[j].b<=T[i].b<=T[j].t<=T[i].t
                @assert prev[j]==0
                prev[j]=i
            end
        end
    end
    d=fill(-1,length(T));i0=only(findall(u->u.l==1 && u.b==1,T))
    d[i0]=0; stack=[i0]
    while !isempty(stack)
        i=pop!(stack)
        for (j,b,k) in adj[i]
            @assert d[i]>=k
            z=d[i]+b-k
            if d[j]<0;d[j]=z;push!(stack,j);end
            @assert d[j]==z
        end
    end
    @assert minimum(d)>=0
    q=zeros(Int,length(T));dims=Int[];C=Box[]
    # Tiles are emitted in nondecreasing order of their right ends.
    for (i,u) in pairs(T)
        if iszero(prev[i])
            push!(dims,d[i]);q[i]=length(dims)
        else
            @assert prev[i]<i
            q[i]=q[prev[i]];@assert dims[q[i]]==d[i]
        end
        push!(C,(u.l,u.r,u.b,u.t,q[i]))
    end
    E=Tri[]
    for (i,L) in pairs(adj),(j,b,k) in L
        if q[i]!=q[j];push!(E,(q[i],q[j],d[i]-k))
        else;@assert b+k==0;end
    end
    unique!(E)
    @assert length(E)==length(unique((i,j) for (i,j,_) in E))
    @assert sum(t->t.r-t.l+1,T)==X+span(V)
    (X=X,Y=Y,C=C,E=E,d=dims,T=T,q=q,H=H,V=V,rv=X+span(V),rh=Y+span(H))
end
function components(A,k)
    C=A.C; n=length(C);Y=A.Y
    G=[Int[] for _=1:n]
    live=BitVector([A.d[c[5]]>k for c in C])
    for ax in 1:2, (_,_,_,i,j) in LT.sidepairs(A.T,ax)
        live[i] && live[j] || continue
        push!(G[i],j); push!(G[j],i)
    end
    ev=NTuple{4,Int}[]
    for (i,(x,r,b,t,_)) in pairs(C)
        live[i] || continue
        push!(ev,(x,0,b,i),(r,1,t,i))
    end
    sort!(ev)
    tree=zeros(Int,Y)
    for (_,mode,j,i) in ev
        if mode==0
            while j<=Y
                push!(G,Int[]);u=length(G);push!(G[i],u)
                tree[j]>0 && push!(G[tree[j]],u)
                tree[j]=u;j+=j&(-j)
            end
        else
            while j>0
                tree[j]>0 && push!(G[tree[j]],i)
                j-=j&(-j)
            end
        end
    end
    f=SL.scc(G);m=maximum(f);c=zeros(Int,m)
    for i=1:n;live[i] && (c[f[i]]=1);end
    c=cumsum(c)
    id=[live[i] ? c[f[i]] : 0 for i=1:n]
    nxt=zeros(Int,length(G)); head=zeros(Int,m)
    for i in eachindex(G);nxt[i]=head[f[i]];head[f[i]]=i;end
    # For the second series all may be taken as chosen at minimal support
    # positions, one per distinct grade. A discordant pair persists from
    # the join of consecutive minima. Flag the entire component there.
    prefix=falses(m)
    if k==1
        births=sort!([(x,b) for (x,_,b,_,q) in C if A.d[q]>0])
        joins=Pt[];y=Y+1
        for (x,b) in births
            b>=y && continue
            y<=Y && push!(joins,(x,y));y=b
        end
        for i in LT.lookup(A.T,joins)
            live[i] && (prefix[f[i]]=true)
        end
        for j=m:-1:1
            i=head[j]
            while i>0
                for u in G[i];prefix[j]|=prefix[f[u]];end
                i=nxt[i]
            end
        end
    end
    h=zeros(Int,m); dep=zeros(Int,c[m]);source=zeros(Int,c[m])
    for j=1:m
        i=head[j]
        while i>0
            if i<=n && live[i]
                if !prefix[j];h[j]+=1;end
                dep[id[i]]=h[j]
                source[id[i]]=A.q[i]
                break
            end
            i=nxt[i]
        end
        i=head[j]
        while i>0
            for u in G[i]
                w=f[u]
                @assert w>=j
                h[w]=max(h[w],h[j])
            end
            i=nxt[i]
        end
    end
    # An independent sweep checks all order comparisons and uniqueness on ties.
    for sign in (-1,1)
        check=fill((0,0),Y)
        for (_,mode,j,i) in ev
            l=dep[id[i]]; val=(l,sign*id[i])
            if mode==0
                while j<=Y;check[j]=max(check[j],val);j+=j&(-j);end
            elseif l>0
                while j>0;@assert check[j]<=val;j-=j&(-j);end
            end
        end
    end
    id,dep,source
end

# disjoint vertical strips of each order interval hull, including singletons
function hulls(A,id,m)
    g=[Int[] for _=1:m]
    for (i,c) in pairs(id);c>0 && push!(g[c],i);end
    hull=Box[]
    for (c,Z) in pairs(g)
        lo=sort!([(A.T[i].l,A.T[i].b) for i in Z])
        hi=sort!([(A.T[i].r+1,A.T[i].t) for i in Z])
        for i=length(hi)-1:-1:1;hi[i]=(hi[i][1],max(hi[i][2],hi[i+1][2]));end
        ends=sort!(unique!([first.(lo);first.(hi)]))
        i=j=1;b=A.Y+1
        for u=1:length(ends)-1
            x=ends[u]
            while i<=length(lo) && lo[i][1]<=x;b=min(b,lo[i][2]);i+=1;end
            while hi[j][1]<=x;j+=1;end
            t=hi[j][2]
            b<=t && push!(hull,(x,ends[u+1]-1,b,t,c))
        end
    end
    hull
end

# Sweep intersections of two families, each consisting of disjoint boxes.
# The hull interval moves down as x increases. For each vertical adjacency
# with an active tile we only need one end of the common side.
function sides(A,k,id,dep,hull)
    m=length(dep)
    who=[Int[] for _=1:m]
    for (i,(_,_,_,_,c)) in enumerate(hull);push!(who[c],i);end
    member=[Int[] for _=1:m]
    for (i,c) in pairs(id)
        c==0 || dep[c]==0 || push!(member[c],A.q[i])
    end
    function touch(i,c,x,y)
        dep[c]>0 || return
        Z=who[c]
        l=1;r=length(Z)
        while l<r
            a=(l+r+1)>>>1
            if hull[Z[a]][1]<=x;l=a;else;r=a-1;end
        end
        u,v,b,t,j=hull[Z[l]]
        @assert u<=x<=v && j==c
        b<=y<=t && push!(member[c],A.q[i])
    end
    for (cut,l,r,i,j) in LT.sidepairs(A.T,2)
        if id[j]>0 && A.d[A.q[i]]==k;touch(i,id[j],r,cut-1);end
        if id[i]>0 && A.d[A.q[j]]==k;touch(j,id[i],l,cut);end
    end
    foreach(unique!,member)
    member
end
