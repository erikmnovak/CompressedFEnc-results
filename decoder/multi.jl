module Multi
module C
const PairScore=Tuple{Int,Int}
# A Fenwick tree with a history of increases at each node. Query the
# maximum score from pairs whose two indices are <= u and <= v.
@inline function query(T,u,v)
 z=0
 while v>0 && u>0
    a=T[v]
    if !isempty(a) && last(a)[2]>z
       if a[end][1]<=u
          z=a[end][2]
       else
          i=searchsortedlast(a,(u,typemax(Int)))
          if i>0;z=max(z,a[i][2]);end
       end
    end
    v-=v&(-v)
 end
 z
end
function update!(T,u,v,s)
 while v<=length(T)
    a=T[v]
    if isempty(a) || a[end][2]<s
       push!(a,(u,s))
    end
    v+=v&(-v)
 end
end
# Last earlier index i with rank(i,u) <= r. The farthest queried rank
# in this column is at most r, unless the whole column fits in the window.
@inline function cutoff(A,u,r,w)
  (r<0 || u==1) && return 0
  l=1;t=min(w,u-1)
  A[t+1,u]>r && return 0
  while l<t
    m=(l+t)÷2
    if A[m+1,u]<=r;t=m;else;l=m+1;end
  end
  u-l
end
end
import ..Direct.Marks as EdgeScan
# The ten interior rows. For each pair of rows use the ranks of vertical
# maps and birth coordinates of horizontal bars to exclude equalities.
function rowbars(P,y)
    perm=sortperm(P.generators); gi=invperm(perm)
    born=first.(P.generators[perm]);die=fill(P.nx+1,length(perm))
    piv=[EdgeScan.Item[] for _ in perm];w=EdgeScan.Work(length(perm))
    for k in sortperm(P.relations)
        a,b=P.relations[k]
        b>y && continue
        for i in P.columns[k]
            z=gi[i]; EdgeScan.change!(w,EdgeScan.bucket(z),EdgeScan.mask(z))
        end
        while true
            z=EdgeScan.pivot(w);z==0 && break
            if isempty(piv[z])
                EdgeScan.take!(w,piv[z]);die[z]=a
                break
            end
            for (j,u) in piv[z];EdgeScan.change!(w,j,u);end
        end
    end
    [(born[i],die[i]) for i in eachindex(perm) if P.generators[perm[i]][2]<=y && die[i]>born[i]]
end
struct Ranks
    vertical::Array{Int16,3}
    index::Matrix{Int32}
    starts::Vector{Vector{Int32}}
end
function axisranks(p,bars)
    X=p.nx;Y=p.ny-1
    V=zeros(Int16,Y,Y,X+1)
    for j=1:Y
        perm=sortperm(reverse.(p.generators));gi=invperm(perm)
        born=p.generators[perm];die=fill(X+1,length(perm))
        piv=[EdgeScan.Item[] for _ in perm];w=EdgeScan.Work(length(perm))
        for k in sortperm(p.relations)
            a,b=p.relations[k]
            b>j && continue
            for i in p.columns[k]
                z=gi[i]; EdgeScan.change!(w,EdgeScan.bucket(z),EdgeScan.mask(z))
            end
            while true
                z=EdgeScan.pivot(w);z==0 && break
                if isempty(piv[z])
                    EdgeScan.take!(w,piv[z]);die[z]=a
                    break
                end
                for (l,u) in piv[z];EdgeScan.change!(w,l,u);end
            end
        end
        delta=zeros(Int,Y,X+2)
        for (k,(x,y)) in pairs(born)
            if y<=j
                @assert x<=die[k]
                delta[y,x+1]+=1;delta[y,die[k]+1]-=1
            end
        end
        accumulate!(+,delta,delta;dims=2)
        accumulate!(+,delta,delta;dims=1)
        for x=0:X,i=1:j
            V[i,j,x+1]=delta[i,x+1]
        end
    end
    I=ones(Int32,Y,X+1)
    R=[Int32[]]
    for i=1:Y
        # Preserve multiplicity even if several bars have the same endpoints.
        events=[(a,a) for (a,b) in bars[i]]
        append!(events,[(b,-a) for (a,b) in bars[i] if b<=X])
        sort!(events)
        active=Int32[];q=1
        for x=0:X
            if q<=length(events) && events[q][1]==x
                while q<=length(events) && events[q][1]==x
                    z=events[q][2];q+=1
                    if z>0
                        push!(active,z)
                    else
                        k=searchsortedfirst(active,-z);@assert active[k]==-z;deleteat!(active,k)
                    end
                end
                push!(R,copy(active))
            end
            I[i,x+1]=isempty(active) ? 1 : length(R)
            @assert V[i,i,x+1]==length(active)
        end
    end
    Ranks(V,I,R)
end
@inline function valid(K::Ranks,i,j,d,x,u)
    X=x+1;U=u+1
    @inbounds for l=i:j
        a=Int(K.vertical[l,j,U]);b=Int(K.vertical[i,l,X])
        z=K.starts[K.index[l,X]]
        hi=min(a,b);lo=a+b-d
        if (hi<length(z) && z[hi+1]<=u) || (lo>0 && (lo>length(z) || z[lo]>u))
           return false
        end
    end
    true
end
valid(::Nothing,i,j,d,x,u)=true
# For each right endpoint x compute a lower limit on u, using the
# observed change of the vertical rank at each intervening column.
function sectionlimits(K,bars,i,j)
    X=size(K.index,2)-1
    cut=zeros(Int,X+1)
    need=zeros(Int,X+1)
    for t=1:X
        need[t+1]=Int(K.vertical[i,j,t+1])-Int(K.vertical[i,j,t])
    end
    # A rank increase at t needs that many new lower bars still alive at x.
    for (t,death) in sort(bars[i];by=last,rev=true)
        need[t+1]>0 || continue
        need[t+1]-=1
        if need[t+1]==0 && death<=X
            cut[death+1]=max(cut[death+1],t)
        end
    end
    # A decrease needs that many dying upper bars already born by u.
    for (birth,t) in sort(bars[j];by=first)
        t<=X && need[t+1]<0 || continue
        need[t+1]+=1
        if need[t+1]==0
            cut[t+1]=max(cut[t+1],birth)
        end
    end
    for t=1:X
        need[t+1]!=0 && (cut[t+1]=t)
    end
    accumulate!(max,cut,cut)
end
struct BothAxes
    K::Ranks
end
function valid(D::BothAxes,i,j,d,x,u)
    K=D.K
    valid(K,i,j,d,x,u) || return false
    a0=b0=r0=0
    for l=i:j
        a=Int(K.vertical[l,j,u+1]);b=Int(K.vertical[i,l,x+1])
        r=searchsortedlast(K.starts[K.index[l,x+1]],u)
        if l>i && !(b-b0<=r-r0<=a-a0);return false;end
        a0,b0,r0=a,b,r
    end
    # The rank lower inequality can first fail where a_t increases.
    # The difference test alone does not imply this inequality.
    lower=K.starts[K.index[i,x+1]]
    last=u
    for t in lower
        t<=last && continue
        a=searchsortedlast(lower,t)
        b=searchsortedlast(K.starts[K.index[j,t+1]],u)
        a+b-d<=K.vertical[i,j,t+1] || return false
        last=t
    end
    true
end

function generate(p)
    @assert p.ny==11
    X=p.nx
    bars=[rowbars(p,i) for i=1:p.ny]
    K=axisranks(p,bars)
    V=K.vertical
    B=BothAxes(K)
    classes=[Dict{Int,Vector{Int}}() for _=1:10]
    allpts=NTuple{3,Int}[]
    adj=Vector{Int}[]
    for i=1:10
        st=sort!(unique!(filter(x->x<=X,vcat(first.(bars[i]),last.(bars[i])))))
        for x in st
            d=Int(V[i,i,x+1])
            push!(allpts,(x,i,d))
            push!(get!(classes[i],d,Int[]),length(allpts))
            push!(adj,Int[])
        end
    end
    for i=1:9,j=i+1:10
        cut=sectionlimits(K,bars,i,j)
        for (d,lo) in classes[i]
            haskey(classes[j],d) || continue
            hi=classes[j][d]; l=1
            for v in lo
                b=allpts[v][1]
                while l<=length(hi) && allpts[hi[l]][1]<cut[b+1];l+=1;end
                for t=l:length(hi)
                    u=hi[t];a=allpts[u][1]
                    a>b && break
                    valid(B,i,j,d,b,a) && push!(adj[u],v)
                end
            end
        end
    end
    S=[K.starts[K.index[i,x+1]] for (x,i,d) in allpts]
    for i in eachindex(adj)
        sort!(adj[i];rev=true)
        @assert allunique(adj[i]) && length(S[i])==allpts[i][3]
    end
    (;allpts,adj,S)
end
# Form a network with unit capacity at each occurrence on the left,
# at each set of alternatives, and at each occurrence on the right.
mutable struct Net
    to::Vector{Int32}
    cap::Vector{Int32}
    adj::Vector{Vector{Int32}}
end
Net(n)=Net(Int32[],Int32[],[Int32[] for i=1:n])
function addarc!(g,u,v,cap)
    push!(g.to,v);push!(g.cap,cap);push!(g.adj[u],length(g.to))
    push!(g.to,u);push!(g.cap,0);push!(g.adj[v],length(g.to))
end
function calculate(g,s,t)
    n=length(g.adj);dist=zeros(Int,n);q=zeros(Int,n);cur=ones(Int,n);m=0
    function push1(x)::Bool
        x==t && return true
        a=g.adj[x]
        while cur[x]<=length(a)
            e=a[cur[x]]
            if g.cap[e]>0
                y=g.to[e]
                if dist[y]==dist[x]+1 && push1(y)
                    g.cap[e]-=1;g.cap[isodd(e) ? e+1 : e-1]+=1;return true
                end
            end
            cur[x]+=1
        end
        dist[x]=-1
        false
    end
    while true
        fill!(dist,-1);dist[s]=0
        h=k=1;q[k]=s
        while h<=k
            u=q[h];h+=1
            for a in g.adj[u]
                g.cap[a]==0 && continue
                v=g.to[a]
                if dist[v]==-1
                    dist[v]=dist[u]+1
                    k+=1;q[k]=v
                end
            end
        end
        dist[t]<0 && break
        fill!(cur,1)
        while push1(s);m+=1;end
    end
    m,dist.>=0
end
function flowcover(n,parts)
    s=2n+2length(parts)+1;t=s+1
    g=Net(t)
    for i=1:n;addarc!(g,s,i,1);addarc!(g,n+i,t,1);end
    for (i,L) in pairs(parts)
        x=2n+2i-1
        addarc!(g,x,x+1,1)
        a=b=0
        for (u,v) in L
            if a!=u;addarc!(g,u,x,n+1);a=u;end
            if b!=v;addarc!(g,x+1,n+v,n+1);b=v;end
        end
    end
    m,r=calculate(g,s,t)
    left=.!r[1:n];right=r[n+1:2n]
    keep=[i for i in eachindex(parts) if r[2n+2i-1] && !r[2n+2i]]
    @assert m==length(keep)+count(left)+count(right)
    (;m,left,right,keep)
end
# The lists of candidates use the order of the upper row first, and the
# reverse order of the lower row to break ties. Row indices start at one.
const Edge=Tuple{Int32,Int32}
function rowdata(A,w)
    xs=[Int[] for _=1:10]
    for (x,i,d) in A
        push!(xs[i],x)
    end
    off=cumsum([0;length.(xs)])
    @assert all(issorted,xs) && all(allunique,xs)
    (;xs,off,w)
end
function windows(D,S)
    W=[zeros(Int16,D.w+1,length(t)) for t in D.xs]
    for (i,t) in pairs(D.xs), u in eachindex(t)
        b=S[D.off[i]+u]
        r=length(b)
        for k=0:min(D.w,u-1)
            while r>0 && b[r]>t[u-k]
                r-=1
            end
            W[i][k+1,u]=r
        end
    end
    W
end
# For a rank above r both backwards distances must be less than w.
# Below or at r admit every pair, which can only split the classes.
function nextscore(u,v,A,B,F,prev,w)
    hi=C.query(F,u-1,v-1)
    hi==0 && return 1
    r=max(u>w ? Int(A[w+1,u]) : -1,v>w ? Int(B[w+1,v]) : -1)
    a=C.cutoff(A,u,r,w);b=C.cutoff(B,v,r,w)
    z=C.query(F,a,b)
    z==hi && return hi+1
    for j=v-1:-1:b+1
        if (v-j)%8==0
            hi=C.query(F,u-1,j)
            hi<=z && break
        end
        target=B[v-j+1,v]
        for (i,s) in Iterators.reverse(prev[j])
            i<=a && break
            s<=z && continue
            d=A[1+u-i,u]
            d<target && break
            if d==target
                z=s
                z>=hi && return z+1
            end
        end
    end
    z+1
end
function grouping(g,D,W;ranked=true)
    A=g.allpts;xs=D.xs;off=D.off
    out=Vector{Edge}[]
    for i=2:10
        trees=[[C.PairScore[] for _ in y] for y in xs[1:i-1]]
        prev=deepcopy(trees)
        ps=[Vector{Edge}[] for _=1:i-1]
        tails=[Int[] for _=1:i-1]
        for u in eachindex(xs[i])
            t=off[i]+u
            for k in g.adj[t]
                j=A[k][2];v=k-off[j]
                if ranked
                    s=nextscore(u,v,W[i],W[j],trees[j],prev[j],D.w)
                    C.update!(trees[j],u,v,s)
                    push!(prev[j][v],(u,s))
                else
                    T=tails[j];s=searchsortedfirst(T,v)
                    s>length(T) ? push!(T,v) : (T[s]=v)
                end
                if length(ps[j])<s
                    @assert s==length(ps[j])+1
                    push!(ps[j],Edge[])
                end
                push!(ps[j][s],(t,k))
            end
        end
        for p in ps;append!(out,p);end
    end
    out
end
# Independent verification from the sorted lists of birth coordinates.
# For each later edge (u,v), the minimum second coordinate up to the
# cutoff in the first excludes the whole rectangle of small ranks.
@inline function lastsmall(x,u,B,r)
    r<0 && return 0
    r>=length(B) && return u-1
    min(u-1,searchsortedfirst(x,B[r+1])-1)
end
function inspectpart(A,S,D,P,ranked)
    j=A[first(P)[1]][2];i=A[first(P)[2]][2]
    @assert j>i
    X=D.xs[j];Y=D.xs[i];w=D.w
    h=D.off[j];l=D.off[i]
    minimums=Vector{Int32}(undef,length(P))
    low=typemax(Int32)
    for (k,(p,q)) in pairs(P)
        @assert j==A[p][2] && i==A[q][2] && A[p][3]==A[q][3]
        k>1 && @assert P[k-1][1]<p || (P[k-1][1]==p && P[k-1][2]>q)
        if low<q
            @assert ranked
            u=p-h;v=q-l
            a=S[p];b=S[q]
            r=max(u>w ? searchsortedlast(a,X[u-w]) : -1,
                  v>w ? searchsortedlast(b,Y[v-w]) : -1)
            c=h+lastsmall(X,u,a,r);d=l+lastsmall(Y,v,b,r)
            t=searchsortedlast(P,(c,typemax(Int32)),1,k-1,Base.Order.Forward)
            @assert t==0 || minimums[t]>d
            for m=k-1:-1:t+1
                x,y=P[m]
                if x<p && d<y<q
                    @assert searchsortedlast(a,A[x][1])!=searchsortedlast(b,A[y][1])
                end
            end
        end
        minimums[k]=low=min(low,q)
    end
end
function inspect(g,S,D,parts,c,ranked)
    # Verify coverage for the proposed cut and for the list without stars.
    active=falses(length(parts));active[c.keep].=true
    back=[Int32[] for _ in g.adj]
    for (k,L) in pairs(parts)
        inspectpart(g.allpts,S,D,L,ranked)
        for (a,b) in L
            @assert active[k] || c.left[a] || c.right[b]
            push!(back[a],b)
        end
    end
    for i in eachindex(back)
        @assert sort!(back[i];rev=true)==g.adj[i]
    end
    n=length(g.adj)+1
    l=count(c.left);r=count(c.right);b=count(active)
    @assert c.m==l+r+b
    (length(parts),l,r,b,n-c.m)
end
# Retain an induced sublist of the old sample. Every selected grade in
# each row remains separated from the next one by a noninvertible edge.
function subset(g,drop)
    keep=findall(.!drop)
    new=zeros(Int,length(drop));new[keep]=eachindex(keep)
    adj=[[new[v] for v in g.adj[k] if !drop[v]] for k in keep]
    (;adj,allpts=g.allpts[keep],S=g.S[keep])
end
# Each class stores its pairs in the order in which they were encountered.
# L[i] is the least second coordinate among the first i pairs of P.
# a,b are the last positions whose ranks are at most the common cutoff.
function accepts(P,L,p,q,a,b,A,B,u,v)
    isempty(P) && return true
    last(L)>=q && return true
    first(P)[1]<=a && first(L)<=b && return false
    last(P)[1]<=a && return last(L)>b
    m=(length(P)+1)>>>1
    @inbounds P[m][1]<=a && L[m]<=b && return false
    @inbounds for i=length(P):-1:1
        x,y=P[i]
        x<=a && return L[i]>b
        x<p && b<y<q && A[1+p-x,u]==B[1+q-y,v] && return false
    end
    true
end
function greedyclasses(g,D,W)
    w=D.w;xs=D.xs;off=D.off
    out=Vector{Edge}[]
    for i=2:10
        ps=[Vector{Edge}[] for _=1:i-1]
        ms=[Vector{Int32}[] for _=1:i-1]
        # If the first pair of every earlier group fits below both cutoffs,
        # none of these groups can accept the new pair. Skip that prefix.
        starts=[Int[] for _=1:i-1]
        highest=[Int[] for _=1:i-1]
        for u in eachindex(xs[i])
            p=off[i]+u
            for q in g.adj[p]
                j=g.allpts[q][2];v=q-off[j]
                A=W[i];B=W[j]
                r=max(u>w ? Int(A[w+1,u]) : -1,v>w ? Int(B[w+1,v]) : -1)
                a=C.cutoff(A,u,r,w)+off[i];b=C.cutoff(B,v,r,w)+off[j]
                k=1+min(searchsortedlast(starts[j],a),searchsortedlast(highest[j],b))
                while k<=length(ps[j])
                    accepts(ps[j][k],ms[j][k],p,q,a,b,A,B,u,v) && break
                    k+=1
                end
                if k>length(ps[j])
                    push!(ps[j],Edge[]);push!(ms[j],Int32[])
                    push!(starts[j],p)
                    push!(highest[j],isempty(highest[j]) ? q : max(q,last(highest[j])))
                end
                push!(ps[j][k],(p,q))
                L=ms[j][k];push!(L,isempty(L) ? q : min(last(L),q))
            end
        end
        for p in ps;append!(out,p);end
    end
    out
end
# Sort by one of the two row indices. Each trial returns its parts in the
# fixed order expected by inspect, regardless of the order used to find them.
function pairedges(E,D,W,i,j,flip)
    if flip
        E=sort!([(b,a) for (a,b) in E];by=z->(z[1],-z[2]))
        i,j=j,i
    end
    A=W[i];B=W[j];w=D.w
    ps=Vector{Edge}[];ms=Vector{Int32}[]
    starts=Int[];hi=Int[]
    for (p,q) in E
        u=p-D.off[i];v=q-D.off[j]
        r=max(u>w ? Int(A[w+1,u]) : 0,v>w ? Int(B[w+1,v]) : 0)
        a=C.cutoff(A,u,r,w)+D.off[i];b=C.cutoff(B,v,r,w)+D.off[j]
        k=1+min(searchsortedlast(starts,a),searchsortedlast(hi,b))
        while k<=length(ps) && !accepts(ps[k],ms[k],p,q,a,b,A,B,u,v)
            k+=1
        end
        if k>length(ps)
            push!(ps,Edge[]);push!(ms,Int32[]);push!(starts,p)
            push!(hi,isempty(hi) ? q : max(q,last(hi)))
        end
        push!(ps[k],(p,q));L=ms[k];push!(L,isempty(L) ? q : min(q,last(L)))
    end
    if flip
        for L in ps
            map!(reverse,L,L)
            sort!(L;by=e->(e[1],-e[2]))
        end
    end
    ps
end
# If all members of a part fit elsewhere, redistribute them and delete
# that part. They remain mutually incompatible when moved together.
function compact!(ps,D,W,i,j,tune=false)
    length(ps)<2 && return ps
    x=D.off[i];y=D.off[j]; A=W[i];B=W[j];w=D.w
    # Store local positions and the two forward cutoffs.
    function mark(e)
        p,q=e; u=Int(p-x);v=Int(q-y)
        r=max(u>w ? Int(A[w+1,u]) : 0,v>w ? Int(B[w+1,v]) : 0)
        a=C.cutoff(A,u,r,w);b=C.cutoff(B,v,r,w)
        (Int32(u),Int32(v),Int32(a),Int32(b))
    end
    function fail(z,t)
        u,v,a,b=z; k,l,_,_=t
        k<u && l<v || return false
        k<=a && l<=b && return true
        (k<=a || l<=b) && return false
        @inbounds A[1+u-k,u]==B[1+v-l,v]
    end
    function allowed(L,t)
        for z in L
            (fail(z,t) || fail(t,z)) && return false
        end
        true
    end
    M=[mark.(L) for L in ps]
    order=sortperm(M;by=length)
    for k in order
        L=M[k]; isempty(L) && continue
        # The members of L are already mutually incompatible.
        newpos=Int[]
        for z in L
            h=0
            for j in 1:length(M)-1
                r=k-j
                if r>=1 && !isempty(M[r]) && allowed(M[r],z)
                    h=r;break
                end
                r=k+j
                if r<=length(M) && !isempty(M[r]) && allowed(M[r],z)
                    h=r;break
                end
            end
            h==0 && break
            push!(newpos,h)
        end
        length(newpos)==length(L) || continue
        for (h,z) in zip(newpos,L)
            push!(M[h],z)
        end
        empty!(L)
    end
    if tune && length(M)>2
        # Try one extra move when a group blocks a reassignment.
        for pass=1:2
            order=sortperm(M;by=length)
            for h in order
                isempty(M[h]) && continue
                L=M[h]
                length(L)>160 && continue
                trial=copy(L)
                keep=empty(L)
                for i in eachindex(trial)
                    z=trial[i]
                    moved=false
                    for dist=1:length(M)-1, r in (h+dist,h-dist)
                        1<=r<=length(M) && !isempty(M[r]) || continue
                        allowed(M[r],z) || continue
                        push!(M[r],z);moved=true;break
                    end
                    if !moved
                        for dist=1:min(14,length(M)-1), r in (h-dist,h+dist)
                            1<=r<=length(M) && !isempty(M[r]) || continue
                            hit=0
                            for (j,t) in enumerate(M[r])
                                if fail(z,t) || fail(t,z)
                                    if hit>0;hit=-1;break;end
                                    hit=j
                                end
                            end
                            hit>0 || continue
                            v=M[r][hit]
                            dest=findfirst(s->s!=h && s!=r && !isempty(M[s]) && allowed(M[s],v),eachindex(M))
                            dest===nothing && continue
                            push!(M[dest],v);M[r][hit]=z;moved=true;break
                        end
                    end
                    if !moved
                        append!(keep,view(trial,i:length(trial)))
                        break
                    end
                end
                M[h]=keep
            end
        end
    end
    ans=Vector{Edge}[]
    for L in M
        isempty(L) && continue
        push!(ans,sort!(Edge[(p+x,q+y) for (p,q,_,_) in L];by=e->(e[1],-e[2])))
    end
    ans
end
function backwards(D,W)
    @assert D.w>=maximum(length,D.xs)
    R=similar.(W)
    for i in eachindex(W)
        A=W[i];B=R[i];m=size(A,2)
        for j in 1:m,k in 0:j-1
            B[k+1,1+m-j+k]=A[k+1,j]
        end
    end
    R
end
function reverseparts(E,D,R,i,j,flip)
    a=1+D.off[i]+D.off[i+1];b=1+D.off[j]+D.off[j+1]
    H=Edge[(a-x,b-y) for (x,y) in Iterators.reverse(E)]
    ps=pairedges(H,D,R,i,j,flip)
    for L in ps
        map!(p->(a-p[1],b-p[2]),L,L)
        reverse!(L)
    end
    ps
end
function cover2(g,D,W,mode)
    R=mode>=5 ? backwards(D,W) : nothing
    parts=Vector{Edge}[]
    for i=2:10
        E=[Edge[] for j in 1:i-1]
        for p=D.off[i]+1:D.off[i+1],q in g.adj[p]
            push!(E[g.allpts[q][2]],(p,q))
        end
        for j in eachindex(E)
            a=mode==2 ? nothing : pairedges(E[j],D,W,i,j,false)
            b=mode==1 ? nothing : pairedges(E[j],D,W,i,j,true)
            ps=mode==1 || (mode>=3 && length(a)<=length(b)) ? a : b
            mode>=4 && (ps=compact!(ps,D,W,i,j))
            if mode>=5
                for flip in (false,true)
                    test=compact!(reverseparts(E[j],D,R,i,j,flip),D,W,i,j)
                    length(test)<length(ps) && (ps=test)
                end
            end
            mode>=6 && (ps=compact!(ps,D,W,i,j,true))
            append!(parts,ps)
        end
    end
    parts
end

# Remove endpoints charged by the cut. Any remaining candidate must be in
# a paid class. Keeping a grade only once can improve the lower bound.
function recover(p,method,r,L,emit=nothing;witness=nothing)
    w=parse(Int,r["window"])
    rounds=parse(Int,get(r,"round","1"))
    mode=parse(Int,get(r,"mode","0"))
    how=method=="refined_covers" ? r["method"] : "layers"
    g=generate(p)
    for k=1:rounds
        D=rowdata(g.allpts,w)
        mode>=5 && (D=merge(D,(;w=maximum(length,D.xs))))
        W=windows(D,g.S)
        P=mode>0 ? cover2(g,D,W,mode) :
          how=="first_fit" ? greedyclasses(g,D,W) : grouping(g,D,W)
        c=flowcover(length(g.adj),P)
        value=last(inspect(g,g.S,D,P,c,true))
        drop=c.left .| c.right
        if k==rounds
            @assert value==L
            if emit!==nothing
                emit(0,0)
                for (i,(x,y,_)) in pairs(g.allpts)
                    drop[i] || emit(x,y)
                end
            end
            if witness!==nothing
                for (i,t) in pairs(c.keep), (a,b) in P[t]
                    (drop[a] || drop[b]) && continue
                    x,y,_=g.allpts[a];u,v,_=g.allpts[b]
                    witness(i,x,y,u,v)
                end
            end
            @assert 1+length(drop)-count(drop)-length(c.keep)>=L
            return L
        end
        g=subset(g,drop)
    end
    error("Invalid number of rounds")
end
end
