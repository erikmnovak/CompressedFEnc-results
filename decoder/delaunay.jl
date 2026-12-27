module Delaunay
import ..Direct
include("strips.jl")
include("diagram.jl")
# A second path check. It keeps zero composites as explicit vectors,
# using propagation from each source instead of JoinWitness's reverse scan.
function checkpaths(d,A,part,B=nothing)
    n=maximum(part)
    dim=fill(-1,n);adj=[Tuple{Int,Vector{UInt64}}[] for _ in 1:n]
    deg=zeros(Int,n)
    for i in eachindex(d)
        x=part[i]
        @assert dim[x] in (-1,d[i])
        dim[x]=d[i]
        B===nothing || (@assert sort(B[i])==collect(1:d[i]))
    end
    @assert all(t->0<=t<=64,dim)
    for ((i,j),M) in A
        x=part[i];y=part[j]
        @assert length(M)==dim[x] && all(w->dim[y]==64 || w>>dim[y]==0,M)
        F=M
        if B!==nothing
            F=zeros(UInt64,dim[x])
            for k in eachindex(M)
                @assert ispow2(M[k])
                F[B[i][k]]=UInt64(1)<<(B[j][trailing_zeros(M[k])+1]-1)
            end
        end
        if x==y
            @assert all(k->F[k]==UInt64(1)<<(k-1),eachindex(F))
        else
            push!(adj[x],(y,F));deg[y]+=1
        end
    end
    topo=findall(iszero,deg)
    for x in topo,(y,_) in adj[x]
        deg[y]-=1
        deg[y]==0 && push!(topo,y)
    end
    @assert length(topo)==n
    seen=zeros(Int,n);known=zeros(UInt64,maximum(dim),n);reach=0
    for (k,u) in pairs(topo)
        for i=1:dim[u]; known[i,u]=UInt64(1)<<(i-1);end
        seen[u]=u
        for j=k:n
            x=topo[j]
            seen[x]==u || continue
            reach+=1
            for (y,F) in adj[x]
                for i=1:dim[u]
                    v=known[i,x];out=zero(UInt64)
                    while v!=0
                        out⊻=F[trailing_zeros(v)+1];v&=v-1
                    end
                    seen[y]!=u || (@assert known[i,y]==out)
                    known[i,y]=out
                end
                seen[y]=u
            end
        end
    end
    n,reach
end

# For the series with a nonzero common line, reconstruct its partition
# of positive runs and verify every comparison, then add the zero label.
# Pick levels using just true comparable pairs of positive rectangles.
function assigned(z,d,c,mode)
    mode==0 && return z.level
    R=[t for t in c if d[t[5]]>1]
    ks=sort(collect(keys(z.anchor)))
    next=[Int[] for _ in 1:maximum(ks)]
    count=zeros(Int,length(next));preferred=copy(count)
    for i in eachindex(d)
        d[i]>1 || continue
        u=z.id[i];count[u]+=1;preferred[u]=max(preferred[u],d[i])
    end
    for (x,_,b,_,i) in R
        u=z.id[i]
        for (_,r,_,t,j) in R
            v=z.id[j]
            if x<=r && b<=t && u!=v
                @assert u<v
                push!(next[u],v)
            end
        end
    end
    latest=fill(z.levels,length(next));early=ones(Int,length(next))
    for u in reverse(ks)
        unique!(next[u])
        for v in next[u];latest[u]=min(latest[u],latest[v]-1);end
    end
    mode==1 && return [d[i]>1 ? latest[z.id[i]] : 0 for i in eachindex(d)]
    used=zeros(Int,z.levels);lev=copy(early)
    for u in ks
        lo=early[u];hi=latest[u];@assert lo<=hi
        w=preferred[u]
        a=lo
        if count[u]>1 || w>2
            if mode==2
                a=argmax(j->(used[j]>=w,used[j]>2,trailing_zeros(j)),lo:hi)
            elseif mode==3
                a=argmax(j->trailing_zeros(j),lo:hi)
            elseif mode==4
                a=argmax(j->(used[j]>=w,used[j]>2,j),lo:hi)
            elseif mode==5
                a=argmax(j->(used[j]>=w,used[j]>2,-j),lo:hi)
            else
                a=argmax(j->(mod(j,mode-3)==0,-j),lo:hi)
            end
        end
        lev[u]=a;used[a]=max(used[a],w)
        for v in next[u];early[v]=max(early[v],a+1);end
    end
    [d[i]>1 ? lev[z.id[i]] : 0 for i in eachindex(d)]
end
function refinegrid(p,d,e,c;rule=0)
    X,Y=p.nx,p.ny
    l=max.(d.-1,0)
    z=SL.reach(X,Y,l,filter(a->l[a[1]]>0 && l[a[2]]>0,e),c)
    lev=assigned(z,d,c,rule÷10)
    grid=zeros(Int32,Y+1,X+1)
    h=similar(grid)
    for (x,r,b,t,i) in c
        grid[b+1:t+1,x:r].=i
        h[b+1:t+1,x:r].=d[i]>1 ? lev[i] : 0
    end
    for x in 2:X+1,y in 2:Y+1
        h[y,x]=max(h[y,x],h[y-1,x],h[y,x-1])
    end
    next=fill(z.levels+1,Y+2)
    index=Dict{Tuple{Int,Int},Int}()
    ds=Int[]
    for x=X+1:-1:1,y=Y+1:-1:1
        i=grid[y,x]
        next[y]=d[i]>1 ? lev[i] : min(next[y],next[y+1])
        if d[i]==0
            grid[y,x]=0;continue
        end
        @assert h[y,x]<=next[y]
        r=2h[y,x]-(h[y,x]==next[y])
        if h[y,x]!=next[y]
            method=mod(rule,10)
            if method==1
                r=2(next[y]-1)
            elseif method==2
                r=2((h[y,x]+next[y]-1)÷2)
            elseif method==3
                r+=2(z.levels+1)*next[y]
            end
        end
        key=(Int(i),Int(r))
        n=get(index,key,0)
        if n==0;push!(ds,d[i]);n=length(ds);index[key]=n;end
        grid[y,x]=n
    end
    grid,ds
end
function droot!(parent,i)
    @assert parent[i]!=0
    while parent[i]!=i
        parent[i]=parent[parent[i]];i=parent[i]
    end
    i
end
function relmap(parent,src,ix)
    UInt64[UInt64(1)<<(ix[droot!(parent,i)]-1) for i in src]
end
function finishrun!(A,seen,q,curr,inc)
    order=JW.id(length(curr))
    if length(curr)>1 && seen[q]
        k=findfirst(a->a[1]==q,inc)
        @assert !isnothing(k)
        perm=trailing_zeros.(inc[k][2]).+1
        @assert sort(perm)==collect(eachindex(curr))
        curr[:]=curr[perm]
        order=order[invperm(perm)]
    end
    seen[q]=true
    for (r,M) in inc
        F=JW.compose(order,M)
        if r==q; @assert F==JW.id(length(curr))
        else; JW.arc!(A,r,q,F);end
    end
    empty!(inc)
end
# Work directly on the graph of identifications at each grade. Check the
# chosen classifier on every horizontal and vertical edge of the full grid.
function setarcs(p,grid,ds)
    X,Y=p.nx,p.ny
    @assert all(C->length(C)==2,p.columns)
    G=sortperm(p.generators;by=reverse);R=sortperm(p.relations;by=reverse)
    prev=[Int[] for _ in 0:Y]
    parent=zeros(Int,length(G)); ix=copy(parent)
    A=JW.Arcs();seen=falses(length(ds))
    inc=Tuple{Int,JW.Mat}[]
    for x=0:X
        g=r=1;active=Int[];curr=Int[];q=0
        for y=0:Y
            while g<=length(G) && p.generators[G[g]][2]==y
                i=G[g];g+=1
                p.generators[i][1]<=x || continue
                parent[i]=i;push!(active,i)
            end
            while r<=length(R) && p.relations[R[r]][2]==y
                i=R[r];r+=1
                p.relations[i][1]<=x || continue
                a,b=p.columns[i];u=droot!(parent,a);v=droot!(parent,b)
                if u!=v;parent[v]=u;deleteat!(active,something(findfirst(==(v),active)));end
            end
            w=Int(grid[y+1,x+1]);old=x==0 ? 0 : Int(grid[y+1,x])
            if w==0
                @assert isempty(active) && old==0 && q==0
                continue
            end
            @assert ds[w]==length(active)
            if q!=w
                q==0 || finishrun!(A,seen,q,curr,inc)
                lower=curr;curr=copy(active)
            end
            # curr distinguishes exactly the classes at this grade. When it
            # continues the previous run, its order gives vertical identity.
            for i in active;ix[i]=0;end
            for k in eachindex(curr)
                a=droot!(parent,curr[k])
                @assert ix[a]==0
                ix[a]=k
            end
            if q!=w
                q==0 || push!(inc,(q,relmap(parent,lower,ix)))
                q=w
            end
            if old!=0
                # All horizontal maps along two unchanged runs agree by
                # functoriality. Recheck their values even in the interior.
                if !isempty(inc) && last(inc)[1]==old
                    M=last(inc)[2];@assert length(M)==length(prev[y+1])
                    for k in eachindex(M)
                        @assert M[k]==UInt64(1)<<(ix[droot!(parent,prev[y+1][k])]-1)
                    end
                else
                    push!(inc,(old,relmap(parent,prev[y+1],ix)))
                end
            end
            prev[y+1]=curr
        end
        q==0 || finishrun!(A,seen,q,curr,inc)
    end
    @assert all(seen)
    A
end

function positive(p,h,v,r)
    code=parse(Int,r[2]);@assert code>=0
    if isodd(code)
        p=(;generators=reverse.(p.generators),relations=reverse.(p.relations),
           columns=p.columns,nx=p.ny,ny=p.nx)
        h,v=v,h
    end
    d,e,c=SL.thin(p.nx,p.ny,NTuple{3,Int}.(h),NTuple{3,Int}.(v))
    grid,D=refinegrid(p,d,e,c;rule=code÷2)
    A=setarcs(p,grid,D)
    a=parse.(Int,split(r[7],'|')); b=[parse.(Int,split(s,'.')) for s in split(r[8],'|')]
    @assert length(a)==length(b)==length(D)==parse(Int,r[3])
    n,q=checkpaths(D,A,a,b)
    @assert n+1==parse(Int,r[4]) && q==parse(Int,r[6])
    n+1
end

# In the other series, separate the hulls into ordered levels. Each level
# uses the recorded quotient of its local diagrams and its changes of basis.
include("hulls.jl")
function greedy(d,A,order)
    C=JW.closegraph(d,A)
    live=trues(length(d)); owner=collect(eachindex(d))
    pools=[Int[] for _ in 0:maximum(d)]
    for y in order
        pool=pools[1+d[y]]
        for x in pool
            JW.mergeable(C,x,y,live) || continue
            JW.connect!(C,x,y);JW.connect!(C,y,x)
            live[y]=false;owner[y]=x;break
        end
        live[y] && push!(pool,y)
    end
    cumsum(live)[owner]
end
function slots(B,p,swap)
    A=B.A
    rect=[Int[] for _=1:B.m];gs=deepcopy(rect);rs=deepcopy(rect)
    ev=NTuple{4,Int}[]
    for (i,(x,r,b,t,c)) in pairs(B.hull)
        length(B.member[c])>1 || continue
        push!(rect[c],i)
        push!(ev,(x,1,b,i),(r+1,0,b,i))
    end
    orient(z)=swap ? (z[2]+1,z[1]+1) : (z[1]+1,z[2]+1)
    for (type,pts) in ((2,p.generators),(3,p.relations)),(j,pt) in pairs(pts)
        x,y=orient(pt);push!(ev,(x,type,y,j))
    end
    tree=LT.Tree(A.Y);at=zeros(Int,A.Y)
    for (_,mode,y,i) in sort!(ev)
        if mode<2
            at[y]=mode*i;LT.put!(tree,y,mode*y)
        else
            j=LT.peak(tree,1,y)
            j==0 && continue
            _,_,_,t,c=B.hull[at[j]]
            y<=t && push!(mode==2 ? gs[c] : rs[c],i)
        end
    end
    mass=zeros(Int,B.m)
    for (i,(x,r,b,t,q)) in pairs(A.C)
        c=B.id[i]; c==0 || (mass[c]+=(r-x+1)*(t-b+1)*(A.d[q]-B.k))
    end
    (;rect,gs,rs,mass)
end
struct Chart
    c::Int
    xx::Vector{Int}
    yy::Vector{Int}
    address::Matrix{Int}
    d::Vector{Int}
    a::JW.Arcs
end
function localchart(B,p,swap,s,c;maxg=32,maxr=80,cap=180)
    g=s.gs[c];r=s.rs[c]
    (isempty(g) || length(g)>maxg || length(r)>maxr) && return nothing
    orient(z)=swap ? (z[2]+1,z[1]+1) : (z[1]+1,z[2]+1)
    G=orient.(p.generators[g]);R=orient.(p.relations[r])
    idx=Dict(x=>j for (j,x) in pairs(g))
    mat=[[idx[v] for v in p.columns[j] if haskey(idx,v)] for j in r]
    q=Direct.rankgrid(G,R,mat,0)
    xx=sort!(unique!(first.([G;R])));yy=sort!(unique!(last.([G;R])))
    D,A,coords=JW.grid(q)
    live=falses(length(D));mass=0
    for j in s.rect[c]
        x,u,y,v,_=B.hull[j]
        for a=searchsortedlast(xx,x)+1:searchsortedlast(xx,u)+1,b=searchsortedlast(yy,y)+1:searchsortedlast(yy,v)+1
            i=coords[a,b];live[i]=true
            x1=a==1 ? x : max(x,xx[a-1]);x2=a>length(xx) ? u : min(u,xx[a]-1)
            y1=b==1 ? y : max(y,yy[b-1]);y2=b>length(yy) ? v : min(v,yy[b]-1)
            @assert x1<=x2 && y1<=y2
            mass+=(x2-x1+1)*(y2-y1+1)*D[i]
        end
    end
    mass==s.mass[c] || return nothing
    count(live)<=cap || return nothing
    idx2=cumsum(live).*live
    a=JW.Arcs()
    for ((i,j),M) in A
        live[i] && live[j] && i!=j && JW.arc!(a,idx2[i],idx2[j],M)
    end
    Chart(c,xx,yy,idx2[coords],D[live],a)
end
function relabel(d,A,o)
    dim=fill(-1,maximum(o));b=JW.Arcs()
    for i in eachindex(o)
        @assert dim[o[i]] in (-1,d[i])
        dim[o[i]]=d[i]
    end
    for ((i,j),M) in A
        if o[i]==o[j]
            @assert M==JW.id(d[i])
        else
            JW.arc!(b,o[i],o[j],M)
        end
    end
    dim,b
end
function combine(charts)
    d=Int[];a=JW.Arcs()
    for g in charts
        k=length(d);append!(d,g.d)
        for ((i,j),M) in g.a; a[i+k,j+k]=M;end
    end
    d,a
end
# Try to orient all incomparable pairs. Check both total orders at the end.
function collapse(g)
    d,a=g.d,g.a
    o1=greedy(d,a,collect(eachindex(d)))
    o2=greedy(d,a,collect(reverse(eachindex(d))))
    o=maximum(o1)<=maximum(o2) ? o1 : o2
    @assert checkpaths(d,a,o)[1]==maximum(o)
    D,E=relabel(d,a,o)
    Chart(g.c,g.xx,g.yy,[0;o][g.address.+1],D,E)
end
function unionlevel(B,L,ids)
    blocks=Chart[];extra=0
    need=Set{Int}()
    for c in ids
        if haskey(L,c)
            push!(blocks,L[c])
        elseif length(B.member[c])==1
            push!(need,B.A.d[only(B.member[c])])
        else
            extra+=length(B.member[c])
        end
    end
    sort!(blocks;by=g->(-length(g.d),g.c))
    d,a=combine(blocks)
    append!(d,sort!(collect(setdiff(need,d))))
    d,a,extra
end
function glverify(d,A,o,P,Q)
    for (r,p,q) in zip(d,P,Q)
        @assert length(p)==length(q)==r
        @assert JW.compose(p,q)==JW.compose(q,p)==JW.id(r)
    end
    F=JW.Arcs()
    for ((i,j),x) in A;F[i,j]=JW.compose(P[j],JW.compose(x,Q[i]));end
    @assert checkpaths(d,F,o)[1]==maximum(o)
    JW.verify(d,F,o)
end
function independentlevels(B,h)
    # Sweep the actual hull corners. Opposite tie orders rule out
    # comparisons between different components of the same height.
    ev=NTuple{4,Int}[]
    for (l,r,b,t,c) in B.hull
        push!(ev,(l,0,b,c),(r,1,t,c))
    end
    sort!(ev)
    for s in (1,-1)
        t=fill((0,0),B.A.Y)
        for (x,k,y,c) in ev
            v=(h[c],s*c)
            if k==0
                while y<=length(t);t[y]=max(t[y],v);y+=y&-y;end
            else
                while y>0;@assert t[y]<=v;y-=y&-y;end
            end
        end
    end
    @assert sort(unique(h))==collect(1:maximum(h))
end
# Upper limit on the size of a pairwise obstruction, not an upper
# bound on the number of labels needed for a simultaneous realization.

function levels(p,h0,v,f,r,glrows)
    swap=p.nx+1+span(runs(v))>p.ny+1+span(runs(h0))
    A=swap ? template(p.ny+1,p.nx+1,v,h0) : template(p.nx+1,p.ny+1,h0,v)
    id,dep,_=components(A,0)
    @assert all(>(0),dep)
    m=length(dep)
    hull=hulls(A,id,m)
    member=sides(A,0,id,dep,hull)
    B=(;A,k=0,id,m,dep,hull,member)
    @assert Int(swap)==parse(Int,r[2]) && r[1]==f
    h=parse.(Int,split(r[6],'|'))
    @assert length(h)==B.m
    independentlevels(B,h)
    # Rebuild every local diagram and the two candidate internal assignments.
    s=slots(B,p,swap);L=Dict{Int,Chart}()
    for c in eachindex(B.member)
        length(B.member[c])>1 || continue
        g=localchart(B,p,swap,s,c;maxg=60,maxr=140,cap=480)
        isnothing(g) || (L[c]=collapse(g))
    end
    groups=[Int[] for _ in 1:maximum(h)]
    for (c,v) in enumerate(h);push!(groups[v],c);end
    rows=split(r[7],'/';keepempty=true)
    @assert length(rows)==length(groups)
    n=1+length(groups);pr=0;reach=0;gain=0
    parts=haskey(glrows,f) ? split(glrows[f][3],'/';keepempty=true) : fill("",length(groups))
    @assert length(parts)==length(rows)
    for (ids,b,change) in zip(groups,rows,parts)
        d,A,extra=unionlevel(B,L,ids)
        o=isempty(b) ? Int[] : parse.(Int,split(b,'|'))
        @assert length(d)==length(o)
        if !isempty(change)
            u,p0,q0=split(change,';')
            new=parse.(Int,split(u,'|'))
            @assert length(new)==length(o)
            P=[parse.(UInt64,split(x,'.';keepempty=false)) for x in split(p0,'|';keepempty=true)]
            Q=[parse.(UInt64,split(x,'.';keepempty=false)) for x in split(q0,'|';keepempty=true)]
            @assert length(P)==length(Q)==length(d)
            glverify(d,A,new,P,Q)
            gain+=maximum(o)-maximum(new)
        end
        pr+=extra;n+=extra
        if !isempty(o)
            k,paths=checkpaths(d,A,o)
            D,Q=relabel(d,A,o)
            @assert length(D)==k && sum(count,JW.closegraph(D,Q).up)==paths
            n+=k;reach+=paths
        end
    end
    @assert pr==parse(Int,r[5]) && n==parse(Int,r[4])
    haskey(glrows,f) && (@assert n-gain==parse(Int,glrows[f][2]))
    n-gain
end

function check(p,h,v,dir,f)
    path=joinpath(dir,"assignment.csv")
    if isfile(path)
        r=split(only(readlines(path)[2:end]),',')
        @assert r[1]==f
        return positive(p,h,v,r)
    end
    path=joinpath(dir,"bases.csv")
    glrows=Dict(f=>split(only(readlines(path)),',') for _ in 1:Int(isfile(path)))
    haskey(glrows,f) && (@assert glrows[f][1]==f)
    levels(p,h,v,f,split(only(readlines(joinpath(dir,"levels.csv"))),','),glrows)
end
end
