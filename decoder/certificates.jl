module Certificates
import ..Direct.Marks as EdgeScan
# Unit edges in direction x live on vertical cuts at x.
# A piece (x,b,h) is assigned a single witness from b through h, inclusive.
module Barriers
# Compute (Z,a,d,m) from the two lists of signed intervals over F2.
# A piece is (cut, first coordinate, last coordinate), both ends inclusive.
# The signed input uses an exclusive upper endpoint.
module MatchingEngine
const Piece=NTuple{3,Int32}
function assigned!(raw::Vector{Piece},ncuts::Int,width::Int)
    for i in eachindex(raw)
        c,l,u=raw[i]
        @assert 1<=abs(c)<=ncuts && 1<=l<u<=width+1
        raw[i]=(abs(c),l,u-1)
    end
    sort!(raw)
    s=Piece[(0,0,width)]
    sizehint!(s,length(raw)+1)
    i=1; a=0; terminal=0
    while i<=length(raw)
        cut,l,r=raw[i]
        i+=1
        pc,_,pr=last(s)
        if pc==cut
            r<=pr && continue
            l=max(l,pr+1)
        end
        # At the first position still uncovered, assign through the
        # farthest end of any witness containing this position.
        while i<=length(raw) && raw[i][1]==cut && raw[i][2]<=l
            r=max(r,raw[i][3])
            i+=1
        end
        a+=(cut!=pc || l>pr+1)
        terminal+=(r==width)
        push!(s,(cut,l,r))
    end
    (s,a,a-terminal)
end

# All trees are indexed by coordinate plus one, including the frame at zero.
@inline function add!(t,i,d)
    @inbounds while i<=length(t)
        t[i]+=d
        i+=i&(-i)
    end
end
@inline function prefix(t,i)
    v=0
    @inbounds while i>0
        v+=t[i]
        i-=i&(-i)
    end
    v
end
# Return the index of the kth unit in the tree (1 <= k <= total).
@inline function selectunit(t,k::Int,step::Int)
    i=0
    @inbounds while step>0
        j=i+step
        if j<=length(t) && t[j]<k
            k-=t[j]
            i=j
        end
        step>>=1
    end
    i+1
end

# Sweep by fixed coordinate of the queries. An active perpendicular
# interval at coordinate x is represented by one unit in slot x+1.
function counts(queries,crossings,width,height)
    ev=NTuple{2,Int32}[]
    sizehint!(ev,2*length(crossings))
    for (x,l,r) in crossings
        push!(ev,(l,x+1))
        r<height && push!(ev,(r+1,-(x+1)))
    end
    sort!(ev)
    q=zeros(Int,length(queries)); tree=zeros(Int,width+1)
    i=1
    for (j,(y,l,r)) in pairs(queries)
        while i<=length(ev) && ev[i][1]<=y
            b=Int(ev[i][2])
            add!(tree,abs(b),sign(b))
            i+=1
        end
        q[j]=prefix(tree,Int(r)+1)-prefix(tree,Int(l))
        @assert 0<=q[j]<=r-l+1
    end
    q
end

end
const M=MatchingEngine
const Piece=M.Piece

# Point updates keyed by height. Store the minimum active left endpoint.
# For the vertical witnesses reaching the top use a prefix maximum instead.
@inline function setleft!(tree,N,y,a)
    k=N+y-1
    @inbounds tree[k]=a
    while k>1
        k>>=1
        @inbounds m=min(tree[2k],tree[2k+1])
        @inbounds tree[k]==m && break
        @inbounds tree[k]=m
    end
end
@inline function lastbridge(tree,N,j,i)
    k=N+j-1
    @inbounds while tree[k]>i
        while iseven(k)
            k>>=1
        end
        k==1 && return 0
        k-=1
    end
    @inbounds while k<N
        k=2k+(tree[2k+1]<=i)
    end
    k-N+1
end
@inline function update!(tree,b,x)
    @inbounds while b<=length(tree)
        tree[b]=x  # insert in increasing x
        b+=b&(-b)
    end
end
@inline function boundary(tree,b)
    i=0
    @inbounds while b>0
        i=max(i,tree[b])
        b-=b&(-b)
    end
    i
end
function sweep(X,Y,H,V;trace=false,emit=nothing)
    emit===nothing || emit(0,0)
    # H = horizontal witnesses at heights j. V = vertical witnesses at x.
    @assert first(H)==(0,0,X) && first(V)==(0,0,Y)
    events=NTuple{2,Int32}[]
    sizehint!(events,2length(H))
    for (j,a,c) in H
        j==0 && continue
        push!(events,(a,j))
        c<X && push!(events,(c+1,-j))
    end
    sort!(events)
    N=nextpow(2,max(Y,1))
    left=fill(typemax(Int32),2N)
    active=zeros(Int,Y)
    wall=zeros(Int32,Y)
    i=1; prevx=0; prev=-1; singleprev=-1
    capacities=zeros(Int32,length(V))
    strong=Piece[(0,0,Y)]
    cuts=trace ? zeros(Int,length(V)) : Int[]
    marks=1; fixed=1; runs=1; single=1
    for k in 2:length(V)
        x,b,h=Int.(V[k])
        @assert 1<=b<=h<=Y && x>0
        if x!=prevx
            prevx=x
            prev=-1
            singleprev=-1
        end
        while i<=length(events) && events[i][1]<=x
            a,j=events[i]
            M.add!(active,abs(Int(j)),Int(sign(j)))
            setleft!(left,N,abs(Int(j)),j>0 ? a : typemax(Int32))
            i+=1
        end
        if h==Y
            update!(wall,b,Int32(x))
        end
        d=0
        if x==1 || h==Y
            r=h
        else
            d=boundary(wall,b)
            r=max(b-1,lastbridge(left,N,h+1,max(1,d))-1)
        end
        @assert b-1<=r<=h
        trace && (cuts[k]=r)
        below=M.prefix(active,b-1)
        endrun=M.prefix(active,h)
        marks+=endrun-below
        if r<b
            capacities[k]=endrun-below
            continue
        end
        (h==Y || d>=1) && push!(strong,(x,b,r))
        lastrun=r==h ? endrun : M.prefix(active,r)
        firstrun=below+Int(activecut(left,N,b))
        fixed+=lastrun-below
        # Use the first eligible height in each newly counted run.
        if emit!==nothing
            for j=max(firstrun-1,prev)+1:lastrun
                y=j==firstrun ? b : M.selectunit(active,j,prevpow(2,Y))
                @assert b<=y<=r
                emit(x,y)
            end
        end
        runs+=lastrun-max(firstrun-1,prev)
        prev=lastrun
        if h==Y
            single+=lastrun-max(firstrun-1,singleprev)
            singleprev=lastrun
        end
        capacities[k]=endrun-lastrun
    end
    @assert marks==fixed+sum(capacities) && runs>=fixed && runs>=single
    (;marks,fixed,runs,single,capacities,cuts,strong)
end
@inline activecut(left,N,b)=left[N+b-1]!=typemax(Int32)
end
module Coverage
# A horizontal edge at x with evidence throughout [b,c) separates any
# point left of x below c from any point at or right of x at height >= b.
# A negative sign denotes a kernel witness. Keep individual intervals intact.
const Edge=NTuple{3,Int}
const Rect=NTuple{4,Int}
function positive(h)
    Edge[(abs(Int(x)),Int(b),Int(c)) for (x,b,c) in h]
end
# The current leaves partition the first axis. Find the leaf containing a
# proposed cut by looking up its left boundary in a predecessor tree.
function slices(X,Y,edges)
    n=nextpow(2,X+1)
    w=fill(-1,2n)
    low=zeros(Int,X+1); high=fill(Y,X+1); lastx=fill(X,X+1)
    function insert(x)
        k=n+x; w[k]=x
        while k>1
            k>>=1; w[k]=max(w[2k],w[2k+1])
        end
    end
    function preceding(x)
        k=x+n
        while k>1
            isodd(k) && w[k-1]>=0 && return w[k-1]
            k>>=1
        end
        error("Missing initial boundary")
    end
    insert(0)
    for (a,b,c) in sort(edges;by=z->z[2]-z[3],alg=Base.Sort.MergeSort)
        w[a+n]>=0 && continue
        j=preceding(a)+1
        l=low[j]; u=high[j]
        (l>=c || u<b) && continue
        high[j]=min(u,c-1)
        low[a+1]=max(l,b); high[a+1]=u
        lastx[a+1]=lastx[j]; lastx[j]=a-1
        insert(a)
    end
    Rect[(x,lastx[x+1],low[x+1],high[x+1]) for x in 0:X if w[x+n]>=0]
end

# Count strict edges on each candidate chain using their union. The two
# endpoints here are edge indices. Only l < y <= u contributes.
function events(v)
    bad=sort(v)
    ev=Edge[];sizehint!(ev,2length(v))
    i=1
    while i<=length(bad)
        y,b,c=bad[i]; i+=1
        while i<=length(bad) && bad[i][1]==y && bad[i][2]<=c
            c=max(c,bad[i][3]); i+=1
        end
        push!(ev,(b,y,1),(c,y,-1))
    end
    sort!(ev)
end
@inline function prefix(tree,x)
    s=0
    while x>0
        s+=tree[x];x-=x&(-x)
    end
    s
end
function chaincount(X,Y,h,v;emit=nothing)
    leaves=slices(X,Y,h)
    ev=events(v)
    tree=zeros(Int,Y)
    j=1;total=0
    for (a,b,l,r) in leaves
        best=0; chosen=a
        for x in a:b
            while j<=length(ev) && ev[j][1]<=x
                _,k,d=ev[j]; j+=1
                while k<=Y
                    tree[k]+=d; k+=k&(-k)
                end
            end
            value=1+prefix(tree,r)-prefix(tree,l)
            if value>best; best=value;chosen=x;end
        end
        if emit!==nothing
            emit(chosen,l)
            marks=sort!(unique!([y for (y,b,c) in v if b<=chosen<c && l<y<=r]))
            @assert length(marks)+1==best
            for y in marks;emit(chosen,y);end
        end
        total+=best
    end
    total
end

# At most one long interval near each equally spaced division point.
function coarse(X,Y,edges,N)
    N<=1 && return Rect[(0,X,0,Y)]
    best=zeros(Int,N);cuts=fill((0,0,0),N)
    for e in edges
        a,b,c=e
        j=cld(2a*N-X,2X)
        if 1<=j<N && c-b>best[j]
            best[j]=c-b; cuts[j]=e
        end
    end
    slices(X,Y,filter!(z->z[1]>0,cuts))
end
function clip(h,x,r,l,t)
    out=Edge[]
    for (a,b,c) in h
        if x<a<=r && b<=t && c>l
            push!(out,(a-x,max(b,l)-l,min(c,t+1)-l))
        end
    end
    out
end
function score(X,Y,h,v,N,M)
    N==M==1 && return chaincount(X,Y,h,v)
    total=0
    for (x,r,l,t) in coarse(X,Y,h,N)
        h0=clip(h,x,r,l,t);v0=clip(v,l,t,x,r)
        for (f,g,m,n) in coarse(t-l,r-x,v0,M)
            total+=chaincount(n-m,g-f,clip(h0,m,n,f,g),clip(v0,f,g,m,n))
        end
    end
    total
end
end

# Pack grades using two families of verified rectangle separations.
# Each run retains its original endpoints, even when another run overlaps it.
module Stair
function runs(X,H)
  A=[Tuple{Int,Int}[] for _=1:X]
  for (a,b,c) in H;push!(A[abs(a)],(b,c));end
  for h in A
    sort!(h;by=p->(p[1],-p[2]))
    r=0;c=0
    for (a,b) in h
      b<=c && continue
      r+=1;h[r]=(a,b);c=b
    end
    resize!(h,r)
  end
  A
end

const Pt=Tuple{Int,Int}
struct Grid
    A::Vector{Vector{Pt}}
    active::Vector{Int}
    reach::Vector{Int}
    top::Vector{Int}
    N::Int
    M::Int
    X::Int
    Y::Int
end
function mergecuts(U,V)
   isempty(U) && return V
   isempty(V) && return U
   B=Pt[];p=q=1;last=-1
   while p<=length(U) || q<=length(V)
     if q>length(V) || (p<=length(U) && U[p][1]<V[q][1])
        l,r=U[p];p+=1
     else
        l,r=V[q];q+=1
     end
     if r>last
        if !isempty(B) && B[end][1]==l;B[end]=(l,r)
        else;push!(B,(l,r));end
        last=r
     end
   end
   B
end
function build(X,Y,H,V)
    N=nextpow(2,X+1);M=nextpow(2,Y+1)
    A=[Pt[] for _=1:2N]
    a=runs(X,H)
    for i=1:X;A[N+i]=a[i];end
    for k=N-1:-1:1;A[k]=mergecuts(A[2k],A[2k+1]);end
    G=Grid(A,zeros(Int,2M),fill(X+1,2M),zeros(Int,X+1),N,M,X,Y)
    b=runs(Y,V)
    Q=NTuple{3,Int}[]
    for j=1:Y
       c=0
       for (l,r) in b[j]
           push!(Q,(max(l,c),j,l));c=r
           push!(Q,(c,j,X+1))
       end
    end
    sort!(Q;by=first,alg=Base.Sort.MergeSort)
    G,Q
end
function update(G,y,l)
   k=G.M+y;g=G.active;t=G.reach
   g[k]=l<=G.X;t[k]=l
   while k>1
      k>>=1;g[k]=g[2k]+g[2k+1];t[k]=min(t[2k],t[2k+1])
   end
end
@inline function query(T,l,r,N,z,op)
   l+=N;r+=N
   while l<=r
      if isodd(l);z=op(z,@inbounds T[l]);l+=1;end
      if iseven(r);z=op(z,@inbounds T[r]);r-=1;end
      l>>=1;r>>=1
   end
   z
end
@inline function reach(B,y)
    i=0;j=length(B)+1
    @inbounds while i+1<j
      t=(i+j)>>>1
      if B[t][1]<=y;i=t;else;j=t;end
    end
    i==0 ? 0 : @inbounds B[i][2]
end
function span(G,l,r,y,z)
   l+=G.N;r+=G.N
   while l<=r
      if isodd(l);z=max(z,reach(G.A[l],y));l+=1;end
      if iseven(r);z=max(z,reach(G.A[r],y));r-=1;end
      l>>=1;r>>=1
   end
   z
end
# Before a round, any earlier candidate has column < last and height >= z.
# The first round also considers the entering horizontal cut at x.
function clear(G,x,lo,hi,z,steps)
    last=x+1
    for _ in 1:steps
       u=min(x,query(G.reach,hi+1,min(z,G.Y),G.M,G.X+1,min))
       u<=1 && return true
       z>G.top[u] && return true
       u>=last && return false
       w=span(G,u,last-1,lo,z);last=u
       w<=z && return false
       z=w
    end
    false
end
function score(G,x,l,r,z,steps,depth,points)::Int
   l>r && return 0
   n=query(G.active,l,r,G.M,0,+)
   n==0 && return 0
   if z>G.top[x] || clear(G,x,l,r,z,steps)
      if points!==nothing
          for y=l:r;G.active[G.M+y]!=0 && push!(points,(x,y));end
      end
      return n
   end
   # Failure of the optimistic query can only discard a block.
   if l==r || depth==0 || !clear(G,x,r,l,z,steps);return 0;end
   m=(l+r)>>>1
   score(G,x,l,m,z,steps,depth-1,points)+score(G,x,m+1,r,z,steps,depth-1,points)
end
function solve(X,Y,H,V;steps=24,depth=16,points=nothing)
   G,Q=build(X,Y,H,V);q=1;n=1
   points!==nothing && push!(points,(0,0))
   for x=1:X
       while q<=length(Q) && Q[q][1]<=x
          _,y,l=Q[q];update(G,y,l);q+=1
       end
       last=0;top=G.top[x];tail=-1
       for (a,b) in G.A[x+G.N]
          l=max(a,last);r=b-1;last=b
          # Also take the first vertical run met, if a vertical witness
          # separates it from every earlier selection in this column.
          extra=0
          if G.active[G.M+l]==0 && (tail<0 || query(G.active,tail+1,l,G.M,0,+)>0)
             if b>G.top[x] || clear(G,x,l,l,b,steps)
                extra=1
                points!==nothing && push!(points,(x,l))
             end
          end
          s=extra+score(G,x,l,r,b,steps,depth,points)
          n+=s
          if s>0;top=max(top,r);tail=r;end
       end
       G.top[x+1]=top
   end
   n
end
end

# Weighted pivot histories and a dynamic index of rectangle exclusions.
module Sweep
import ..EdgeScan as E
const Cut=NTuple{4,Int}
const Entry=Tuple{Int,Int,Vector{E.Item}}
function history(P,flip)
    X,Y=flip ? (P.ny,P.nx) : (P.nx,P.ny)
    G=flip ? reverse.(P.generators) : P.generators
    R=flip ? reverse.(P.relations) : P.relations
    gi=sortperm(G);ix=invperm(gi);ri=sortperm(reverse.(R))
    born=G[gi];w=E.Work(length(G))
    stack=[Entry[] for _ in G];tmp=E.Item[]
    for k in ri
        t,y=R[k]
        for i in P.columns[k]
            z=ix[i];E.change!(w,E.bucket(z),E.mask(z))
        end
        while true
            z=E.pivot(w);z==0 && break
            s=stack[z]
            d=isempty(s) ? X+1 : s[end][2]
            if t<d
                @assert born[z][1]<=t && born[z][2]<=y
                push!(s,(y,t,E.take!(w,E.Item[])))
                d>X && break
                for (j,u) in s[end-1][3];E.change!(w,j,u);end
                t=d
            end
            for (j,u) in s[end][3];E.change!(w,j,u);end
        end
    end
    born,stack,w,X,Y
end
@inline function lastle(S,y)
    l=0;r=length(S)+1
    @inbounds while l+1<r
        m=(l+r)>>>1
        if S[m][1]<=y;l=m;else;r=m;end
    end
    l
end
function cuts(P,flip;budget=120)
    born,stack,w,X,Y=history(P,flip)
    im=Cut[];ker=Cut[];buf=E.Item[]
    for (i,(x0,b0)) in pairs(born)
        S=stack[i];isempty(S) && continue
        for (k,(b,a,col)) in pairs(S)
            a<=x0 && break
            k==length(S) && continue
            y=S[k+1][1]
            c=a;base=y
            for jmp in 1:budget+4
                if jmp>budget
                    y=max(y,base+cld((Y-base)*(jmp-budget),4))
                end
                if y>Y;break;end
                t=0;znext=Y+1
                for (j,u) in col;E.change!(w,j,u);end
                while true
                    z=E.pivot(w);z==0 && break
                    T=stack[z];m=lastle(T,y);@assert m>0
                    if m<length(T);znext=min(znext,T[m+1][1]);end
                    t=max(t,T[m][2])
                    for (j,u) in T[m][3];E.change!(w,j,u);end
                end
                @assert t<=c
                t<=x0 && break
                if t<a && b<znext
                    if c==t && !isempty(ker) && ker[end][1:3]==(a,b,t)
                        ker[end]=(a,b,t,znext)
                    else
                        push!(ker,(a,b,t,znext))
                    end
                end
                c=t;y=znext
                if jmp==budget;base=y;end
            end
        end
        S[end][2]>x0 && continue
        y=S[end][1];c=x0
        E.change!(w,E.bucket(i),E.mask(i))
        for _ in 1:512
            z=E.pivot(w);z==0 && break
            T=stack[z];m=lastle(T,y)
            if m==0 || T[m][2]>x0
                t=born[z][1]
                znext=(isempty(T) || T[end][2]>x0) ? Y+1 : T[end][1]
                if !isempty(T) && T[end][2]<x0
                    s=findfirst(v->v[2]<=x0,T)
                    znext=T[s][1]
                end
                if t<x0
                    @assert znext>y
                    if c==t && !isempty(im) && im[end][1:3]==(x0,b0,t)
                        im[end]=(x0,b0,t,znext)
                    else
                        push!(im,(x0,b0,t,znext))
                    end
                end
                c=t
                if znext>Y;break;end
                y=znext
            else
                for (j,u) in T[m][3];E.change!(w,j,u);end
            end
        end
        buf=E.take!(w,buf)
    end
    ker,im
end
# Points (p,q,v) with p<=limit and q>=floor. Maintain the maximum v.
const Node=NTuple{5,Int}
const off=(typemax(Int),0,0,0,typemin(Int))
function merge(A,B)
    A[5]<B[5] && return (min(A[1],B[1]),max(A[2],B[2]),B[3],B[4],B[5])
    (min(A[1],B[1]),max(A[2],B[2]),A[3],A[4],A[5])
end
mutable struct Index
    T::Vector{Node}
    E::Vector{NTuple{5,Int}}
    k::Int
end
function tree(C,flip=false)
    n=nextpow(2,max(1,length(C)))
    T=fill(off,2n);E=Node[]
    function divide(l,r,key)
        l>=r && return
        sort!(view(C,l:r);by=t->t[key])
        r-l<=31 && return
        m=l+prevpow(2,r-l)-1
        newkey=key==3 ? (flip ? 1 : 2) : 3
        divide(l,m,newkey);divide(m+1,r,newkey)
    end
    divide(1,length(C),3)
    for (j,(a,b,s,c)) in pairs(C)
        k=n+j-1
        if flip
            T[k]=(a,s,a,s,-b)
            push!(E,(c,k,0,0,0))
        else
            push!(E,(a,k,b,s,c))
        end
    end
    for k=n-1:-1:1;T[k]=merge(T[2k],T[2k+1]);end
    sort!(E;by=first)
    Index(T,E,1)
end
function update(I,x)
    T=I.T
    while I.k<=length(I.E) && I.E[I.k][1]<=x
        _,k,p,q,v=I.E[I.k];I.k+=1
        T[k]=q==0 ? off : (p,q,p,q,v)
        while k>1
            k>>=1
            z=merge(T[2k],T[2k+1])
            z==T[k] && break
            T[k]=z
        end
    end
end
function best(T,p,q,v,k=1)::Int
    a,b,c,d,w=T[k]
    (a>p || b<q || w<=v) && return v
    c<=p && d>=q && return w
    l=2k;r=l+1
    if T[l][5]<T[r][5];l,r=r,l;end
    v=best(T,p,q,v,l)
    best(T,p,q,v,r)
end
hor(I,x,y,u,z)=best(I.T,y,u,z)
vert(I,x,y,u,z)=-best(I.T,z,y+1,-u)
end
# Pack grades using two families of verified rectangle separations.
# Each run retains its original endpoints, even when another run overlaps it.
module Fast
import ..Sweep
function runs(X,H)
  A=[Tuple{Int,Int}[] for _=1:X]
  for (a,b,c) in H;push!(A[abs(a)],(b,c));end
  for h in A
    sort!(h;by=p->(p[1],-p[2]))
    r=0;c=0
    for (a,b) in h
      b<=c && continue
      r+=1;h[r]=(a,b);c=b
    end
    resize!(h,r)
  end
  A
end

const Pt=Tuple{Int,Int}
struct Grid
    A::Vector{Vector{Pt}}
    active::Vector{Int}
    reach::Vector{Int}
    top::Vector{Int}
    N::Int
    M::Int
    X::Int
    Y::Int
    HH::Sweep.Index
    VV::Sweep.Index
end
function mergecuts(U,V)
   isempty(U) && return V
   isempty(V) && return U
   B=Pt[];p=q=1;last=-1
   while p<=length(U) || q<=length(V)
     if q>length(V) || (p<=length(U) && U[p][1]<V[q][1])
        l,r=U[p];p+=1
     else
        l,r=V[q];q+=1
     end
     if r>last
        if !isempty(B) && B[end][1]==l;B[end]=(l,r)
        else;push!(B,(l,r));end
        last=r
     end
   end
   B
end
function build(X,Y,H,V,HH,VV)
    N=nextpow(2,X+1);M=nextpow(2,Y+1)
    A=[Pt[] for _=1:2N]
    a=runs(X,H)
    for i=1:X;A[N+i]=a[i];end
    for k=N-1:-1:1;A[k]=mergecuts(A[2k],A[2k+1]);end
    G=Grid(A,zeros(Int,2M),fill(X+1,2M),zeros(Int,X+1),N,M,X,Y,HH,VV)
    b=runs(Y,V)
    Q=NTuple{3,Int}[]
    for j=1:Y
       c=0
       for (l,r) in b[j]
           push!(Q,(max(l,c),j,l));c=r
           push!(Q,(c,j,X+1))
       end
    end
    sort!(Q;by=first,alg=Base.Sort.MergeSort)
    G,Q
end
function update(G,y,l)
   k=G.M+y;g=G.active;t=G.reach
   g[k]=l<=G.X;t[k]=l
   while k>1
      k>>=1;g[k]=g[2k]+g[2k+1];t[k]=min(t[2k],t[2k+1])
   end
end
@inline function query(T,l,r,N,z,op)
   l+=N;r+=N
   while l<=r
      if isodd(l);z=op(z,@inbounds T[l]);l+=1;end
      if iseven(r);z=op(z,@inbounds T[r]);r-=1;end
      l>>=1;r>>=1
   end
   z
end
@inline function reach(B,y)
    i=0;j=length(B)+1
    @inbounds while i+1<j
      t=(i+j)>>>1
      if B[t][1]<=y;i=t;else;j=t;end
    end
    i==0 ? 0 : @inbounds B[i][2]
end
function span(G,l,r,y,z)
   l+=G.N;r+=G.N
   while l<=r
      if isodd(l);z=max(z,reach(G.A[l],y));l+=1;end
      if iseven(r);z=max(z,reach(G.A[r],y));r-=1;end
      l>>=1;r>>=1
   end
   z
end
# Before a round, any earlier candidate has column < last and height >= z.
# The first round also considers the entering horizontal cut at x.
function clear(G,x,lo,hi,z,steps)
    basic(G,x,lo,hi,z,steps,false) || basic(G,x,lo,hi,z,steps,true)
end
function basic(G,x,lo,hi,z,steps,use)
    last=x+1
    for _ in 1:steps
       u=min(x,query(G.reach,hi+1,min(z,G.Y),G.M,G.X+1,min))
       use && (u=Sweep.vert(G.VV,x,hi,u,z))
       u<=1 && return true
       z>G.top[u] && return true
       u>=last && return false
       w=span(G,u,last-1,lo,z);last=u
       use && (w=Sweep.hor(G.HH,x,lo,u,w))
       w<=z && return false
       z=w
    end
    false
end
function score(G,x,l,r,z,steps,depth,points)::Int
   l>r && return 0
   n=query(G.active,l,r,G.M,0,+)
   n==0 && return 0
   if z>G.top[x] || clear(G,x,l,r,z,steps)
      if points!==nothing
          for y=l:r;G.active[G.M+y]!=0 && push!(points,(x,y));end
      end
      return n
   end
   # Failure of the optimistic query can only discard a block.
   if l==r || depth==0 || !clear(G,x,r,l,z,steps);return 0;end
   m=(l+r)>>>1
   score(G,x,l,m,z,steps,depth-1,points)+score(G,x,m+1,r,z,steps,depth-1,points)
end
function solve(X,Y,H,V,HH,VV;steps=24,depth=16,points=nothing)
   G,Q=build(X,Y,H,V,HH,VV);q=1;n=1
   points!==nothing && push!(points,(0,0))
   for x=1:X
       Sweep.update(HH,x);Sweep.update(VV,x)
       while q<=length(Q) && Q[q][1]<=x
          _,y,l=Q[q];update(G,y,l);q+=1
       end
       last=0;top=G.top[x];tail=-1
       for (a,b) in G.A[x+G.N]
          l=max(a,last);r=b-1;last=b
          # Also take the first vertical run met, if a vertical witness
          # separates it from every earlier selection in this column.
          extra=0
          if G.active[G.M+l]==0 && (tail<0 || query(G.active,tail+1,l,G.M,0,+)>0)
             if b>G.top[x] || clear(G,x,l,l,b,steps)
                extra=1
                points!==nothing && push!(points,(x,l))
             end
          end
          s=extra+score(G,x,l,r,b,steps,depth,points)
          n+=s
          if s>0;top=max(top,r);tail=r;end
       end
       G.top[x+1]=top
   end
   n
end
end

# Compute an independent set using only the region where a previous label
# can still occur. A search that exhausts either allowance omits its grade.
module Separate
import ..Fast, ..Sweep
struct Box
    a::Int32
    b::Int32
    l::Int32
    r::Int32
end
struct Tree
    data::Vector{Box}
    p::Vector{Tuple{Int32,Int32}}
end
function build(A)
    n=length(A)
    B=Vector{Box}(undef,2nextpow(2,cld(n,11)))
    function divide(i,l,r)
        if l==r
            x,y=A[l];B[i]=Box(x,x,y,y);return
        end
        ax,mx,ay,my=typemax(Int32),0,typemax(Int32),0
        for k=l:r
            x,y=A[k];ax=min(ax,x);mx=max(mx,x);ay=min(ay,y);my=max(my,y)
        end
        B[i]=Box(ax,mx,ay,my)
        r-l<=10 && return
        m=(l+r)>>>1
        partialsort!(view(A,l:r),m+1-l;by=mx-ax>my-ay ? first : last)
        divide(2i,l,m);divide(2i+1,m+1,r)
    end
    divide(1,1,n)
    Tree(B,A)
end
# For each grade, retain the strongest restrictions from the older columns
# in two monotone lists. Endpoints are kept from individual witnesses.
function hin!(F,G,r,y,z,k,l,b)
    (l>r || length(F)>=96) && return z
    if b<=r
        a=Fast.reach(G.A[k],y)
        a<=z && return z
        if l==b
            push!(F,(-l,a));return a
        end
    end
    m=(l+b)>>>1
    z=hin!(F,G,r,y,z,2k+1,m+1,b)
    hin!(F,G,r,y,z,2k,l,m)
end
function vin!(F,G,y,u,k,l,b)
    (b<=y || G.reach[k]>=u || length(F)>=96) && return u
    if b==l
        u=G.reach[k];push!(F,(l,u));return u
    end
    m=(l+b)>>>1
    u=vin!(F,G,y,u,2k,l,m)
    vin!(F,G,y,u,2k+1,m+1,b)
end
@inline function floorval(L,r,base)
    k=0;j=length(L)+1
    @inbounds while k+1<j
        m=(k+j)>>>1
        if L[m][1]<=r;k=m;else;j=m;end
    end
    k==0 ? base : @inbounds L[k][2]
end
function contains(G,x,y,u,z,T,k,i,j,count,limit,vals,cap,HH,VV)::Bool
    count[]+=1;count[]>limit && return true
    a=T.data[k]
    (a.a>=u || a.r<z) && return false
    u=min(u,Int(a.b)+1);z=max(z,Int(a.l))
    u=min(u,floorval(VV,z,u))
    u<=a.a && return false
    z=max(z,floorval(HH,-u,z))
    z>a.r && return false
    if i+10>=j
        for l=i:j
            w,h=T.p[l]
            (w>=u || h<z) && continue
            if w<floorval(VV,h,u) && h>=floorval(HH,-Int(w)-1,z) && w<Sweep.vert(G.VV,x,y,u,h) && h>=Sweep.hor(G.HH,x,y,Int(w)+1,0)
                push!(vals,(w,h));length(vals)>cap && return true
            end
        end
        return false
    end
    m=(i+j)>>>1
    contains(G,x,y,u,z,T,2k+1,m+1,j,count,limit,vals,cap,HH,VV) || contains(G,x,y,u,z,T,2k,i,m,count,limit,vals,cap,HH,VV)
end
const Pt=Tuple{Int32,Int32}
function choose(edges,banned;maxtries=2)
    ids=Dict{Pt,Int}()
    adj=Vector{Int}[]
    function idx(p)
        get!(ids,p) do
            push!(adj,Int[])
            length(adj)
        end
    end
    for (a,b) in edges
        (a in banned || b in banned) && continue
        i=idx(a);j=idx(b)
        push!(adj[i],j);push!(adj[j],i)
    end
    n=length(adj)
    n==0 && return 0,Pt[]
    function trial(t)
        degree=length.(adj);M=maximum(degree)
        bins=[Int[] for _=0:M]
        for i in (t==1 ? (1:n) : (n:-1:1))
            push!(bins[degree[i]+1],i)
        end
        state=zeros(Int8,n);k=1
        while k<=length(bins)
           if isempty(bins[k]);k+=1;continue;end
           i=pop!(bins[k]);state[i]==0 || continue
           @assert degree[i]==k-1
           state[i]=1
           for j in adj[i]
               state[j]==0 || continue
               state[j]=-1
               for l in adj[j]
                   state[l]==0 || continue
                   degree[l]-=1
                   push!(bins[degree[l]+1],l);k=min(k,degree[l]+1)
               end
           end
        end
        @assert all(!=(0),state)
        state
    end
    best=trial(1)
    if maxtries>1
        t=trial(2);if count(>(0),t)>count(>(0),best);best=t;end
    end
    @assert all(i->best[i]<0 || all(j->best[j]<0,adj[i]),eachindex(adj))
    n,Pt[p for (p,i) in ids if best[i]<0]
end

function forced(G,x,y,z,loops)
    @assert loops>=1
    last=x+1
    for _ in 1:loops
        u=min(x,Fast.query(G.reach,y+1,min(z,G.Y),G.M,G.X+1,min))
        (u<=1 || z>G.top[u]) && return 0,0
        u=Sweep.vert(G.VV,x,y,u,z)
        (u<=1 || z>G.top[u]) && return 0,0
        u>=last && return last,z
        w=Fast.span(G,u,last-1,y,z)
        w=Sweep.hor(G.HH,x,y,u,w)
        w<=z && return u,z
        z=w;last=u
    end
    last,z
end
function one(X,Y,H,V,h,v;loops=72,cap=100,budget=3500,record=nothing)
    G,Q=Fast.build(X,Y,H,V,Sweep.tree(h),Sweep.tree(v,true));q=1
    D=zeros(Int,Y+1)
    data=sort!(collect(H);by=a->abs(a[1]));i=1
    neg=[NTuple{4,Int}[] for _=1:X]
    S=Vector{Pt}[];n=1
    for x=1:X
        Sweep.update(G.HH,x);Sweep.update(G.VV,x)
        while q<=length(Q) && Q[q][1]<=x
            _,y,l=Q[q];Fast.update(G,y,l);q+=1
        end
        begin
            while i<=length(data) && abs(data[i][1])==x
                a,b,c=data[i];i+=1
                @inbounds for j=b+1:c;D[j]+=sign(a);end
            end
        end
        L=G.A[G.N+x]
        tail=-1
        for k in eachindex(L)
            lo,z=L[k];hi=(k==length(L) ? z : min(z,L[k+1][1]))-1
            pass=z>G.top[x] || Fast.clear(G,x,lo,hi,z,24)
            for y=lo:hi
                if G.active[G.M+y]==0
                    (y!=lo || (tail>=0 && Fast.query(G.active,tail+1,y,G.M,0,+)==0)) && continue
                end
                d=D[y+1]
                @assert d>=0
                while length(S)<=d;push!(S,Pt[]);end
                push!(S[d+1],(x,y));tail=y;n+=1
                if !pass
                    u,t=forced(G,x,y,z,loops)
                    u==0 && continue
                    push!(neg[x],(d,y,u,t))
                end
            end
        end
        G.top[x+1]=max(G.top[x],tail)
    end
    bound=fill(Y+1,length(S))
    for Qx in neg,(d,y,u,t) in Qx;bound[d+1]=min(bound[d+1],t);end
    trees=Dict{Int,Tree}()
    for (j,r) in pairs(S)
        if record!==nothing
            for (x,y) in r;push!(record,(x,y,j-1));end
        end
        lo=bound[j];filter!(p->last(p)>=lo,r)
        isempty(r) || (trees[j-1]=build(r))
    end
    G,Q=Fast.build(X,Y,H,V,Sweep.tree(h),Sweep.tree(v,true));q=1
    HH=Tuple{Int,Int}[];VV=Tuple{Int,Int}[]
    hits=tot=maxcnt=0
    banned=Set{Pt}();edges=Tuple{Pt,Pt}[];vals=Pt[]
    for x=1:X
        Sweep.update(G.HH,x);Sweep.update(G.VV,x)
        while q<=length(Q) && Q[q][1]<=x
            _,y,l=Q[q];Fast.update(G,y,l);q+=1
        end
        for (d,y,u,t) in neg[x]
            haskey(trees,d) || continue
            T=trees[d];count=Ref(0)
            empty!(vals)
            empty!(HH);empty!(VV)
            hin!(HH,G,x,y,t,1,0,G.N-1);vin!(VV,G,y,u,1,0,G.M-1)
            if contains(G,x,y,u,t,T,1,1,length(T.p),count,budget,vals,cap,HH,VV)
                push!(banned,(x,y));hits+=1
            else
                hits+=!isempty(vals)
                for p in vals;push!(edges,((x,y),p));end
            end
            tot+=count[];maxcnt=max(maxcnt,count[])
        end
    end
    size,excluded=choose(edges,banned)
    if record!==nothing

        mark=union(banned,excluded);filter!(p->!((p[1],p[2]) in mark),record)
    end
    @assert all(p->!(p in banned),excluded)
    (;lower=n-length(banned)-length(excluded),count=n,queries=sum(length,neg),hits,edges=length(edges),vertices=size,discard=length(banned),cover=length(excluded),visits=tot,maxvisits=maxcnt)
end
end


module RIndex
import ..Sweep
struct Index
    state::Vector{NTuple{3,Int32}}
    roots::Vector{Int}
    births::Vector{Int}
end
function set!(a,k,l,r,b,d)::Int
    if l==r;push!(a,(0,0,d));return length(a);end
    i,j,_=a[k];m=(l+r)>>>1
    if b>m;j=set!(a,j,m+1,r,b,d)
    else;i=set!(a,i,l,m,b,d);end
    push!(a,(i,j,max(a[i][3],a[j][3])))
    length(a)
end
function index(P,turn)
    g,S,w,X,Y=Sweep.history(P,turn)
    a=NTuple{3,Int32}[(1,1,0)]
    u=[Tuple{Int,Int}[] for _=0:Y]
    for (b,(x,y)) in pairs(g)
        push!(u[y+1],(b,X+1))
        for (h,d,_) in S[b];push!(u[h+1],(b,d));end
    end
    k=1;rs=Int[]
    for U in u
        for (b,d) in U;k=set!(a,k,1,length(g),b,d);end
        push!(rs,k)
    end
    Index(a,rs,first.(g))
end
function alive(a,k,l,r,p,q)::Int
    i,j,d=a[k]
    (d<=q || l>p) && return 0
    l==r && return 1
    m=(l+r)>>>1
    alive(a,i,l,m,p,q)+alive(a,j,m+1,r,p,q)
end
rank(I,t,l,r)=alive(I.state,I.roots[t+1],1,length(I.births),searchsortedlast(I.births,l),r)
# H is horizontal, V vertical. Compare parallel cross sections
# using the common vector space at the two proposed grades.
function keep(H,V,x,y,w,h,d,depth)
    @assert w<x && y<h
    lower=rank(H,y,w,x)
    lower==rank(V,w,y,h) || return 1
    upper=rank(H,h,w,x)
    upper==rank(V,x,y,h) || return 2
    for (A,B,s,t,m,n) in ((H,V,w,x,y,h),(V,H,y,h,w,x))
        a0=lower;b0=d;r0=lower
        total=min(depth+1,t-s)
        for i=1:total-1
            z=s+div(i*(t-s),total)
            a=rank(A,m,z,t);b=rank(A,n,s,z)
            r=rank(B,z,m,n)
            a+b-d<=r<=min(a,b) || return 3
            b-b0<=r-r0<=a-a0 || return 4
            a0=a;b0=b;r0=r
        end
    end
    5
end
end

# Leave high dimensions to the rectangle test alone. On the other
# dimensions optionally check ranks before adding an edge.
module Refine
import ..Fast, ..Sweep, ..RIndex
import ..Separate: contains,choose,forced,hin!,vin!,Pt,Tree,build
function one(X,Y,H,V,h,v;loops=72,cap=100,budget=3500,record=nothing,dimcap=64,index=nothing,depth=56)
    G,Q=Fast.build(X,Y,H,V,Sweep.tree(h),Sweep.tree(v,true));q=1
    D=zeros(Int,Y+1)
    data=sort!(collect(H);by=a->abs(a[1]));i=1
    neg=[NTuple{4,Int}[] for _=1:X]
    S=Vector{Pt}[];n=1;extra=0;hist=zeros(Int,5)
    for x=1:X
        Sweep.update(G.HH,x);Sweep.update(G.VV,x)
        while q<=length(Q) && Q[q][1]<=x
            _,y,l=Q[q];Fast.update(G,y,l);q+=1
        end
        begin
            while i<=length(data) && abs(data[i][1])==x
                a,b,c=data[i];i+=1
                @inbounds for j=b+1:c;D[j]+=sign(a);end
            end
        end
        L=G.A[G.N+x]
        tail=-1
        for k in eachindex(L)
            lo,z=L[k];hi=(k==length(L) ? z : min(z,L[k+1][1]))-1
            pass=z>G.top[x] || Fast.clear(G,x,lo,hi,z,24)
            for y=lo:hi
                if G.active[G.M+y]==0
                    (y!=lo || (tail>=0 && Fast.query(G.active,tail+1,y,G.M,0,+)==0)) && continue
                end
                d=D[y+1]
                @assert d>=0
                tail=y;n+=1
                if !pass
                    u,t=forced(G,x,y,z,loops)
                    if u!=0
                        if d>dimcap;extra+=1;continue;end
                        push!(neg[x],(d,y,u,t))
                    end
                end
                record===nothing || push!(record,(x,y,d))
                d>dimcap && continue
                while length(S)<=d;push!(S,Pt[]);end
                push!(S[d+1],(x,y))
            end
        end
        G.top[x+1]=max(G.top[x],tail)
    end
    bound=fill(Y+1,length(S))
    for Qx in neg,(d,y,u,t) in Qx;bound[d+1]=min(bound[d+1],t);end
    trees=Dict{Int,Tree}()
    for (j,r) in pairs(S)
        lo=bound[j];filter!(p->last(p)>=lo,r)
        isempty(r) || (trees[j-1]=build(r))
    end
    G,Q=Fast.build(X,Y,H,V,Sweep.tree(h),Sweep.tree(v,true));q=1
    HH=Tuple{Int,Int}[];VV=Tuple{Int,Int}[]
    hits=tot=maxcnt=0
    banned=Set{Pt}();edges=Tuple{Pt,Pt}[];vals=Pt[]
    for x=1:X
        Sweep.update(G.HH,x);Sweep.update(G.VV,x)
        while q<=length(Q) && Q[q][1]<=x
            _,y,l=Q[q];Fast.update(G,y,l);q+=1
        end
        for (d,y,u,t) in neg[x]
            haskey(trees,d) || continue
            T=trees[d];count=Ref(0)
            empty!(vals)
            empty!(HH);empty!(VV)
            hin!(HH,G,x,y,t,1,0,G.N-1);vin!(VV,G,y,u,1,0,G.M-1)
            if contains(G,x,y,u,t,T,1,1,length(T.p),count,budget,vals,cap,HH,VV)
                push!(banned,(x,y));hits+=1
            else
                hits+=!isempty(vals)
                for p in vals
                    j=index===nothing ? 5 : RIndex.keep(index[1],index[2],x,y,Int(p[1]),Int(p[2]),d,depth)
                    hist[j]+=1
                    j==5 && push!(edges,((x,y),p))
                end
            end
            tot+=count[];maxcnt=max(maxcnt,count[])
        end
    end
    size,excluded=choose(edges,banned)
    if record!==nothing

        mark=union(banned,excluded);filter!(p->!((p[1],p[2]) in mark),record)
    end
    @assert all(p->!(p in banned),excluded)
    (;hist,extra,lower=n-extra-length(banned)-length(excluded),count=n,queries=sum(length,neg)+extra,hits=hits+extra,edges=length(edges),vertices=size,discard=extra+length(banned),cover=length(excluded),visits=tot,maxvisits=maxcnt)
end
end

# The primal edge across x at height y is listed in H on cut x.
# The other direction uses V with coordinates transposed.
module DualGrid
const Point=Tuple{Int,Int}
const Segment=NTuple{3,Int32}
# Signed input uses exclusive end coordinates. Output is the union, inclusive.
function merged!(v)
    for i in eachindex(v)
        c,l,r=v[i]
        v[i]=(abs(c),l,r-1)
    end
    sort!(v)
    n=0
    for (c,l,r) in v
        if n>0 && v[n][1]==c && l<=v[n][3]+1
            v[n]=(c,v[n][2],max(v[n][3],r))
        else
            n+=1
            v[n]=(c,l,r)
        end
    end
    resize!(v,n)
end
@inline function has(v,c,t)
    i=searchsortedlast(v,(Int32(c),Int32(t),typemax(Int32)))
    i>=1 && v[i][1]==c && t<=v[i][3]
end
# Count south/east pairs from north/east pairs by changes in a fixed cut.
function defects(X,Y,H,V,Z)
    net=0
    for (_,l,r) in H
        net+=(r==Y)-(l==0)
    end
    rev=Point[]; fwd=Point[]
    for (c,l,r) in H
        x=Int(c)
        if l>0 # N, not S
            y=Int(l)
            e=has(V,y,x)
            net-=e
            if !e && has(V,y,x-1)
                push!(rev,(x,y)) # source
            end
        end
        if r<Y # S, not N
            y=Int(r)+1
            e=has(V,y,x)
            net+=e
            if e && !has(V,y,x-1)
                push!(fwd,(x,y)) # sink
            end
        end
    end
    B=Z+net+length(fwd)
    (;B,sinks=fwd,sources=rev)
end

# Small explicit dual. The two sides of every square visit its centre only once.
function explicit(h,v)
    X,Y=size(h,1),size(v,2)
    @assert size(h)==(X,Y+1) && size(v)==(X+1,Y)
    used=falses(X,Y); sinks=Point[]; sources=Point[]
    for x=1:X,y=1:Y
        a=h[x,y]||v[x+1,y]
        b=h[x,y+1]||v[x,y]
        used[x,y]=a||b
        a && !b && push!(sinks,(x,y))
        b && !a && push!(sources,(x,y))
    end
    s=count(h)+count(v)
    B=1+s-count(used)+length(sinks)+length(sources)
    Z=1+count(h[:,1])+count(v[1,:])+count(h[:,2:end].&v[2:end,:])
    (;B,Z,used,sinks,sources)
end
end
# Maximum number of disjoint endpoint pairs admitting individual routes.
# We scan the doubled dual grid without enumerating unoccupied squares.
module DualRoutes
const PairId=Tuple{Int,Int}
struct Tree
    n::Int
    cover::Vector{Int}   # obstacles covering this whole node
    last::Vector{Int}    # highest blocked position in its subtree
    token::Vector{Int}   # 0 empty, -1 recompute, >0 union node
    unions::Vector{PairId}
    marks::Dict{Int,PairId}
end
Tree(y::Int)=Tree(y,zeros(Int,4y),zeros(Int,4y),zeros(Int,4y),PairId[],Dict{Int,PairId}())
# Keep a waypoint when passing an obstacle, leaving a start or reaching
# a target. A marked union has just one predecessor.
function stamp(t,id,x,y)
    id==0 && return 0
    push!(t.unions,(id,id))
    k=length(t.unions)
    t.marks[k]=(x,y)
    k
end
center(a)=(2a[1]-1,2a[2]-1)
function combine(t,a,b)
    (b==0 || a==b) && return a
    a==0 && return b
    push!(t.unions,(a,b))
    length(t.unions)
end
function obstacle!(t,a,b,d,i=1,l=1,r=t.n)
    if a<=l && r<=b
        t.cover[i]+=d
        @assert t.cover[i]>=0
    else
        m=(l+r)>>>1
        a<=m && obstacle!(t,a,b,d,2i,l,m)
        b>m && obstacle!(t,a,b,d,2i+1,m+1,r)
    end
    t.last[i]=t.cover[i]>0 ? r : (l==r ? 0 : max(t.last[2i],t.last[2i+1]))
    nothing
end
function prevblocked(t,y,i=1,l=1,r=t.n)
    (y<l || t.last[i]==0) && return 0
    y>=t.last[i] && return t.last[i]
    t.cover[i]>0 && return y
    m=(l+r)>>>1
    y<=m && return prevblocked(t,y,2i,l,m)
    max(t.last[2i],prevblocked(t,y,2i+1,m+1,r))
end
function erase!(t,a,b,i=1,l=1,r=t.n)
    t.token[i]==0 && return
    if a<=l && r<=b
        t.token[i]=0
    else
        m=(l+r)>>>1
        a<=m && erase!(t,a,b,2i,l,m)
        b>m && erase!(t,a,b,2i+1,m+1,r)
        t.token[i]=t.token[2i]==t.token[2i+1]==0 ? 0 : -1
    end
    nothing
end
function put!(t,y,id,i=1,l=1,r=t.n)
    id==0 && return
    if l==r
        t.token[i]=combine(t,t.token[i],id)
    else
        if t.token[i]==0
            t.token[2i]=t.token[2i+1]=0
        end
        t.token[i]=-1
        m=(l+r)>>>1
        y<=m ? put!(t,y,id,2i,l,m) : put!(t,y,id,2i+1,m+1,r)
    end
    nothing
end
function unionid(t,a,b,i=1,l=1,r=t.n)
    (a>b || t.token[i]==0) && return 0
    full=a<=l && r<=b
    full && t.token[i]>0 && return t.token[i]
    m=(l+r)>>>1
    u=a<=m ? unionid(t,a,b,2i,l,m) : 0
    v=b>m ? unionid(t,a,b,2i+1,m+1,r) : 0
    z=combine(t,u,v)
    full && (t.token[i]=z)
    z
end
function at(t,y)
    (y<=0 || y>t.n) && return 0
    unionid(t,prevblocked(t,y)+1,y)
end
function block!(t,a,b,x)
    # Below the cut, paths could already have risen through [a,b]
    # in the preceding column. Preserve their reach at b+1.
    if b<t.n && prevblocked(t,b+1)!=b+1
        put!(t,b+1,stamp(t,at(t,b),x+1,b+1))
    end
    erase!(t,a,b)
    obstacle!(t,a,b,1)
end

# Integral max flow. Internal arc capacities exceed the number of starts.
# Prune unreachable union nodes by walking back from all targets.
function packing(unions,ns,ends,marks,starts,targets)
    n=length(unions)
    live=falses(n)
    for e in ends
        e>0 && (live[e]=true)
    end
    for i=n:-1:ns+1
        live[i] || continue
        a,b=unions[i]
        live[a]=live[b]=true
    end
    idx=cumsum(Int.(live))
    s=idx[end]+1; t=s+1
    head=zeros(Int,t); dst=Int[]; following=Int[]; cap=Int[]
    function arc(i,j,c)
        push!(following,head[i],head[j])
        push!(dst,j,i); push!(cap,c,0)
        head[i]=length(dst)-1; head[j]=length(dst)
    end
    for i=1:ns
        live[i] && arc(s,idx[i],1)
    end
    for i=ns+1:n
        live[i] || continue
        a,b=unions[i]
        arc(idx[a],idx[i],ns+1)
        a!=b && arc(idx[b],idx[i],ns+1)
    end
    terminals=PairId[]
    for (i,e) in pairs(ends)
        e>0 || continue
        arc(idx[e],t,1)
        push!(terminals,(length(dst)-1,i))
    end
    q=zeros(Int,t); level=similar(q); via=similar(q); cur=similar(q)
    f=rounds=0
    rev(k)=isodd(k) ? k+1 : k-1
    while true
        fill!(level,-1)
        q[1]=s; level[s]=0
        first=last=1
        while first<=last
            u=q[first]; first+=1
            level[t]>=0 && level[u]>=level[t] && break
            k=head[u]
            while k>0
                v=dst[k]
                if cap[k]>0 && level[v]<0
                    last+=1; q[last]=v; level[v]=level[u]+1
                end
                k=following[k]
            end
        end
        level[t]<0 && break
        rounds+=1
        copyto!(cur,head)
        u=s
        while true
            if u==t
                f+=1
                while u!=s
                    k=via[u]
                    cap[k]-=1; cap[rev(k)]+=1
                    u=dst[rev(k)]
                end
                continue
            end
            k=cur[u]
            while k>0 && (cap[k]==0 || level[dst[k]]!=level[u]+1)
                k=following[k]
            end
            cur[u]=k
            if k==0
                u==s && break
                level[u]=-2
                u=dst[rev(via[u])]
            else
                u=dst[k]; via[u]=k
            end
        end
    end
    # The residual cut uses only unit arcs. Check every capacity and
    # all internal balances as well as the cut value.
    balance=zeros(Int,t)
    cut=0
    for k=1:2:length(dst)
        u=dst[k+1]; v=dst[k]
        c=(u==s || v==t) ? 1 : ns+1
        @assert cap[k]+cap[k+1]==c && min(cap[k],cap[k+1])>=0
        balance[u]-=cap[k+1]; balance[v]+=cap[k+1]
        level[u]>=0 && level[v]<0 && (cut+=c)
    end
    @assert f==cut==balance[t]==-balance[s] && all(iszero,view(balance,1:s-1))
    # Decompose the integral flow. Even arcs carry the amount still
    # available on their forward mates.
    names=findall(live)
    paths=Vector{PairId}[]
    for (e,i) in terminals
        cap[e+1]==1 || continue
        u=dst[e+1]
        p=[center(targets[i])]
        while names[u]>ns
            haskey(marks,names[u]) && push!(p,marks[names[u]])
            k=head[u]
            while k!=0 && !(iseven(k) && cap[k]>0)
                k=following[k]
            end
            @assert k>0
            cap[k]-=1
            u=dst[k]
        end
        push!(p,center(starts[names[u]]))
        push!(paths,reverse!(p))
    end
    @assert length(paths)==f
    paths
end

function solve(X,Y,H,V,starts,targets)
    (isempty(starts) || isempty(targets)) && return Vector{PairId}[]
    w=2X-1; h=2Y-1
    t=Tree(h)
    ns=length(starts)
    resize!(t.unions,ns)
    ends=zeros(Int,length(targets))
    # Odd coordinates are original dual centers. The central lines of
    # the outermost ranks cannot be used and are omitted.
    add=NTuple{3,Int}[]; sub=NTuple{3,Int}[]
    for (x,a,b) in H
        v=(2Int(x)-1,max(1,2Int(a)-1),min(h,2Int(b)+1))
        push!(add,v)
        v[1]>1 && push!(sub,(v[1]-1,v[2],v[3]))
    end
    for (y,a,b) in V
        z=2Int(y)-1
        push!(add,(min(w,2Int(b)+1),z,z))
        a>=2 && push!(sub,(2Int(a)-2,z,z))
    end
    sort!(add); sort!(sub)
    @assert issorted(starts) && issorted(targets)
    i=length(add); j=length(sub); k=length(targets); g=ns
    west=ns+1
    for x=w:-1:1
        e=k
        while k>0 && 2targets[k][1]-1==x
            y=2targets[k][2]-1
            ends[k]=stamp(t,at(t,y),x+1,y)
            k-=1
        end
        while i>0 && add[i][1]==x
            _,a,b=add[i]; block!(t,a,b,x); i-=1
        end
        while j>0 && sub[j][1]==x
            _,a,b=sub[j]; obstacle!(t,a,b,-1); j-=1
        end
        # Routes leaving the previous starts to the west.
        for id=g+1:west-1
            y=2starts[id][2]-1
            @assert prevblocked(t,y)<y
            put!(t,y,stamp(t,id,x,y))
        end
        west=g+1
        while g>0 && 2starts[g][1]-1==x
            y=2starts[g][2]
            if y<=h
                @assert prevblocked(t,y)<y
                put!(t,y,stamp(t,g,x,y))
            end
            g-=1
        end
        for id=k+1:e
            y=2targets[id][2]-2
            ends[id]=combine(t,ends[id],stamp(t,at(t,y),x,y))
        end
    end
    @assert i==j==k==g==0
    packing(t.unions,ns,ends,t.marks,starts,targets)
end
end

module Bands
import ..Coverage as C, ..Stair
# Every maximum chooses its first maximizer. Restrict the cuts to each
# child before decoding it, then translate the sample back into its parent.
shift(f,x,y)=f===nothing ? nothing : (a,b)->f(a+x,b+y)
swap(f)=f===nothing ? nothing : (a,b)->f(b,a)
struct Sink{F}
    send::F
end
Base.push!(s::Sink,t)=s.send(t...)
function rect(X,Y,H,V,k,send=nothing)
    a=C.chaincount(X,Y,H,V); b=C.chaincount(Y,X,V,H)
    options=Function[send->C.chaincount(X,Y,H,V;emit=send),
                     send->C.chaincount(Y,X,V,H;emit=swap(send))]
    values=[a,b]
    if k>0 && X>0 && Y>0 && !isempty(H) && !isempty(V)
        push!(values,Stair.solve(X,Y,H,V))
        push!(options,s->Stair.solve(X,Y,H,V;points=Sink(s)))
        for (w,q,U,D,flip) in ((X,Y,H,V,false),(Y,X,V,H,true)), n in (4,12)
            leaves=C.coarse(w,q,U,n)
            length(leaves)==1 && continue
            part = function (f)
                total=0
                for (l,r,b,t) in leaves
                    total+=rect(r-l,t-b,C.clip(U,l,r,b,t),C.clip(D,b,t,l,r),k-1,
                                shift(flip ? swap(f) : f,l,b))
                end
                total
            end
            push!(values,part(nothing)); push!(options,part)
        end
    end
    v,i=findmax(values)
    if send!==nothing; @assert options[i](send)==v; end
    v
end
function freepack(X,Y,H,V,send=nothing)
    levels=sort!(unique!([a for (a,b,c) in V if b==0 && c==X+1]))
    starts=[0;levels];ends=[levels;Y+1]
    hc=[C.Edge[] for _ in starts];vc=[C.Edge[] for _ in starts]
    for (a,b,c) in H
       for i=searchsortedlast(starts,b):searchsortedlast(starts,c-1)
          push!(hc[i],(a,max(b-starts[i],0),min(c,ends[i])-starts[i]))
       end
    end
    for (a,b,c) in V
       i=searchsortedlast(starts,a);a==starts[i] && continue
       push!(vc[i],(a-starts[i],b,c))
    end
    sum(i->rect(X,ends[i]-starts[i]-1,hc[i],vc[i],1,shift(send,0,starts[i])),eachindex(starts))
end
function level(X,Y,H,V,n,send=nothing)
   total=0
   for (x,r,l,t) in C.coarse(X,Y,H,n)
       h=C.clip(H,x,r,l,t);v=C.clip(V,l,t,x,r)
        a=freepack(r-x,t-l,h,v); b=C.chaincount(r-x,t-l,h,v)
        if send!==nothing
            u=shift(send,x,l)
            a>=b ? freepack(r-x,t-l,h,v,u) : C.chaincount(r-x,t-l,h,v;emit=u)
        end
        total+=max(a,b)
   end
   total
end
function solve(X,Y,H,V,a,send=nothing)
    total=0
    for (x,r,l,t) in C.coarse(X,Y,H,a)
        h=C.clip(H,x,r,l,t);v=C.clip(V,l,t,x,r)
        best,k=findmax(b->level(r-x,t-l,h,v,b),[1,2,3,4,5,6,8])
        send===nothing || level(r-x,t-l,h,v,[1,2,3,4,5,6,8][k],shift(send,x,l))
        total+=best
    end
    total
end
end
module OneBlocks

import ..Coverage as C, ..Stair
const Pt=Tuple{Int,Int}
function chain(X,Y,H,V,record)
    n=C.chaincount(X,Y,H,V)
    P=Pt[]
    if record
        for (a,b,lo,hi) in C.slices(X,Y,H)
            best=Pt[]
            for i=a:b
                T=Pt[(i,lo)]
                for y=lo+1:hi
                    any(z->z[1]==y && z[2]<=i<z[3],V) && push!(T,(i,y))
                end
                length(T)>length(best) && (best=T)
            end
            append!(P,best)
        end
        @assert n==length(P)
    end
    n,P
end
function pack(X,Y,H,V,N,ms;out=nothing)
    record=out!==nothing
    total=0;P=Pt[]
    for (x,r,l,t) in C.coarse(X,Y,H,N)
        h0=C.clip(H,x,r,l,t);v0=C.clip(V,l,t,x,r)
        best,B=chain(r-x,t-l,h0,v0,record)
        for m in ms
            d=0;U=Pt[]
            for (f,g,i,j) in C.coarse(t-l,r-x,v0,m)
                h=C.clip(h0,i,j,f,g);v=C.clip(v0,f,g,i,j)
                a,L=chain(j-i,g-f,h,v,record)
                b,R=chain(g-f,j-i,v,h,record)
                S=Pt[]
                c=Stair.solve(j-i,g-f,h,v;points=record ? S : nothing,steps=64)
                d+=max(a,b,c)
                if record
                    W=a>=max(b,c) ? L : b>=c ? reverse.(R) : S
                    append!(U,[(i+u,f+w) for (u,w) in W])
                end
            end
            if d>best;best=d;B=U;end
        end
        total+=best
        record && append!(P,[(x+u,l+w) for (u,w) in B])
    end
    if record
        @assert length(P)==length(unique(P))==total
        for (x,y) in P;out(x,y);end
    end
    total
end
end

include("selection.jl")
include("paths.jl")
end
