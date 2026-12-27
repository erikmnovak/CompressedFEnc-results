module SL
const Pt=Tuple{Int,Int}
const Rect=NTuple{5,Int}
function scc(G)
 n=length(G)
 seen=falses(n);out=Int[]
 T=[Int[] for _ in 1:n]
 for (i,a) in pairs(G),j in a;push!(T[j],i);end
 for i=1:n
    seen[i] && continue
    stack=[i]
    while !isempty(stack)
       j=pop!(stack)
       if j<0;push!(out,-j);continue;end
       seen[j] && continue
       seen[j]=true;push!(stack,-j);append!(stack,G[j])
    end
 end
 r=0;id=zeros(Int,n)
 for i in Iterators.reverse(out)
    id[i]!=0 && continue
    r+=1;stack=[i]
    while !isempty(stack)
       j=pop!(stack);id[j]!=0 && continue
       id[j]=r;append!(stack,T[j])
    end
 end
 id
end
function thin(X,Y,h,v)
 H=[Pt[] for _ in 1:X]
 VS=[Pt[] for _ in 0:X]
 for (a,b,c) in h;push!(H[abs(a)],(b,c));end
 for (a,b,c) in v,x=b+1:c;push!(VS[x],(abs(a),sign(a)));end
 prev=NTuple{3,Int}[]
 dims=Int[]
 arcs=Set{Pt}()
 cells=NTuple{5,Int}[]
 at=Int[]
 for j=1:X+1
    s=VS[j];sort!(s)
    d=b=i=0;k=1;cur=NTuple{3,Int}[];sizehint!(cur,length(s)+1)
    while i<=length(s)
      t=i==length(s) ? Y : s[i+1][1]-1
      while k<=length(prev) && prev[k][1]<b;k+=1;end
      if k>length(prev) || prev[k][1]>t || prev[k][2]<t || any(e->e[1]<=t && e[2]>t,H[j-1])
         @assert d>=0
         push!(dims,d);q=length(dims)
         push!(cells,(j,j,b,t,q));push!(at,length(cells))
      else
         q=prev[k][3]
         @assert d==dims[q]
         if prev[k][1]==b && prev[k][2]==t
            r=at[q];cells[r]=(cells[r][1],j,b,t,q)
         else
            push!(cells,(j,j,b,t,q));at[q]=length(cells)
         end
         k+=1
      end
      if d>0 && !isempty(cur) && dims[cur[end][3]]>0
        push!(arcs,(cur[end][3],q))
      end
      push!(cur,(b,t,q))
      i==length(s) && break
      b=t+1
      while i<length(s) && s[i+1][1]==b;i+=1; d+=s[i][2];end
    end
    l=1
    for (a,b,p) in prev
        dims[p]==0 && continue
        while cur[l][2]<a;l+=1;end
        k=l
        while k<=length(cur) && cur[k][1]<=b
            q=cur[k][3]
            q==p || dims[q]==0 || push!(arcs,(p,q))
            k+=1
        end
    end
    prev=cur
 end
 dims,sort!(collect(arcs)),cells
end
function reach(X,Y,d,E,C)
 n=length(d);g=[Int[] for _=1:n]
 for (u,v) in E
   push!(g[u],v);push!(g[v],u)
 end
 tree=zeros(Int,Y+1)
 events=NTuple{4,Int}[]
 for (x,r,b,t,q) in C
    d[q]==0 && continue
    push!(events,(x,0,b+1,q),(r,1,t+1,q))
 end
 sort!(events)
 for (x,a,j,q) in events
    if a==0
       while j<=Y+1
          push!(g,Int[]);p=length(g);push!(g[q],p)
          tree[j]>0 && push!(g[tree[j]],p)
          tree[j]=p;j+=j&(-j)
       end
    else
       while j>0
          tree[j]>0 && push!(g[tree[j]],q)
          j-=j&(-j)
       end
    end
 end
 id=scc(g);m=maximum(id)
 pts=[Int[] for _=1:m]
 for i in eachindex(g);push!(pts[id[i]],i);end
 dep=zeros(Int,m)
 for i=1:m
   dep[i]+=any(x->x<=n && d[x]>0,pts[i])
   for x in pts[i], y in g[x]
     @assert id[y]>=i
     id[y]==i && continue
     dep[id[y]]=max(dep[id[y]],dep[i])
   end
 end
 id=id[1:n]
 lev=dep[id]
 val=filter(i->d[i]>0,1:n)
 @assert all(i->lev[i]>0,val)
 nc=length(unique(id[val]));r=maximum(lev[val];init=0)
 # Verify the order independently by querying the maximum earlier level
 # with ties allowed only inside one component. Check all positive edges.
 validate(Y,d,id,lev,E,events)
 interiors=hulls(d,id,C)
 private=intersections(d,C,interiors)
 # One anchor per component. Components with the same level and anchor
 # dimension share that label. No other nonzero label is shared.
 anchor=Dict{Int,Int}()
 for l in val
    k=id[l]
    if !haskey(anchor,k) || d[l]<d[anchor[k]];anchor[k]=l;end
 end
 @assert nc==length(anchor)
 share=length(unique([(lev[x],d[x]) for x in values(anchor)]))
 upper=length(val)+length(private)+r+1-nc+share
 (upper=upper,labels=n,nonzero=length(val),components=nc,levels=r,internal=length(private),anchors=share,id=id,level=lev,anchor=anchor)
end
function validate(Y,d,id,lev,E,ev)
 for (i,j) in E;@assert id[i]==id[j];end
 # Maintain the two possible extremes of the component number on ties.
 for sign in (-1,1)
    tree=fill((0,0),Y+1)
    for (_,a,j,q) in ev
       if a==0
          while j<=Y+1
             tree[j]=max(tree[j],(lev[q],sign*id[q]));j+=j&(-j)
          end
       else
          while j>0
             @assert tree[j]<=(lev[q],sign*id[q])
             j-=j&(-j)
          end
       end
    end
 end
end
# In each column of an order convex hull, take the lowest earlier bottom
# and the highest later top. Both limits are constant between endpoints.
function hulls(d,id,C)
 ob=Dict{Int,Vector{Rect}}()
 for a in C
    d[a[5]]==0 && continue
    push!(get!(()->Rect[],ob,id[a[5]]),a)
 end
 hull=Rect[]
 for (k,Z) in ob
    all(z->z[5]==Z[1][5],Z) && continue
    lo=sort!([(x,b) for (x,_,b,_,_) in Z])
    hi=sort!([(r+1,t) for (_,r,_,t,_) in Z])
    for i=length(hi)-1:-1:1;hi[i]=(hi[i][1],max(hi[i][2],hi[i+1][2]));end
    ends=sort!(unique!([first.(lo);first.(hi)]))
    i=j=1;b=typemax(Int)
    for u in 1:length(ends)-1
       x=ends[u]
       while i<=length(lo) && lo[i][1]<=x;b=min(b,lo[i][2]);i+=1;end
       while hi[j][1]<=x;j+=1;end
       t=hi[j][2]
       b<=t && push!(hull,(x,ends[u+1]-1,b,t,k))
    end
 end
 hull
end
function intersections(d,C,hull)
 zero=filter(z->d[z[5]]==0,C)
 ev=NTuple{3,Int}[]
 for (sign,A) in ((1,zero),(-1,hull)),(i,(x,w,_,_,_)) in pairs(A)
    push!(ev,(x,1,sign*i),(w+1,0,sign*i))
 end
 sort!(ev)
 activeZ=Set{Int}();activeH=Set{Int}();out=Set{Pt}()
 for (_,a,i) in ev
   now,other=i>0 ? (activeZ,activeH) : (activeH,activeZ)
   if a==0;delete!(now,i);continue;end
   for j in other
      u=zero[max(i,j)];v=hull[-min(i,j)]
      u[3]<=v[4] && v[3]<=u[4] && push!(out,(u[5],v[5]))
   end
   push!(now,i)
 end
 @assert isempty(activeZ) && isempty(activeH)
 out
end
using Random
end
