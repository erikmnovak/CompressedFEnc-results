module Direct
const tens=[Int128(10)^j for j in 0:36]
const F=Tuple{Int,Int128}
const Grade=Tuple{F,F}
# Parse the two fields of a grade in one forward scan. Retain the
# original byte offsets of the relations for a second scan of the supports.
@inline function skips(s,i)
    while s[i]==32 || s[i]==9 || s[i]==13;i+=1;end
    i
end
@inline function number(s,i)
    sign=1;frac=0;digits=0;e=0;dot=false;m=Int128(0);seen=false
    if s[i]==45;sign=-1;i+=1
    elseif s[i]==43;i+=1
    end
    while true
        c=Int(s[i])
        if 48<=c<=57
            seen=true
            @assert digits<36
            m=10m+(c-48);digits+=(m!=0);frac+=dot;i+=1
        elseif c==46 && !dot
            dot=true;i+=1
        else
            break
        end
    end
    if s[i]==101 || s[i]==69
        i+=1;neg=s[i]==45
        if neg || s[i]==43;i+=1;end
        @assert 48<=s[i]<=57
        while 48<=s[i]<=57
            e=10*e+(Int(s[i])-48);i+=1
        end
        neg && (e=-e)
    end
    @assert seen && -4000<e<4000 && frac<5000
    z=iszero(m) ? (0,Int128(0)) : (sign*(10000+e-frac+digits),sign*m*tens[37-digits])
    z,i
end
function scan(path,h,ng,nr)
    s=read(path)
    push!(s,0x0a,0x00)
    g=Vector{Grade}(undef,ng);r=Vector{Grade}(undef,nr)
    supp=Vector{Int}(undef,nr)
    k=0;i=1
    while i<length(s)
        i=skips(s,i);i==length(s) && break
        if s[i]==35 || s[i]==10
            while s[i]!=10;i+=1;end
            i+=1;continue
        end
        k+=1
        if k<=3
            j=i
            while s[i]!=10 && s[i]!=35;i+=1;end
            a=strip(String(s[j:i-1]))
            if k==1;@assert a=="scc2020"
            elseif k==2;@assert a=="2"
            else;@assert parse.(Int,split(a))==[nr,ng,0]
            end
        else
            j=k-3
            x,i=number(s,i);@assert s[i]==32 || s[i]==9
            y,i=number(s,skips(s,i));i=skips(s,i)
            @assert s[i] in (59,35,10)
            if s[i]==59;i=skips(s,i+1);end
            if j<=nr
                r[j]=(x,y);supp[j]=i
            else
                @assert s[i]==35 || s[i]==10
                g[j-nr]=(x,y)
            end
        end
        while s[i]!=10;i+=1;end
        i+=1
    end
    @assert k==3+nr+ng
    cols=[Int[] for _=1:nr];seen=zeros(Int,ng);nz=bad=badcols=badx=bady=0
    witness=(-1,-1)
    for i=1:nr
        u,v=r[i]
        before=bad
        t=supp[i]
        while s[t]!=10 && s[t]!=35
            @assert 48<=s[t]<=57
            j=0
            while 48<=s[t]<=57
                j=10j+(Int(s[t])-48);t+=1
            end
            t=skips(s,t);j+=1
            @assert 1<=j<=ng && seen[j]!=i
            seen[j]=i;push!(cols[i],j)
            x,y=g[j];nz+=1
            if x>u || y>v
                bad==0 && (witness=(i-1,j-1))
                bad+=1;badx+=(x>u);bady+=(y>v)
            end
        end
        badcols+=(bad!=before)
    end
    @assert bad==0; (g,r,cols,nz)
end

function presentation(path,ng,nr)
    rankgrid(scan(path,nothing,ng,nr)...)
end
function rankgrid(g,r,c,nz)
    z=vcat(g,r)
    xs=sort!(unique(first.(z)));ys=sort!(unique(last.(z)))
    xi=Dict(x=>i for (i,x) in enumerate(xs));yi=Dict(y=>i for (i,y) in enumerate(ys))
    rank(p)=(xi[p[1]],yi[p[2]])
    (generators=rank.(g),relations=rank.(r),columns=c,nx=length(xs),ny=length(ys),xs=xs,ys=ys)
end
module Marks
const Pt=Tuple{Int,Int}
Bad(ranges,Y)=nothing
include("marks.jl")
end
function marks(p)
    h=NTuple{3,Int32}[];v=similar(h)
    t=Tuple{Int,Int}[];ev=NTuple{3,Int}[]
    Marks.scan(p,1,t,ev,h)
    Marks.scan(p,2,t,ev,v)
    h,v
end
const Tri=NTuple{3,Int}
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

const INF=typemax(Int)÷4
# Dynamic ordered set in a hierarchy of occupancy masks.
struct Ordered
    z::Vector{Vector{UInt64}}
    function Ordered(m)
        z=Vector{UInt64}[]
        while true
            m=cld(m,64)
            push!(z,zeros(UInt64,m))
            m<=1 && return new(z)
        end
    end
end
@inline bit(i)=UInt64(1)<<((i-1)&63)
@inline cell(i)=1+((i-1)>>6)
@inline present(a,i)=!iszero(@inbounds a.z[1][cell(i)]&bit(i))
@inline function flip!(a,i)
    @inbounds for v in a.z
        j=cell(i);u=v[j];w=u⊻bit(i);v[j]=w
        u!=0 && w!=0 && break
        i=j
    end
end
@inline function pred(a,i)
    i<1 && return 0
    @inbounds for j in 1:length(a.z)
        k=cell(i);v=a.z[j][k]&((bit(i)<<1)-UInt64(1))
        if v!=0
            i=64k-leading_zeros(v)
            for h=j-1:-1:1
                i=64i-leading_zeros(a.z[h][i])
            end
            return i
        end
        i=k-1;i==0 && break
    end
    0
end
@inline function succ(a,i)
    @inbounds for j in 1:length(a.z)
        k=cell(i);k>length(a.z[j]) && break
        v=a.z[j][k]&(-bit(i))
        if v!=0
            i=64k-63+trailing_zeros(v)
            for h=j-1:-1:1
                i=64i-63+trailing_zeros(a.z[h][i])
            end
            return i
        end
        i=k+1
    end
    INF
end

function bump!(a,y,d)
    while y<=length(a)
        a[y]+=d
        y+=y&(-y)
    end
end
function cumulative(a,y)
    s=0
    while y>0
        s+=a[y]
        y-=y&(-y)
    end
    s
end

# Vertical steps within a run. At a cut between columns, remove precisely
# the marked rows and the overlaps in which an endpoint increases.
function rectangles(X,Y,H,V)
    change=[Int[] for _=1:X]
    vertical=Tri[];horizontal=Tri[]
    k=1
    for y=1:Y-1
        z=1
        while k<=length(V) && V[k][1]==y
            _,a,b=V[k];k+=1
            push!(change[a],y)
            b<X && push!(change[b+1],y)
            z<a && push!(vertical,(y,z,a-1))
            z=b+1
        end
        z<=X && push!(vertical,(y,z,X))
    end
    tops=Ordered(Y);fen=zeros(Int,Y)
    flip!(tops,Y);bump!(fen,Y,1)
    for y in change[1];flip!(tops,y);bump!(fen,y,1);end
    j=1;links=0
    blocked=Tuple{Int,Int}[]
    for x=1:X-1
        empty!(blocked)
        while j<=length(H) && H[j][1]==x
            _,b,c=H[j];push!(blocked,(b,c));j+=1
        end
        for y in change[x+1]
            present(tops,y) || push!(blocked,(y+1,succ(tops,y+1)))
        end
        for y in change[x+1]
            flip!(tops,y);bump!(fen,y,present(tops,y) ? 1 : -1)
        end
        for y in change[x+1]
            present(tops,y) || push!(blocked,(pred(tops,y-1)+1,y))
        end
        z=1
        for (b,c) in sort!(blocked)
            if z<b
                push!(horizontal,(x,z,b-1))
                links+=cumulative(fen,b-1)-cumulative(fen,z-1)
            end
            z=max(z,c+1)
        end
        if z<=Y
            push!(horizontal,(x,z,Y))
            links+=cumulative(fen,Y)-cumulative(fen,z-1)
        end
    end
    horizontal,vertical,links
end
function encoding(p,h,v)
    H=runs(h);V=runs(v);X=p.nx+1;Y=p.ny+1
    C=X+span(V);R=Y+span(H)
    if C<=R
        hx,vy,links=rectangles(X,Y,H,V)
    else
        vy,hx,links=rectangles(Y,X,V,H)
    end
    (hx=hx,vy=vy,orientation=C<=R ? "column" : "row",runs=min(C,R),links=links,F=min(C,R)-links)
end
function axis(io,key,xs)
    print(io,"axis ",key)
    for (s,m) in xs
        write(io," >= ")
        if m==0
            write(io,"0"); continue
        end
        k=abs(s)-10036
        while k<0 && m%10==0
            m=div(m,10);k+=1
        end
        if k>=0
            print(io,m,"0"^k)
        elseif k>=-36
            a=tens[1-k];g=gcd(m,a)
            print(io,div(m,g),"/",div(a,g))
        else
            a=big(10)^(-k);g=gcd(m,a)
            print(io,div(m,g),"/",div(a,g))
        end
    end
    write(io,'\n')
end
function diagram(io,p)
    println(io,"diagram quotient\ngenerators ",length(p.generators))
    for (x,y) in p.generators
        println(io,x+1," ",y+1)
    end
    println(io,"relations ",length(p.relations))
    for (i,(x,y)) in enumerate(p.relations)
        col=p.columns[i]
        println(io,x+1," ",y+1," ",length(col))
        for j in col;println(io,j," 1");end
    end
end
function emit(io,p,E)
    println(io,"fenc\nfield Fp 2\nparameters x y\ntarget image\nclassifier collapse")
    axis(io,"x",p.xs);axis(io,"y",p.ys)
    println(io,"contracts ",length(E.hx)+length(E.vy))
    for (x,a,b) in E.hx;println(io,"x ",x,"..",x+1," ",a,"..",b);end
    for (y,a,b) in E.vy;println(io,"y ",a,"..",b," ",y,"..",y+1);end
    diagram(io,p)
end
end
