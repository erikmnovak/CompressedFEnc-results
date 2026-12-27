# All record files used here are plain CSV without quoted fields.
function table(path)
    open(path) do io
        keys=String.(split(readline(io),','))
        @assert allunique(keys)
        map(eachline(io)) do line
            values=String.(split(line,',';keepempty=true))
            @assert length(keys)==length(values)
            Dict(zip(keys,values))
        end
    end
end
num(a,k)=parse(Int,a[k])
index()=table(joinpath(@__DIR__,"..","results.csv"))
function readgrid(io,r)
    # Read only the ranked quotient in the two-parameter release format.
    # The signed intervals for the tests must be recomputed before merging.
    for line in ("fenc","field Fp 2","parameters x y","target image","classifier collapse")
        @assert readline(io)==line
    end
    for (axis,k) in (("x","X"),("y","Y"))
        s=readline(io)
        @assert startswith(s,"axis "*axis*" ") && count(" >= ",s)==num(r,k)
    end
    offset=position(io)
    c=split(readline(io));@assert c[1]=="contracts"
    for i=1:parse(Int,c[2]);readline(io);end
    @assert readline(io)=="diagram quotient"
    ng=num(r,"generators");nr=num(r,"relations");nx=num(r,"X");ny=num(r,"Y")
    @assert readline(io)=="generators $ng"
    function grade(x,y)
        @assert 2<=x<=nx+1 && 2<=y<=ny+1
        (x-1,y-1)
    end
    generators=[grade(parse.(Int,split(readline(io)))...) for i=1:ng]
    @assert readline(io)=="relations $nr"
    relations=Tuple{Int,Int}[];columns=Vector{Int}[]
    for i=1:nr
        x,y,n=parse.(Int,split(readline(io)))
        push!(relations,grade(x,y)); a=Int[]
        for _=1:n
            j,v=parse.(Int,split(readline(io)))
            @assert 1<=j<=ng && v==1 && all(generators[j].<=relations[i])
            push!(a,j)
        end
        @assert allunique(a)
        push!(columns,a)
    end
    @assert eof(io)
    p=(;generators,relations,columns,nx,ny)
    h,v,E=recompute(p,r)
    seek(io,offset)
    @assert readline(io)=="contracts $(length(E.hx)+length(E.vy))"
    for (x,a,b) in E.hx
        @assert readline(io)=="x $x..$(x+1) $a..$b"
    end
    for (y,a,b) in E.vy
        @assert readline(io)=="y $a..$b $y..$(y+1)"
    end
    p,h,v
end
function loadgrid(root,r,raw=nothing)
    if raw===nothing
        f=joinpath(root,r["output"])
        @assert filesize(f)==num(r,"output_bytes")
        return open(io->readgrid(io,r),f)
    else
        p=Direct.presentation(raw,num(r,"generators"),num(r,"relations"))
    end
    h,v,E=recompute(p,r)
    p,h,v
end
function recompute(p,r)
    @assert (p.nx,p.ny)==(num(r,"X"),num(r,"Y"))
    h,v=Direct.marks(p)
    E=Direct.encoding(p,h,v)
    @assert (E.runs,E.links,E.F,E.orientation)==(num(r,"runs"),num(r,"links"),num(r,"F"),r["orientation"])
    h,v,E
end
function lower(p,h,v,r,folder;emit=nothing)
    a=only(table(joinpath(folder,"selection.csv")))
    @assert a["method"]==r["lower_method"]
    args=[num(a,k) for k in ("subdivisions","cap","budget","dimcap")]
    n=Certificates.selection(p,h,v,a["method"],args...;emit)
    @assert n==num(a,"lower")==num(r,"L")
    n
end
