module Decode
include("measure.jl")
include("certificates.jl")
include("reader.jl")
include("binary.jl")
include("rows.jl")
include("assignment.jl")
include("pieces.jl")
include("rips.jl")
include("delaunay.jl")
include("multi.jl")
include("multiread.jl")
include("changes.jl")
include("masks.jl")

function torus(r,p,emit)
    file=joinpath(@__DIR__,"samples",r["file"]*".csv")
    points=Set{Tuple{Int,Int}}()
    for row in Iterators.drop(eachline(file),1)
        x,y=parse.(Int,split(row,','))
        @assert 0<=x<=p.nx && 0<=y<=p.ny && !((x,y) in points)
        push!(points,(x,y))
        emit===nothing || emit(x,y)
    end
    @assert length(points)==num(r,"L")
    length(points)
end

# The lower record describes a sample and, when needed, groups of proposals.
# Decoding these objects and proving their separation are distinct operations.
function selection(r,p,h,v,lo,S,emit,witness)
    k=r["lower_method"]; f=r["family"]
    if isfile(joinpath(lo,"selection.csv"))
        return lower(p,h,v,r,lo;emit)
    elseif f=="multi_cover"
        return multicover(p,r,lo,emit;witness)
    elseif (f=="random" && k=="separations") || (f=="cube3" && k in ("cube5","paircover"))
        return maskselection(p,h,v,r,lo,emit;witness)
    elseif f=="torus" && k=="width_recovery"
        return torus(r,p,emit)
    elseif k in ("width_recovery","paircover")
        return Rips.sample(S,k,num(r,"L"),lo,emit;witness)
    elseif k in ("larger_width","tenth","separations","filtered_pairs","marked_grades","refined_covers")
        return changed(p,h,v,r,lo,emit;witness)
    end
    error("Unknown lower record $k")
end

function competitor(r,p,h,v,folder,S,paths,positions)
    k=r["competitor_method"]; f=r["file"]
    if k=="-"
        return num(r,"F")
    elseif k=="dual_grid"
        a=only(table(joinpath(folder,"routes.csv")))
        c=Certificates.routes(p.nx,p.ny,h,v;emit=paths)
        @assert a["file"]==f && (c.B,c.count)==(num(a,"B"),num(a,"routes"))
        println("Required cuts give B = ",c.B,". Recovered ",c.count," paths.")
        return c.U
    elseif k in ("rips","function")
        path=joinpath(folder,"assignment.csv")
        isfile(path) || (path=joinpath(folder,"partition.csv"))
        U=Rips.upper(S,f,path;emit=positions)
        println("Checked ",length(U.labels)," positions and ",
                p.nx*(p.ny+1)+p.ny*(p.nx+1)," unit steps.")
        return length(U.d)
    elseif k=="delaunay"
        return Delaunay.check(p,h,v,folder,f)
    elseif k=="rows"
        a=only(table(joinpath(folder,"assignment.csv")))
        @assert a["file"]==f
        return Assignment.check(p,a)
    elseif isfile(joinpath(folder,"identifications.spec"))
        return Pieces.check(p,folder)
    end
    Rows.check(p,joinpath(folder,"identifications.csv"))
end

const headers=Dict("sample"=>"x,y","groups"=>"group,x,y,u,v",
                   "paths"=>"path,step,x,y","positions"=>"x,y,label,columns")
function recover(root,r,raw,which,io)
    lo=joinpath(root,r["lower"])
    up=joinpath(root,r["competitor"])
    p,h,v=loadgrid(root,r,raw)
    println(r["file"],"   I = ",num(r,"I"),"   F = ",num(r,"F"),"   ",r["orientation"])
    S=if (which!="upper" && r["lower_method"] in ("paircover","width_recovery") &&
            r["family"] in ("full_rips","function_rips","off")) ||
            (which!="lower" && r["competitor_method"] in ("rips","function"))
        Rips.structure(p)
    else
        nothing
    end
    if which!="upper"
        grades=Ref(0)
        sample=haskey(io,"sample") ? (x,y)->begin
            @assert 0<=x<=p.nx && 0<=y<=p.ny
            grades[]+=1
            println(io["sample"],x,",",y)
        end : nothing
        groups=haskey(io,"groups") ? (i,x,y,u,v)->println(io["groups"],i,",",x,",",y,",",u,",",v) : nothing
        L=selection(r,p,h,v,lo,S,sample,groups)
        @assert L==num(r,"L")
        if sample!==nothing
            @assert grades[]>=L
            println("Recovered ",grades[]," sample grades.")
        end
        println("Lower record   ",r["lower_method"],"   L = ",L)
    end
    if which!="lower"
        paths=haskey(io,"paths") ? (i,j,x,y)->println(io["paths"],i,",",j,",",x,",",y) : nothing
        positions=haskey(io,"positions") ? (x,y,u,M)->println(io["positions"],x,",",y,",",u,",",join(M,"|")) : nothing
        U=competitor(r,p,h,v,up,S,paths,positions)
        @assert U==num(r,"U")
        println("Upper bound    ",isempty(r["competitor"]) ? "output" : r["competitor_method"],"   U = ",U)
    end
end

const usage="""julia decoder/decode.jl FILE [--data DIR] [--raw PRESENTATION] [--only lower|upper]
        [--sample CSV] [--groups CSV] [--paths CSV] [--positions CSV]"""
function main(args)
    if isempty(args) || args==["--help"]
        println(usage)
        return
    end
    isodd(length(args)) || error(usage)
    r=only(filter(a->a["file"]==args[1],index()))
    opts=Dict{String,String}()
    for i=2:2:length(args)
        startswith(args[i],"--") || error(usage)
        k=args[i][3:end]
        (haskey(headers,k) || k in ("data","raw","only")) && !haskey(opts,k) || error(usage)
        opts[k]=args[i+1]
    end
    which=get(opts,"only","both")
    which in ("both","lower","upper") || error(usage)
    root=abspath(get(opts,"data",joinpath(@__DIR__,"..")))
    paths=Dict(k=>abspath(opts[k]) for k in keys(headers) if haskey(opts,k))
    allunique(values(paths)) || error("Use distinct destinations")
    for (k,p) in paths
        !ispath(p) && !islink(p) || error("Destination exists: $p")
        which=="upper" && k in ("sample","groups") && error(usage)
        which=="lower" && k in ("paths","positions") && error(usage)
        k=="paths" && r["competitor_method"]!="dual_grid" && error("This record has no dual paths")
        k=="positions" && !(r["competitor_method"] in ("rips","function")) &&
            error("Position export requires a Rips competitor")
    end
    # Publish each export only after the reconstruction succeeds.
    temp=Dict{String,String}(); streams=Dict{String,IO}()
    try
        for (k,path) in paths
            temp[k],streams[k]=mktemp(dirname(path))
            println(streams[k],headers[k])
        end
        recover(root,r,get(opts,"raw",nothing),which,streams)
        foreach(close,values(streams))
        for (k,path) in paths
            mv(temp[k],path)
        end
    finally
        foreach(close,values(streams))
        for f in values(temp)
            isfile(f) && rm(f)
        end
    end
end
end

if abspath(PROGRAM_FILE)==@__FILE__
    Decode.main(ARGS)
end
