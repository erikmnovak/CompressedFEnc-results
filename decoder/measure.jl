include("direct.jl")
# The clock includes the creation of the in-memory encoding. Serialization
# and comparison with the archived output are outside the clock.
function measure(path,ng,nr)
    start=time_ns()
    input=Direct.scan(path,nothing,ng,nr)
    parsed=time_ns()
    p=Direct.rankgrid(input...)
    ranked=time_ns()
    h,v=Direct.marks(p)
    E=Direct.encoding(p,h,v)
    done=time_ns()
    (;p,E,read_ns=parsed-start,grid_ns=ranked-parsed,runs_links_ns=done-ranked,total_ns=done-start)
end
function trial(raw,row)
    a=measure(joinpath(raw,row["file"]),parse(Int,row["generators"]),parse(Int,row["relations"]))
    @assert a.E.F==parse(Int,row["F"]) && a.E.orientation==row["orientation"]
    @assert a.E.links==parse(Int,row["links"]) && a.E.runs==parse(Int,row["runs"])
    @assert (a.p.nx+1)*(a.p.ny+1)==parse(Int,row["I"])
    a
end
