# Decode two selections from the heads of marked steps. Here the bit
# matrices have rows indexed by height, with the exterior omitted.
function maskselection(p,h,v,r,lo,emit=nothing;witness=nothing)
    X=p.nx; Y=p.ny
    east=falses(Y,X);north=falses(Y,X)
    for (i,l,t) in h; east[l:t-1,abs(i)].=true; end
    for (i,l,t) in v; north[abs(i),l:t-1].=true; end
    cube=r["family"]=="cube3"
    paired=cube && r["lower_method"]=="paircover"
    path=paired ? joinpath(@__DIR__,"samples","cube3.drop") :
          joinpath(lo,cube ? "witnesses.drop" : "samples.csv")
    omit=Set{Tuple{Int,Int}}()
    for line in Iterators.drop(eachline(path),Int(!cube))
        x,y=parse.(Int,split(line,',')[1:2])
        @assert !((x,y) in omit)
        push!(omit,(x,y))
    end
    if paired
        @assert r["file"]=="cube3_random_05000_3.scc_1"
        for row in Iterators.drop(eachline(joinpath(@__DIR__,"samples","cube3.csv")),1)
            i,x,y,d,u,z=parse.(Int,split(row,','))
            @assert pop!(omit,(x,y))==(x,y)
            if i>0 && witness!==nothing
                witness(i,x,y,u,z)
            end
        end
    end
    n=1
    emit===nothing || emit(0,0)
    for x=1:X
        chosen=false
        for y=1:Y
            north[y,x] && (chosen=false)
            east[y,x] && (cube ? !chosen : north[y,x]) || continue
            chosen=true
            if (x,y) in omit
                delete!(omit,(x,y))
            else
                n+=1
                emit===nothing || emit(x,y)
            end
        end
    end
    L=paired ? n-6 : n
    @assert isempty(omit) && L==num(r,"L")
    L
end
