function multicover(p,r,lo,emit=nothing;witness=nothing)
    method=r["lower_method"]
    L=num(r,"L")
    a=if method=="paircover"
        path=joinpath(lo,"refined.csv")
        isfile(path) ? only(filter(b->num(b,"bound")==L,table(path))) :
                       only(table(joinpath(lo,"primary.csv")))
    else
        only(table(joinpath(lo,"bounds.csv")))
    end
    @assert a["file"]==r["file"]
    Multi.recover(p,method,a,L,emit;witness)
end
