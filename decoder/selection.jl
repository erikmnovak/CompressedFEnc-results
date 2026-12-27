# Decode the 11 methods recorded in lower/selection.csv. All emitted ranks
# start at zero. When there is no callback the large sweeps just count.
function selection(p,h,v,k,n,cap,budget,dimcap;emit=nothing)
    X,Y=p.nx,p.ny
    swap=Bands.swap
    if k=="T"
        V=first(Barriers.M.assigned!(copy(h),X,Y))
        H=first(Barriers.M.assigned!(copy(v),Y,X))
        a=Barriers.sweep(X,Y,H,V).runs
        b=Barriers.sweep(Y,X,V,H).runs
        emit===nothing && return max(a,b)
        return a>=b ? Barriers.sweep(X,Y,H,V;emit).runs :
                      Barriers.sweep(Y,X,V,H;emit=swap(emit)).runs
    end
    points=emit===nothing ? nothing : Bands.Sink(emit)
    k=="stair" && return Stair.solve(X,Y,h,v;points)
    if k in ("R","bands","blocks")
        H=Coverage.positive(h); V=Coverage.positive(v)
        k=="bands" && return Bands.solve(X,Y,H,V,n,emit)
        k=="blocks" && return OneBlocks.pack(X,Y,H,V,n,[1,5,16,32,64];out=emit)
        a=Coverage.chaincount(X,Y,H,V)
        b=Coverage.chaincount(Y,X,V,H)
        emit===nothing && return max(a,b)
        return a>=b ? Coverage.chaincount(X,Y,H,V;emit) :
                      Coverage.chaincount(Y,X,V,H;emit=swap(emit))
    end
    b=Dict("vectors"=>5,"grid"=>12,"extend"=>200,"wide"=>80,"focus"=>160,"large"=>90)[k]
    hk,hi=Sweep.cuts(p,false;budget=b);vk,vi=Sweep.cuts(p,true;budget=b)
    H=append!(hk,hi);V=append!(vk,vi)
    k=="vectors" && return Fast.solve(X,Y,h,v,Sweep.tree(H),Sweep.tree(V,true);points)
    a=Coverage.Edge.(h);v1=Coverage.Edge.(v)
    # The zero grade is counted separately in both algorithms.
    record=emit===nothing ? nothing : NTuple{3,Int32}[]
    result=k=="large" ? Refine.one(X,Y,a,v1,H,V;cap,budget,dimcap,record) :
                        Separate.one(X,Y,a,v1,H,V;cap,budget,record)
    if emit!==nothing
        emit(0,0)
        for (x,y,_) in record;emit(Int(x),Int(y));end
        @assert 1+length(record)==result.lower
    end
    result.lower
end
