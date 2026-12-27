# Recreate a selection stored as changes to the column prefix selection,
# or as a complete list of ranks. Check the set operations and the count.
# Checking geometric exclusions for these records is a separate step.
function changed(p,h,v,r,lo,emit=nothing;witness=nothing)
    k=r["lower_method"]
    source=if k in ("marked_grades","separations","filtered_pairs")
        k=="marked_grades" ? "antichains.csv" : "samples.csv"
    else
        "witnesses.csv"
    end
    name=k=="marked_grades" ? "widths.csv" : source=="samples.csv" ? "certificates.csv" : "bounds.csv"
    info=only(table(joinpath(lo,name)))
    @assert info["file"]==r["file"]
    full=k=="refined_covers" || (k=="larger_width" && info["method"]!="columns")
    Pt=Tuple{Int,Int}
    added=Set{Pt}(); removed=Set{Pt}()
    function applychanges(path)
        for row in Iterators.drop(eachline(path),1)
            z=parse.(Int,split(row,','))
            @assert length(z) in (3,4) && z[3]>=0
            a=(z[1],z[2]); change=length(z)==4 ? z[4] : 1
            @assert abs(change)==1
            plus,minus=change==1 ? (added,removed) : (removed,added)
            @assert !(a in plus)
            a in minus ? delete!(minus,a) : push!(plus,a)
        end
    end
    applychanges(joinpath(lo,source))
    extra=joinpath(lo,"extensions.csv")
    isfile(extra) && applychanges(extra)
    groups=joinpath(lo,"groups.csv")
    fresh=Dict{Pt,Int}(); anchors=Set{Pt}(); ids=Set{Int}()
    if isfile(groups)
        for row in Iterators.drop(eachline(groups),1)
            i,x,y,d,u,z,e=parse.(Int,split(row,','))
            @assert d==e && get!(fresh,(x,y),i)==i
            push!(ids,i);push!(anchors,(u,z))
            witness===nothing || witness(i,x,y,u,z)
        end
        @assert length(ids)==num(info,"groups")
        @assert isdisjoint(keys(fresh),anchors) && isdisjoint(keys(fresh),added)
    end
    count=0
    function send(x,y)
        @assert 0<=x<=p.nx && 0<=y<=p.ny
        count+=1
        emit===nothing || emit(x,y)
    end
    function base(x,y)
        a=(x,y)
        if a in removed
            delete!(removed,a)
        else
            @assert !(a in added) && !haskey(fresh,a)
            delete!(anchors,a)
            send(x,y)
        end
    end
    if !full
        B=Certificates.Barriers
        V=first(B.M.assigned!(copy(h),p.nx,p.ny))
        H=first(B.M.assigned!(copy(v),p.ny,p.nx))
        @assert B.sweep(p.nx,p.ny,H,V;emit=base).runs==num(info,"base")
    end
    @assert isempty(removed)
    for a in sort!(collect(added))
        delete!(anchors,a)
        send(a...)
    end
    @assert isempty(anchors)
    for a in sort!(collect(keys(fresh)))
        send(a...)
    end
    L=count-length(ids)
    @assert L==num(r,"L")
    L
end
