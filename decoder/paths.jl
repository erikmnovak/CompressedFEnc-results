# Recover the actual paths before subdivision. At this scale every obstacle
# and path consists of unit lattice edges. Checking the lattice points is
# sufficient to exclude a crossing or overlap with a required edge.
function routes(X,Y,h,v;emit=nothing)
    H=DualGrid.merged!(copy(h)); V=DualGrid.merged!(copy(v))
    z=1+sum(Barriers.M.counts(V,H,X,Y))
    r=DualGrid.defects(X,Y,H,V,z)
    paths=DualRoutes.solve(X,Y,H,V,r.sinks,r.sources)
    starts=Set(DualRoutes.center.(r.sinks))
    ends=Set(DualRoutes.center.(r.sources))
    function hit(A,x,y)
        iseven(x) && return false
        c=(x+1)÷2
        DualGrid.has(A,c,y÷2) || (isodd(y) && DualGrid.has(A,c,(y+1)÷2))
    end
    for (i,p) in pairs(paths)
        @assert pop!(starts,first(p))==first(p) && pop!(ends,last(p))==last(p)
        x,y=first(p)
        j=0
        emit===nothing || emit(i,j,x,y)
        for (a,b) in Iterators.drop(p,1)
            @assert x>=a && y<=b
            while x!=a || y!=b
                if x>a; x-=1; else; y+=1; end
                @assert 1<=x<2X && 1<=y<2Y
                if (x,y)!=last(p)
                    @assert !(hit(H,x,y) || hit(V,y,x))
                end
                j+=1
                emit===nothing || emit(i,j,x,y)
            end
        end
        @assert j>=2
    end
    (;B=r.B,count=length(paths),U=r.B-length(paths))
end
