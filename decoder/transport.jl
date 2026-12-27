# For equal labels, transport one change of basis across each connected piece.
# A grid coordinate in a CSV starts at zero. Arrays here start at one.
const folder=joinpath(@__DIR__,"full_rips")
bits(s)=isempty(s) ? Word[] : parse.(Word,split(s,'|'))
function seeds(S,f,path)
    pts=Pt[]; own=Int[]; bases=Map[]; id=0
    rows=readlines(path)[2:end]
    if basename(path)=="assignment.csv"
        for line in rows
            a=split(line,',')
            k,i,x,y,u=parse.(Int,a[1:5])
            id==0 && (id=k)
            @assert id==k && i==length(pts)+1
            push!(pts,(x+1,y+1));push!(own,u);push!(bases,bits(a[6]))
        end
    else
        labels=Int[]
        for line in rows
            tag,i,u=split(line,',')
            @assert parse(Int,i)==length(labels)+1
            push!(labels,parse(Int,u))
        end
        for line in Iterators.drop(eachline(joinpath(folder,"seeds.csv")),1)
            a=split(line,',')
            a[1]==f || continue
            k,i,x,y,j=parse.(Int,a[2:6])
            id==0 && (id=k)
            @assert id==k && i==length(pts)+1
            push!(pts,(x+1,y+1));push!(own,labels[j])
            push!(bases,bits(a[7]))
        end
    end
    @assert id>0 && allunique(pts)
    id,pts,own,bases
end
function upper(S,f,path;emit=nothing)
    id,pts,own,bases=seeds(S,f,path)
    X,Y=size(S.R)
    # Each breakpoint starts a column interval and carries its piece number.
    piece=zeros(Int,X,Y)
    for line in Iterators.drop(eachline(joinpath(folder,"columns.csv")),1)
        k,x,y,i=parse.(Int,split(line,','))
        k==id || continue
        @assert 1<=i<=length(pts) && piece[x+1,y+1]==0
        piece[x+1,y+1]=i
    end
    for x=1:X, y=2:Y
        piece[x,y]==0 && (piece[x,y]=piece[x,y-1])
    end
    @assert minimum(piece)>0 && sort(unique(own))==1:maximum(own)
    T=Matrix{Map}(undef,X,Y)
    unit(a,b)=Word.(S.R[b...].v[S.R[a...].names])
    nbrs(x,y)=((x-1,y),(x+1,y),(x,y-1),(x,y+1))
    Q=copy(pts)
    for (i,a) in pairs(pts)
        @assert piece[a...]==i
        T[a...]=bases[i]
    end
    for a in Q, b in nbrs(a...)
        checkbounds(Bool,piece,b...) || continue
        piece[a...]==piece[b...] && !isassigned(T,b...) || continue
        T[b...]=mul(T[a...],a<b ? inversemap(unit(a,b)) : unit(b,a))
        push!(Q,b)
    end
    @assert length(Q)==X*Y
    labels=own[piece]; d=fill(-1,maximum(own)); arrows=Arcs()
    for x=1:X,y=1:Y
        a=(x,y);u=labels[a...];M=T[a...];n=S.M[a...]
        @assert length(M)==n && all(t->(t>>n)==0,M) && d[u] in (-1,n)
        d[u]=n
        from=inversemap(M)
        if emit!==nothing
            emit(x-1,y-1,u,M)
        end
        for b in ((x+1,y),(x,y+1))
            checkbounds(Bool,piece,b...) || continue
            v=labels[b...]
            B=mul(T[b...],mul(unit(a,b),from))
            if u==v
                @assert B==eye(n)
            else
                @assert get!(arrows,(u,v),B)==B
            end
        end
    end
    @assert minimum(d)>=0
    verify(d,arrows)
    (;labels,arrows,d,transports=T,piece)
end

# Check the six changes of basis in Section 7.6 in the file's generator bases.
function six(S,dir)
    proposals=Set{Tuple{Pt,Pt}}()
    for row in Iterators.drop(eachline(joinpath(dir,"proposals.csv")),1)
        _,x,y,a,b=parse.(Int,split(row,','))
        push!(proposals,((a,b),(x,y)))
    end
    for (a,b) in ((62,41),(63,49),(65,52),(67,52),(68,54),(69,57))
        x,y=a<=63 ? (83,35) : (90,39)
        @assert ((a,b),(x,y)) in proposals
        u=(a+1,b+1); v=(x+1,y+1)
        A=S.R[u...]; B=S.R[v...]
        src=a<=63 ? [29] : a==65 ? [34,35,37] : [34,37,38]
        dst=a<=63 ? [B.v[47]] : [B.v[46]⊻B.v[52],B.v[46],B.v[47]]
        a==65 && reverse!(dst,2,3)
        @assert length(A.names)==length(B.names)==length(src)
        M=mul(Word.(dst),inversemap(Word.(A.v[src])))
        for (i,j,L) in ((u,v,M),(v,u,inversemap(M)))
            for (U,V,F) in equations(S,i,j)
                @assert mul(Word.(V),mul(L,Word.(U)))==F
            end
        end
    end
    @assert length(proposals)==6
end

# An antichain is enough in the first case. In the second case check
# every omitted pair and every incompatibility in the chosen cover.
function sample(S,k,L,dir,emit=nothing;witness=nothing)
    if k=="width_recovery"
        A=Pt[]
        for g in groupD(S)
            h=matchorder(graph(S,g);extract=true)
            append!(A,g[h.anti])
        end
        @assert length(A)>=L
        resize!(A,L)
        @assert allunique(A)
        for i=1:L,j=i+1:L; @assert !may(S,A[i],A[j]); end
        if emit!==nothing; for (x,y) in A;emit(x-1,y-1);end;end
        return L
    end
    @assert k=="paircover"
    for flip in (false,true)
        A,B,H=anchors(S;flip)
        n,out=combine(S,A,B,H,2)
        n==L || continue
        @assert checkrips(S,A,B,H,out,2)==n
        X=[A;[B[j] for edge in out for j in edge if j!=0]]
        @assert allunique(X)
        if isfile(joinpath(dir,"proposals.csv"))
            @assert length(A)==269 && length(X)==271
            saved=Set(Tuple(parse.(Int,split(row,',')[1:2]).+1) for row in
                      Iterators.drop(eachline(joinpath(dir,"anchors.csv")),1))
            @assert Set(A)==saved && Set(X)==union(saved,[(84,36),(91,40)])
            six(S,dir)
        end
        if witness!==nothing
            for (i,(a,b)) in pairs(out)
                b==0 && continue
                for j in (a,b), (u,v) in H[j]
                    x,y=B[j]
                    witness(i,x-1,y-1,u-1,v-1)
                end
            end
        end
        if emit!==nothing; for (x,y) in X;emit(x-1,y-1);end;end
        return L
    end
    error("No cover recovered")
end
