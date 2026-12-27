# Reading a certificate

Use Julia 1.12.1 and its standard libraries. Run the commands from the repository root after extracting the [release](https://github.com/erikmnovak/CompressedFEnc-results/releases) archives for the family and for the evidence. The first argument is the exact `file` in [results.csv](../results.csv).

```sh
julia --startup-file=no decoder/decode.jl full_rips_size_2_instance_4.scc.minpres_0 \
    --sample grades.csv --groups groups.csv --positions positions.csv
```

For this input CompressedFEnc uses 296 labels. The sample has 271 grades. The six proposed equalities form one group, giving a lower bound of 270. The competing encoding uses 273 labels. The decoder checks the identifications at all 7,800 positions and the maps on all 15,410 unit steps.

By default the decoder reads the ranked presentation in `output.fenc`, recomputes both orientations and checks the chosen orientation, run and link counts, label count and each stored contraction. To start from the original presentation instead, pass `--raw FILE`. Use `--data DIR` if the extracted `data/` folder is in another directory. Give the directory containing `data/`. Use `--only lower` or `--only upper` to select one bound.

## Exporting the evidence

The decoder checks the counts without writing files unless an export is requested. Choose a new file for each export. The largest samples contain millions of grades. Grid coordinates start at zero, including the exterior ranks.

| Option | Columns | Contents |
| --- | --- | --- |
| `--sample` | `x,y` | Grades selected for the lower bound. |
| `--groups` | `group,x,y,u,v` | One proposal to give the same label to two grades per row. A common group number identifies proposals covered together. The file has only a header for an antichain. |
| `--positions` | `x,y,label,columns` | Label and isomorphism from the space at the grade to the label space for a Rips competitor. |
| `--paths` | `path,step,x,y` | Successive vertices of each path for a `dual_grid` competitor. Steps start at zero. |

For a lower bound, use the sample and groups with the separation and incompatibility tests in Section 7. The decoder reconstructs the selections and checks agreement with the recorded bound. The extent of the additional checks depends on the record. For example, it checks the omitted pairs and the six individual changes of basis for the Full Rips example. For samples recorded as changes to a set of grades, it checks the changes and group membership. The counts alone do not certify every exclusion.

For Rips, each row of [columns.csv](full_rips/columns.csv) starts an interval in column `x` at height `y`. The interval ends just before the next breakpoint or at the top of the column. The piece number is `vertex`. The assignment supplies one basis per piece. For records with `partition.csv`, [seeds.csv](full_rips/seeds.csv) supplies the representatives and bases. The decoder transports each basis through the piece. In the export, labels start at one. At each position eliminate relations using their largest generator index as pivot, then take the surviving generators in file order. Each matrix column is a decimal integer whose bit `i-1` is the coefficient of basis vector `i` over the field of two elements. A vertical bar separates columns. The zero space has an empty field.

For example, after extracting the S2 and evidence archives, run

```sh
julia --startup-file=no decoder/decode.jl S2_density_05000_1.scc_1 --only upper --paths paths.csv
```

The center of the cell with upper right corner `(i,j)` is `(2i-1,2j-1)` in the export. The paths precede the refinement in Section 7. The decoder checks endpoints, directions and interiors. The upper bound in [results.csv](../results.csv) is `B - routes`, here 244,776 − 272 = 244,504. The older `F` and `U` fields in `routes.csv` describe a separate run.

## Checking exclusions

Run [check.jl](check.jl) on the exported grades and groups to apply the counting lemma. For the Full Rips example, run

```sh
julia --startup-file=no decoder/check.jl full_rips_size_2_instance_4.scc.minpres_0 --cover grades.csv groups.csv
```

This checks all 36,579 omitted pairs and all 15 pairs of proposals in the group. It stops on any unproved exclusion. An exhaustive check uses at least quadratic time in the number of grades. On a large sample, check individual exclusions by giving the coordinates of one omitted pair or of two proposals from a common group. For example, the following checks the first two proposals together.

```sh
julia --startup-file=no decoder/check.jl full_rips_size_2_instance_4.scc.minpres_0 83 35 62 41 83 35 63 49
```

The check reads the original ranked diagram from `output.fenc`. Set `COMPRESSEDFENC_DATA` to the directory containing `data/` if working elsewhere. A signed pivot and its inclusive interval identify a cut in Section 7.7. The absolute value gives the rank of the head. The sign distinguishes a new generator from a relation with an old pivot.

When cuts, dimensions and ranks do not decide the test, the checker tries isomorphisms over the field of two elements. A generator born at a grade and transported across an identification must agree with the original generator at the join of that grade and the destination. The checker solves these linear conditions on each column, keeps independent columns and tests the resulting maps and their inverses. Two images of a generator must agree wherever both are defined, so disagreement at a join discards the choice. Exhausting all choices proves exclusion. This last search can take exponential time. A surviving choice is reported as `No exclusion found.`

## Planar timing

Start Julia with one thread each for Julia and BLAS. From the repository root, pass the directory of the original presentations to [trial](measure.jl).

```julia
include("decoder/decode.jl")
r = only(filter(t -> t["file"] == "full_rips_size_2_instance_4.scc.minpres_0", Decode.index()))
a = Decode.trial("presentations", r)
(a.read_ns, a.grid_ns, a.runs_links_ns, a.total_ns)
```

As in Section 8, first run both orientations to compile the routines. The clock stops after construction of the implicit encoding. Serialization and certificate searches take place outside the measurement.
