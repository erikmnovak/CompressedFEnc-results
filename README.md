# CompressedFEnc results

Data for Sections 7 through 9 of *CompressedFEnc for computing small finite encodings in multiparameter persistence*.

- [Kerber and Lam presentations, version 1](https://doi.org/10.3217/rxedk-qyq77) · [`.fenc` specification](https://github.com/erikmnovak/fenc-format)
- [Results for 1,254 inputs](results.csv) · [33 exclusions](excluded.csv) · [Release files](https://github.com/erikmnovak/CompressedFEnc-results/releases)
- [Decode the certificates and reproduce the planar timing procedure](decoder/)

## Find an encoding

Download the family archive and `evidence.tar.zst` from the same release. Extract both into one directory. For example, for Full Rips, size 2, instance 4, run

```sh
tar --zstd -xf full_rips.tar.zst
tar --zstd -xf evidence.tar.zst
cd data/full_rips/full_rips_size_2_instance_4.scc.minpres_0
```

Each `data/<family>/<original file name>/` contains `output.fenc` and `lower/`. The latter holds a sample, changes to a sample, or parameters for recovering it. The 224 inputs with an Above verdict have a `competitor/` directory with the assignment, identifications or construction record for the upper bound. The 41 inputs where a cover changes a reported verdict have a `cover/` directory with the original presentation and comparison. The cover data are in `lower/`.

## Read the tables

`results.csv` identifies each presentation by its family and original file name. Sections 7 and 8 define `I`, `F`, `L`, `U` and the four verdicts. Table 2 uses `read_ns + grid_ns`, `runs_links_ns` and `total_ns`. The fields ending in `_s` record the separate counting experiment. The four verdict columns are in increasing order of tolerance. In `excluded.csv` the relation and generator indices start at zero in file order.

## Delaunay experiments

[Section 9 data](decoder/delaunay.csv) give one row per Delaunay input. `F` is the original count. `contact` and `shared` count the labels after bringing constant regions together and after also allowing shared nonconstant diagrams, respectively. The three columns ending in `_s` give the times in seconds for this comparison. The columns ending in `_100` use the same `L` and `U` as `results.csv` at 100% tolerance.
