# CompressedFEnc results

Data for Sections 7 and 8 of *CompressedFEnc for computing small finite encodings in multiparameter persistence*.

- [Kerber and Lam presentations, version 1](https://doi.org/10.3217/rxedk-qyq77) · [`.fenc` specification](https://github.com/erikmnovak/fenc-format)
- [Results for 1,254 inputs](results.csv) · [33 exclusions](excluded.csv) · [Release files](https://github.com/erikmnovak/CompressedFEnc-results/releases) · [SHA-256 digests](SHA256SUMS)

## Find an encoding

Download the family archive and `evidence.tar.zst` from the same release. Extract both into one directory. For example, for Full Rips, size 2, instance 4, run

```sh
tar --zstd -xf full_rips.tar.zst
tar --zstd -xf evidence.tar.zst
cd data/full_rips/full_rips_size_2_instance_4.scc.minpres_0
```

Each `data/<family>/<original file name>/` contains `output.fenc` and `lower/`. The latter holds a sample, changes to a sample, or parameters for recovering it. The 224 inputs with an Above verdict have a `competitor/` directory with the assignment, identifications or construction record for the upper bound. The 41 inputs where a cover changes a reported verdict have a `cover/` directory with the original presentation and comparison. The cover data are in `lower/`.

## Check the records

From the directory with the downloaded archives and `SHA256SUMS`, run `sha256sum --check --ignore-missing SHA256SUMS`. After extracting the evidence, run `sha256sum --check data/SHA256SUMS` from the extraction directory.

`results.csv` uses the original name and SHA-256 digest as the input identifier. Sections 7 and 8 define `I`, `F`, `L`, `U` and the four verdicts. Table 2 uses `read_ns + grid_ns`, `runs_links_ns` and `total_ns`. The fields ending in `_s` record the separate counting experiment. The four verdict columns are in increasing order of tolerance. In `excluded.csv` the relation and generator indices start at zero in file order.
