# Sharp symmetric logarithmic Sobolev limit (Lean 4)

**Matias G. Delgadino, Rishabh Gvalani, Matthew Rosenzweig**

Lean 4 formalization of the sharp large-`N` limit of the symmetric logarithmic Sobolev
constant of mean-field Gibbs measures on the flat torus: `r_N^sym → r_*`, together with the
equilibrium structure and the finite-`N` inequality when `r_* > 0`.

The result is Theorem 1.1 of the authors' manuscript *Mean-field limit of the log Sobolev
constant* (in revision; arXiv version to follow).

- **Statement to audit:** [Challenge.lean](Challenge.lean) (Mathlib only).
- **Statement definitions inside the library:** [SharpSymmetricLSI/StatementDefs.lean](SharpSymmetricLSI/StatementDefs.lean).
- **Proof:** [Solution.lean](Solution.lean), re-exporting
  [SharpSymmetricLSI/Statements/R01_Theorem_1_1.lean](SharpSymmetricLSI/Statements/R01_Theorem_1_1.lean).
- **Comparator configuration:** [comparator.json](comparator.json).
- **Metadata, scope and fidelity notes:** [formalization.yaml](formalization.yaml).

## Building

Lean `v4.35.0-rc3`, Mathlib `ec6a61cec0d8f9fda04453e9bb5761a79aa43a70`.

```sh
lake exe cache get
lake build
```

To check the three theorems against `Challenge.lean` with Comparator (Linux, needs `bwrap`):

```sh
lake comparator --config comparator.json
```

## Provenance

This repository is the symmetric development (`SharpSymmetricLSI`) of the authors' sharp
mean-field LSI project, restricted to the import closure of its root module and converted
to Lean's module system. Vendored third-party developments keep their licences and notices
under `SharpSymmetricLSI/Vendor/`.

## Licence

Apache-2.0; see [LICENSE](LICENSE).
