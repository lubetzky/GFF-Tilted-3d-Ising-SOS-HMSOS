# GFF for 3D Ising interfaces in three moves of Tetris: Lean formalization

This repository contains a Lean 4 formalization, built on Mathlib, of the main results of

> Benoît Laslier and Eyal Lubetzky, *GFF for 3D Ising interfaces in three moves of Tetris*, 2026, [arXiv:2611.16943](https://arxiv.org/abs/2611.16943).

The version of the paper that the formalization follows, arXiv v2, is in [`doc/tilted_interfaces.pdf`](doc/tilted_interfaces.pdf). Comments in the Lean sources cite it by number and LaTeX label, for example Theorem 5.1 [`thm:coefficient-rg`].

## What is formalized

The headline theorems are in [`TiltedIsing/Impl/V2/MainTheorems.lean`](TiltedIsing/Impl/V2/MainTheorems.lean).

- **Theorem 1** of the paper (`thm:gff-limits`, GFF scaling limits of the height function on tilted tori for the $(2+1)$-dimensional HMSOS and SOS models, the 3D Ising interface model and the 3D Ising model):

  ```lean
  theorem gffLimitsV2_2_of_GMT17Proposition10Input
      (h12 : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input) : GffLimitsV2_2
  ```

- **Theorem 2** of the paper (`thm:rg-typical`, the GFF limit for interacting dimers):

  ```lean
  theorem rgTypicalV2_2_of_GMT17Proposition10Input
      (h12 : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input) : RgTypicalV2_2
  ```

- **Theorem 5.1** of the paper (`thm:coefficient-rg`), together with Corollary 5.57 (`cor:height-covariance-limit`):

  ```lean
  theorem coefficientRgTheoremV2_2_of_GMT17Proposition10Input
      (h12 : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input) :
      CoefficientRgTheoremV2_2
  ```

- The identification of the standard local Sobolev space $H^{-s}_{\mathrm{loc}}(\mathbb{R}^2)$, defined from Mathlib's distributions and Bessel-potential spaces, with the window-coordinate space used in the proofs, for every $s \gt 0$:

  ```lean
  theorem sobolevPackageV2_2 : SobolevPackageV2_2
  ```

The statements `GffLimitsV2_2`, `RgTypicalV2_2` and `CoefficientRgTheoremV2_2` are defined in [`TiltedIsing/Impl/V2/HsLoc.lean`](TiltedIsing/Impl/V2/HsLoc.lean). The GFF limits are stated in both topologies: in the window-coordinate space and in the standard $H^{-s}_{\mathrm{loc}}$. The models and laws are defined under [`TiltedIsing/Frozen`](TiltedIsing/Frozen).

There are no deviations from the paper and no errata.

## Proof status

The four theorems are proved without `sorry` and use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. Theorems 1, 2 and 5.1 take one explicit hypothesis: Proposition 10, (6.77)–(6.78), of

> A. Giuliani, V. Mastropietro and F. L. Toninelli, *Height fluctuations in interacting dimers*, Ann. Inst. H. Poincaré Probab. Statist. 53 (2017), [arXiv:1406.7710](https://arxiv.org/abs/1406.7710).

It is stated, on the objects of that paper, as `GMT17Proposition10Input` in [`TiltedIsing/External/GMT17Proposition10.lean`](TiltedIsing/External/GMT17Proposition10.lean). This is the hypothesis described in the Formalization subsection of the paper. `sobolevPackageV2_2` is unconditional.

## Building

The toolchain is pinned in `lean-toolchain` (`leanprover/lean4:v4.35.0`), and Mathlib is pinned in `lake-manifest.json` (tag `v4.35.0`). With [elan](https://github.com/leanprover/elan) installed, run from the repository root:

```sh
lake exe cache get
lake build
```

On an Apple M5 Max (18 cores, 64 GB of memory), `lake build` in a clean checkout, after `lake exe cache get`, builds the 20,573 project modules in about 2.5 hours of wall-clock time (8,808 s; 71,717 s of user CPU time), with a peak resident memory of 8.2 GB for a single process.

To check the axioms of the four theorems, run, after the build:

```sh
lake env lean scripts/AxiomAudit.lean
```

Each theorem prints `[propext, Classical.choice, Quot.sound]`.

## Layout

- `TiltedIsing/Frozen`: definitions of the models, laws and limit notions in the statements.
- `TiltedIsing/External`: statements of results from the literature that the proofs use. All of them are proved in `TiltedIsing/Impl` except `GMT17Proposition10Input`, the external hypothesis.
- `TiltedIsing/Impl`: the proofs.
- `scripts/AxiomAudit.lean`: the axiom audit.
- `doc/tilted_interfaces.pdf`: the paper.
- `ThirdParty`: licenses of ported code.

Module names describe their content. Many declaration names were kept from development and contain tokens such as `packet8` or `p180`; these tokens carry no mathematical meaning.

## License

The Lean code is released under the Apache License 2.0; see [`LICENSE`](LICENSE). Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky.

Some files are ported, with modifications, from Apache-2.0 projects; each keeps its upstream copyright notice, and the licenses are in [`ThirdParty`](ThirdParty):

- [hoermander-rothschild-stein](https://github.com/amelieloher/hoermander-rothschild-stein) (Scott Armstrong and Amélie Loher);
- [TauCeti](https://github.com/TauCetiProject/TauCeti) (the Tau Ceti contributors);
- [lean4-ergodic-theory](https://github.com/marcmorningstar/lean4-ergodic-theory) (the lean4-ergodic-theory authors);
- [invitation-to-qseries-lean](https://github.com/xiangyazi24/invitation-to-qseries-lean) (Xiang Huang; formalized by Formally Correct), a formalization of H.-C. Chan, *An Invitation to q-Series* (2011), used for the Jacobi triple product.

The paper in `doc/` is not covered by the Apache License; its copyright remains with the authors.

## Citation

```bibtex
@misc{LaslierLubetzky26,
  author = {Laslier, Beno{\^\i}t and Lubetzky, Eyal},
  title  = {{GFF} for {3D} {I}sing interfaces in three moves of {T}etris},
  year   = {2026},
  eprint = {2611.16943},
  archivePrefix = {arXiv},
}
```
