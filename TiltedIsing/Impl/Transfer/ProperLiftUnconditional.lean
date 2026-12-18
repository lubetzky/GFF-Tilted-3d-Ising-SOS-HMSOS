-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LiftSublinearGrowth
public import TiltedIsing.Impl.Ergodic.BoundedBirkhoffInputHolds

/-!
# Unconditional proper-lift statements

The frozen bounded-Birkhoff input has an internal proof. These declarations specialize the
conditional versions in `LiftSublinearGrowth.lean` with that proof, so their statements retain
only the source's stationary ergodic law and its positive orientation densities.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Dimers
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris

/-- Unconditional form of the sublinear-growth node, using the internal discharge of the Birkhoff input. -/
theorem positive_density_proper_lift_sublinear_growth_unconditional :
    ∀ L : StationaryErgodicLozengeLaw,
      ∀ᵐ M ∂L.measure,
        LiftHasSublinearRemainder (diagonalLiftHeight M)
          (lozengeOrientationDensity L 0) (lozengeOrientationDensity L 1) := by
  intro L
  exact positive_density_proper_lift_sublinear_growth L boundedBirkhoffInput_holds

/-- Unconditional form of the fibers-height node, using the internal discharge of the Birkhoff input. -/
theorem positive_density_proper_lift_fibers_height_unconditional :
    ∀ L : StationaryErgodicLozengeLaw,
      ∀ᵐ M ∂L.measure,
        (∀ i : Fin 3, HasFiberEnds i (matchingSurface M)) ∧
        (∀ i c, ∃ h : ℤ, ∀ z : ℤ,
          fiber i (matchingSurface M) c z = decide (z < h)) ∧
        IsGraphConfiguration (matchingSurface M) ∧
        (∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℤ × ℤ,
          |(TiltedIsing.columnHeight (matchingSurface M) z : ℝ)| ≤
            K * (1 + max |(z.1 : ℝ)| |(z.2 : ℝ)|)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 1 ≤ R₀ ∧
          ∀ R : ℝ, R₀ ≤ R → ∀ z : ℤ × ℤ,
            max |(z.1 : ℝ)| |(z.2 : ℝ)| ≤ R →
              |physicalReferencePlaneDeviation (lozengeOrientationDensity L)
                (TiltedIsing.columnHeight (matchingSurface M)) z| ≤ ε * R) := by
  intro L
  exact positive_density_proper_lift_fibers_height L boundedBirkhoffInput_holds

/-- Unconditional form of the finite-patch node, using the internal discharge of the Birkhoff input. -/
theorem positive_density_proper_lift_finite_patch_unconditional :
    ∀ L : StationaryErgodicLozengeLaw,
      ∀ᵐ M ∂L.measure,
        ∃ hgraphM : IsGraphConfiguration (matchingSurface M),
          ∀ F : Finset (ℤ × ℤ), ∀ root : HexCoord,
            M.val (blackVertex root) = 2 →
              ∃ W : Finset HexCoord,
                root ∈ W ∧
                (∀ z ∈ F,
                  Classical.choose (horizontalFace_diagonalAnchor M hgraphM z) ∈ W) ∧
                (∀ z ∈ F, DiagonalPatchConnectedWithin W root
                  (Classical.choose (horizontalFace_diagonalAnchor M hgraphM z))) ∧
                (∀ N : Dimers.PlaneHoneycombMatching,
                  liftedDiagonalPatchAgreement M N W →
                    ∀ z ∈ F,
                      TiltedIsing.columnHeight (matchingSurface N) z =
                        TiltedIsing.columnHeight (matchingSurface M) z) := by
  intro L
  exact positive_density_proper_lift_finite_patch L boundedBirkhoffInput_holds

/-- Unconditional form of the positive-density proper-lift lemma. -/
theorem positive_density_proper_lift_unconditional :
    ∀ L : StationaryErgodicLozengeLaw,
      ∀ᵐ M ∂L.measure,
        LiftHasSublinearRemainder (diagonalLiftHeight M)
          (lozengeOrientationDensity L 0) (lozengeOrientationDensity L 1) ∧
        ((∀ i : Fin 3, HasFiberEnds i (matchingSurface M)) ∧
          (∀ i c, ∃ h : ℤ, ∀ z : ℤ,
            fiber i (matchingSurface M) c z = decide (z < h)) ∧
          IsGraphConfiguration (matchingSurface M) ∧
          (∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℤ × ℤ,
            |(TiltedIsing.columnHeight (matchingSurface M) z : ℝ)| ≤
              K * (1 + max |(z.1 : ℝ)| |(z.2 : ℝ)|)) ∧
          (∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 1 ≤ R₀ ∧
            ∀ R : ℝ, R₀ ≤ R → ∀ z : ℤ × ℤ,
              max |(z.1 : ℝ)| |(z.2 : ℝ)| ≤ R →
                |physicalReferencePlaneDeviation (lozengeOrientationDensity L)
                  (TiltedIsing.columnHeight (matchingSurface M)) z| ≤ ε * R)) ∧
        (∃ hgraphM : IsGraphConfiguration (matchingSurface M),
          ∀ F : Finset (ℤ × ℤ), ∀ root : HexCoord,
            M.val (blackVertex root) = 2 →
              ∃ W : Finset HexCoord,
                root ∈ W ∧
                (∀ z ∈ F,
                  Classical.choose (horizontalFace_diagonalAnchor M hgraphM z) ∈ W) ∧
                (∀ z ∈ F, DiagonalPatchConnectedWithin W root
                  (Classical.choose (horizontalFace_diagonalAnchor M hgraphM z))) ∧
                (∀ N : Dimers.PlaneHoneycombMatching,
                  liftedDiagonalPatchAgreement M N W →
                    ∀ z ∈ F,
                      TiltedIsing.columnHeight (matchingSurface N) z =
                        TiltedIsing.columnHeight (matchingSurface M) z)) := by
  intro L
  exact positive_density_proper_lift L boundedBirkhoffInput_holds

/-! ### Statements

`positive_density_proper_lift_sublinear_growth_unconditional` — exact statement:

```lean
theorem positive_density_proper_lift_sublinear_growth_unconditional
    : ∀ L : StationaryErgodicLozengeLaw,
      ∀ᵐ M ∂L.measure,
        LiftHasSublinearRemainder (diagonalLiftHeight M)
          (lozengeOrientationDensity L 0) (lozengeOrientationDensity L 1)
```

- Law with stationary ergodicity and positive orientation densities: `L`.
- Almost-sure matching: `∀ᵐ M ∂L.measure`.
- Sublinear-growth conclusion: `LiftHasSublinearRemainder ...`.
- Source: the proof of Lemma 6.5 [`lem:positive-density-proper-lift`].

`positive_density_proper_lift_fibers_height_unconditional` — exact statement:

```lean
theorem positive_density_proper_lift_fibers_height_unconditional :
    ∀ L : StationaryErgodicLozengeLaw,
      ∀ᵐ M ∂L.measure,
        (∀ i : Fin 3, HasFiberEnds i (matchingSurface M)) ∧
        (∀ i c, ∃ h : ℤ, ∀ z : ℤ,
          fiber i (matchingSurface M) c z = decide (z < h)) ∧
        IsGraphConfiguration (matchingSurface M) ∧
        (∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℤ × ℤ,
          |(TiltedIsing.columnHeight (matchingSurface M) z : ℝ)| ≤
            K * (1 + max |(z.1 : ℝ)| |(z.2 : ℝ)|)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 1 ≤ R₀ ∧
          ∀ R : ℝ, R₀ ≤ R → ∀ z : ℤ × ℤ,
            max |(z.1 : ℝ)| |(z.2 : ℝ)| ≤ R →
              |physicalReferencePlaneDeviation (lozengeOrientationDensity L)
                (TiltedIsing.columnHeight (matchingSurface M)) z| ≤ ε * R)
```

- Law, including its positive densities: `L`.
- Almost-sure matching: `∀ᵐ M ∂L.measure`.
- Both ends on every coordinate fiber: `∀ i, HasFiberEnds i ...`.
- Unique transition on every coordinate fiber: `∀ i c, ∃ h, ∀ z, ...`.
- The matching surface is a graph: `IsGraphConfiguration ...`.
- Linear growth of the physical column height: the existential `K` bound.
- Uniform reference-plane approximation on large balls: the final `∀ ε, ∃ R₀, ∀ R, ∀ z` clause.
- Source: the proof of Lemma 6.5 [`lem:positive-density-proper-lift`].

`positive_density_proper_lift_finite_patch_unconditional` — exact statement:

```lean
theorem positive_density_proper_lift_finite_patch_unconditional :
    ∀ L : StationaryErgodicLozengeLaw,
      ∀ᵐ M ∂L.measure,
        ∃ hgraphM : IsGraphConfiguration (matchingSurface M),
          ∀ F : Finset (ℤ × ℤ), ∀ root : HexCoord,
            M.val (blackVertex root) = 2 →
              ∃ W : Finset HexCoord,
                root ∈ W ∧
                (∀ z ∈ F,
                  Classical.choose (horizontalFace_diagonalAnchor M hgraphM z) ∈ W) ∧
                (∀ z ∈ F, DiagonalPatchConnectedWithin W root
                  (Classical.choose (horizontalFace_diagonalAnchor M hgraphM z))) ∧
                (∀ N : Dimers.PlaneHoneycombMatching,
                  liftedDiagonalPatchAgreement M N W →
                    ∀ z ∈ F,
                      TiltedIsing.columnHeight (matchingSurface N) z =
                        TiltedIsing.columnHeight (matchingSurface M) z)
```

- Law and its positive densities: `L`.
- Almost-sure matching: `∀ᵐ M ∂L.measure`.
- A graph decoding of the matching: `∃ hgraphM`.
- Arbitrary finite physical target set: `∀ F`.
- Arbitrary marked root and source orientation-two premise: `∀ root` and `M.val ... = 2`.
- A finite anchor patch containing the root: `∃ W` and `root ∈ W`.
- Inclusion of each decoded target anchor in the patch: the first `∀ z ∈ F` conjunct.
- Paths from the root to each target anchor contained in the patch: the second `∀ z ∈ F`
  conjunct.
- Each comparison matching agrees on the finite patch support: `∀ N` and
  `liftedDiagonalPatchAgreement M N W`.
- Equality of the physical column heights on the finite target set: the conclusion of that
  implication.
- Source: the proof of Lemma 6.5 [`lem:positive-density-proper-lift`].

`positive_density_proper_lift_unconditional` — exact statement:

```lean
theorem positive_density_proper_lift_unconditional :
    ∀ L : StationaryErgodicLozengeLaw,
      ∀ᵐ M ∂L.measure,
      LiftHasSublinearRemainder (diagonalLiftHeight M)
        (lozengeOrientationDensity L 0) (lozengeOrientationDensity L 1) ∧
      ((∀ i : Fin 3, HasFiberEnds i (matchingSurface M)) ∧
        (∀ i c, ∃ h : ℤ, ∀ z : ℤ,
          fiber i (matchingSurface M) c z = decide (z < h)) ∧
        IsGraphConfiguration (matchingSurface M) ∧
        (∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℤ × ℤ,
          |(TiltedIsing.columnHeight (matchingSurface M) z : ℝ)| ≤
            K * (1 + max |(z.1 : ℝ)| |(z.2 : ℝ)|)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 1 ≤ R₀ ∧
          ∀ R : ℝ, R₀ ≤ R → ∀ z : ℤ × ℤ,
            max |(z.1 : ℝ)| |(z.2 : ℝ)| ≤ R →
              |physicalReferencePlaneDeviation (lozengeOrientationDensity L)
                (TiltedIsing.columnHeight (matchingSurface M)) z| ≤ ε * R)) ∧
      (∃ hgraphM : IsGraphConfiguration (matchingSurface M),
        ∀ F : Finset (ℤ × ℤ), ∀ root : HexCoord,
          M.val (blackVertex root) = 2 →
            ∃ W : Finset HexCoord,
              root ∈ W ∧
              (∀ z ∈ F,
                Classical.choose (horizontalFace_diagonalAnchor M hgraphM z) ∈ W) ∧
              (∀ z ∈ F, DiagonalPatchConnectedWithin W root
                (Classical.choose (horizontalFace_diagonalAnchor M hgraphM z))) ∧
              (∀ N : Dimers.PlaneHoneycombMatching,
                liftedDiagonalPatchAgreement M N W →
                  ∀ z ∈ F,
                    TiltedIsing.columnHeight (matchingSurface N) z =
                      TiltedIsing.columnHeight (matchingSurface M) z))
```

- Law with stationary ergodicity and positive orientation densities: `L`.
- Almost-sure matching: `∀ᵐ M ∂L.measure`.
- Sublinear lift: first conjunct.
- Both ends on all fibers: `∀ i, HasFiberEnds ...`.
- One transition on every coordinate fiber: the following `∀ i c, ∃ h, ∀ z` clause.
- Graph configuration: `IsGraphConfiguration ...`.
- Linear physical-height bound: the existential `K` clause.
- Uniform reference-plane approximation: the `∀ ε, ∃ R₀, ∀ R, ∀ z` clause.
- Graph decoding for finite-patch determination: the final `∃ hgraphM`.
- Arbitrary finite targets and marked orientation-two root: `∀ F`, `∀ root`, and its premise.
- One finite patch containing the root, target anchors, and paths: `∃ W` and its three conjuncts.
- Height agreement for all matchings agreeing on that patch: the final `∀ N` implication.
- The auxiliary bounded-Birkhoff input is discharged by `boundedBirkhoffInput_holds`; it is not a
  source premise.
- Source: Lemma 6.5 [`lem:positive-density-proper-lift`].
-/

#print positive_density_proper_lift_sublinear_growth_unconditional
#print positive_density_proper_lift_fibers_height_unconditional
#print positive_density_proper_lift_finite_patch_unconditional
#print positive_density_proper_lift_unconditional

end TiltedIsing.Impl.Transfer

end
