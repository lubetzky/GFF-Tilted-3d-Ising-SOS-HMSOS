-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelLocalContoursAEsupport
public import TiltedIsing.Impl.Ising.ContourKernelConcreteLimit
public import TiltedIsing.Impl.Ising.ContourKernelLawIdentificationLimit

import Mathlib.Tactic

/-! # Local contour-kernel limit and reconstruction

This assembles the fixed-reference spin exhaustion limit, the contour-coordinate exhaustion
limit, and the simultaneous finite-filling parity reconstruction from
the proof of Proposition 6.25 [`prop:ising-contour-kernel`]. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder

namespace TiltedIsing.Impl.Ising

/-- Source node `prop:ising-contour-kernel#local-limit-existence`: at sufficiently low
temperature the spin and contour exhaustion laws have unique local limits; finite contour
windows converge in total variation, and the limiting contour field reconstructs the spins by
the parity of the finitely many fillings through each cube, simultaneously in the quotient
lattice (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem isingContourKernel_localLimitExistence :
    ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ (β : ℝ), β₀ ≤ β →
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool),
          (∃! Qspin : Measure
            ((CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) × (Empty → Bool)),
            IsProbabilityMeasure Qspin ∧ jointLimitLocally
              (fun m => matchingSectorFixedReferenceJointMeasure
                β n Θ₁ Θ₂ M m reference) Qspin) ∧
          (∃! Qcontour : Measure
            ((MatchingSectorContour n Θ₁ Θ₂ M → Bool) × (Empty → Bool)),
            IsProbabilityMeasure Qcontour ∧ jointLimitLocally
              (fun m => matchingSectorCutoffContourJointMeasure
                β n Θ₁ Θ₂ M m reference) Qcontour) ∧
          ∀ (Qspin : Measure
              ((CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) × (Empty → Bool)))
            (Qcontour : Measure
              ((MatchingSectorContour n Θ₁ Θ₂ M → Bool) × (Empty → Bool))),
            IsProbabilityMeasure Qspin →
            jointLimitLocally
              (fun m => matchingSectorFixedReferenceJointMeasure
                β n Θ₁ Θ₂ M m reference) Qspin →
            IsProbabilityMeasure Qcontour →
            jointLimitLocally
              (fun m => matchingSectorCutoffContourJointMeasure
                β n Θ₁ Θ₂ M m reference) Qcontour →
            (∀ (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))),
              jointLimitTV
                ((jointLimitWindowLaw Qspin A ∅).map Prod.fst)
                (Qcontour.map fun p => A.restrict
                  (matchingSectorLimitSpinFromContours M reference p.1)) = 0) ∧
            (∀ (A : Finset (MatchingSectorContour n Θ₁ Θ₂ M)),
              Tendsto (fun m => jointLimitTV
                (jointLimitWindowLaw
                  (matchingSectorCutoffContourJointMeasure
                    β n Θ₁ Θ₂ M m reference) A ∅)
                (jointLimitWindowLaw Qcontour A ∅)) atTop (𝓝 0)) ∧
            (∀ᵐ p ∂Qcontour, ∀ v : CubeClass (contourSectorLattice n Θ₁ Θ₂ M),
              ∃ F : Finset (MatchingSectorContour n Θ₁ Θ₂ M),
                (∀ γ, γ ∈ F ↔
                  MatchingCylinder.filling γ v = true ∧ p.1 γ = true) ∧
                matchingSectorLimitSpinFromContours M reference p.1 v =
                  Bool.xor (reference v) (decide (F.card % 2 = 1))) := by
  obtain ⟨βs, Cs, cs, hs, hCs, hcs, hspin⟩ :=
    matchingSectorFixedReferenceLocalLimit_existsUnique
  obtain ⟨βc, Cc, cc, hc, hCc, hcc, hcontour⟩ :=
    matchingSectorContourFieldLocalLimit_existsUnique
  have hbridge := matchingSectorLimitSpinContourLaw_identification
  let β₀ : ℝ := max βs (max βc 1000000)
  have hβ₀ : 0 < β₀ := by
    exact lt_of_lt_of_le hs (le_max_left βs (max βc 1000000))
  refine ⟨β₀, hβ₀, ?_⟩
  intro β hβ n Θ₁ Θ₂ M reference
  have hβs : βs ≤ β := (le_max_left βs (max βc 1000000)).trans hβ
  have hβc : βc ≤ β :=
    (le_max_left βc 1000000).trans
      ((le_max_right βs (max βc 1000000)).trans hβ)
  have hβtail : 1000000 ≤ β :=
    (le_max_right βc 1000000).trans
      ((le_max_right βs (max βc 1000000)).trans hβ)
  have hspin' := hspin β hβs n Θ₁ Θ₂ M reference
  have hcontour' := hcontour β hβc n Θ₁ Θ₂ M reference
  refine ⟨hspin'.1, hcontour', ?_⟩
  intro Qspin Qcontour hQspin hspinLocal hQcontour hlocal
  refine ⟨?_, ?_, ?_⟩
  · exact hbridge β hβtail
      n Θ₁ Θ₂ M reference Qspin Qcontour hQspin hspinLocal hQcontour hlocal
  · intro A
    exact matchingSectorContourFieldLocalLimit_windowConverges
      β 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by linarith)
      n Θ₁ Θ₂ M reference Qcontour hQcontour hlocal A
  · exact matchingSectorContourFieldLocalLimit_ae_reconstruction
      M β hβtail reference Qcontour hQcontour hlocal

/- Statement — `isingContourKernel_localLimitExistence`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem isingContourKernel_localLimitExistence :
    ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ (β : ℝ), β₀ ≤ β →
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool),
          (∃! Qspin : Measure
            ((CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) × (Empty → Bool)),
            IsProbabilityMeasure Qspin ∧ jointLimitLocally
              (fun m => matchingSectorFixedReferenceJointMeasure
                β n Θ₁ Θ₂ M m reference) Qspin) ∧
          (∃! Qcontour : Measure
            ((MatchingSectorContour n Θ₁ Θ₂ M → Bool) × (Empty → Bool)),
            IsProbabilityMeasure Qcontour ∧ jointLimitLocally
              (fun m => matchingSectorCutoffContourJointMeasure
                β n Θ₁ Θ₂ M m reference) Qcontour) ∧
          ∀ (Qspin : Measure
              ((CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) × (Empty → Bool)))
            (Qcontour : Measure
              ((MatchingSectorContour n Θ₁ Θ₂ M → Bool) × (Empty → Bool))),
            IsProbabilityMeasure Qspin →
            jointLimitLocally
              (fun m => matchingSectorFixedReferenceJointMeasure
                β n Θ₁ Θ₂ M m reference) Qspin →
            IsProbabilityMeasure Qcontour →
            jointLimitLocally
              (fun m => matchingSectorCutoffContourJointMeasure
                β n Θ₁ Θ₂ M m reference) Qcontour →
            (∀ (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))),
              jointLimitTV
                ((jointLimitWindowLaw Qspin A ∅).map Prod.fst)
                (Qcontour.map fun p => A.restrict
                  (matchingSectorLimitSpinFromContours M reference p.1)) = 0) ∧
            (∀ (A : Finset (MatchingSectorContour n Θ₁ Θ₂ M)),
              Tendsto (fun m => jointLimitTV
                (jointLimitWindowLaw
                  (matchingSectorCutoffContourJointMeasure
                    β n Θ₁ Θ₂ M m reference) A ∅)
                (jointLimitWindowLaw Qcontour A ∅)) atTop (𝓝 0)) ∧
            (∀ᵐ p ∂Qcontour, ∀ v : CubeClass (contourSectorLattice n Θ₁ Θ₂ M),
              ∃ F : Finset (MatchingSectorContour n Θ₁ Θ₂ M),
                (∀ γ, γ ∈ F ↔
                  MatchingCylinder.filling γ v = true ∧ p.1 γ = true) ∧
                matchingSectorLimitSpinFromContours M reference p.1 v =
                  Bool.xor (reference v) (decide (F.card % 2 = 1)))
```

- Low-temperature regime: `β₀ > 0` and the outer `β₀ ≤ β` hypothesis.
- Spin exhaustion: the first `∃! Qspin` clause.
- Contour-field exhaustion: the second `∃! Qcontour` clause.
- Finite-window law identification: the first conjunct under arbitrary spin and contour local limits.
- Finite contour-window convergence: the second conjunct under those local limits.
- Almost-sure finite fillings and simultaneous parity reconstruction: the final `∀ᵐ p` clause.
- Periods, matching sector, and fixed interface: `n`, `Θ₁`, `Θ₂`, `M`, and `reference`. -/

end TiltedIsing.Impl.Ising
end

