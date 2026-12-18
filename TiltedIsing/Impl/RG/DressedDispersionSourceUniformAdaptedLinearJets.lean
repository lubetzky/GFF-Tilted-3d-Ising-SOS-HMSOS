-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionSourceUniformAdaptedRemainderJets

import Mathlib.Tactic

/-! # Family-uniform jets for the adapted linear dispersion

The moving chart bounds and the source's uniform Gevrey control give common coordinate jets for
both linearized dispersions on the common adapted annulus (Lemma 5.26 [`lem:dressed-dispersion-family`]).
-/

@[expose] public section

open scoped ContDiff Topology

namespace TiltedIsing.Impl.RG

/-- The two tangent dispersions have common factorial-square coordinate jets on the Euclidean
ball containing all adapted annuli in the dressed family. -/
theorem DressedDispersionSourceFamilySmall.adaptedLinearDispersion_uniform_jets
    (F : DressedDispersionSourceFamilySmall) :
    ∃ A R : ℝ, 0 < A ∧ 0 < R ∧
      ∀ y : DressedSourceParameter F.s₀.1 F.bStar, ∀ flavor q,
        ‖q‖ ≤ F.adaptedAnnulusRadius → ∀ a b : ℕ,
          ‖shellMultiPartial (linearDispersion (F.adaptedShellData y).shell flavor)
            (a, b) q‖ ≤ A * R ^ (a + b) *
              (Nat.factorial (a + b) : ℝ) ^ 2 := by
  obtain ⟨Cg, Bg, hCg, hBg, hsm, hbound⟩ := F.physicalDressedDispersion_uniformGevreyTwo
  let K := Cg * Bg
  have hK : 0 < K := mul_pos hCg hBg
  let Q := F.adaptedAnnulusRadius
  have hQ : 0 < Q := F.adaptedAnnulusRadius_pos
  let A₀ := (Q + 1) * K + 1
  have hA₀ : 0 < A₀ := by dsimp [A₀]; positivity
  refine ⟨A₀, 1, hA₀, zero_lt_one, ?_⟩
  intro y flavor q hq a b
  let D := F.adaptedShellData y
  have hsetup : dressedSourceFamilySetup F y =
      dressedDispersionSourceFamilySetup F.toSourceFamily y := by
    unfold dressedSourceFamilySetup dressedSourceFamilyParameter
    have hparam : F.sourceParameter y = y := by
      apply Subtype.ext
      rfl
    rw [hparam]
  have hD : D.shell.D = fun k =>
      physicalDressedDispersion (dressedSourceFamilySetup F y) k := by
    funext k
    change (F.sourceShellData y).D k = _
    rw [F.sourceShellData_D_eq y, hsetup]
  have hdiffNorm : ‖D.shell.differential flavor‖ ≤ K := by
    have hfirst : ‖iteratedFDeriv ℝ 1 D.shell.D (D.shell.p flavor)‖ ≤ K := by
      rw [hD]
      simpa [K] using hbound y 1 (D.shell.p flavor)
    have hderiv := (D.shell.hasDifferential flavor).fderiv
    simpa [norm_iteratedFDeriv_one, hderiv, linearDispersion] using hfirst
  have hjets := adaptedLinearCoordinate_ballJets
    (D.shell.differential flavor) (le_of_lt hQ)
  have hlinear : linearDispersion D.shell flavor = D.shell.differential flavor := by
    rfl
  have hjet : AdaptedBallJets (linearDispersion D.shell flavor) A₀ 1 Q := by
    have hjets0 : AdaptedBallJets (linearDispersion D.shell flavor)
        ((Q + 1) * ‖D.shell.differential flavor‖ + 1) 1 Q := by
      rw [hlinear]
      exact hjets
    have hconstant : ((Q + 1) * ‖D.shell.differential flavor‖ + 1) ≤ A₀ := by
      dsimp [A₀]
      gcongr
    intro z hz u v
    exact (hjets0 z hz u v).trans (by
      have hfactor : 0 ≤ 1 ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hconstant hfactor])
  simpa [D] using hjet q hq a b

end TiltedIsing.Impl.RG

