-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCanonicalColorMass
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceMatchedLocalization
import TiltedIsing.Impl.RG.RenormalizedTreeExternalCost
import Mathlib.Tactic

/-! # Counting localized source terms at fixed complete degrees -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped BigOperators

/-- The part of the spectral-pairing bound that is common to every
color and occurrence selection at the two fixed degree vectors. The
number of covariance pairs is determined by those vectors. -/
@[expose] noncomputable def sourceRGLocalizedSelectionFactor {r : ℕ}
    (d e : Fin (r + 1) → ℕ) (s L c₁ cΓ C b : ℝ) : ℝ :=
  let n := ∑ i, e i
  let q := ((∑ i, (d i + 2)) - n) / 2
  (L ^ (2 * n) * s ^ 2) *
      ((Nat.card (JetKernelOneStepAssignedWickTrees (fun i => d i + 2 - e i)) : ℝ) *
        ((cΓ * s) ^ (q - r) * ((4 * L + 2) * (2 / b ^ 2) * (max C c₁ * s) ^ r))) /
    ∏ i, ((d i + 2).factorial : ℝ)

set_option backward.isDefEq.respectTransparency false in
/-- Summing the physical low-test majorants over the actual canonical
colors and retained subsets pays their occurrence selection count and
the product of complete child masses. The marked child retains its
spatial moment reserve, with no color multiplicity
(eq. (5.13) [`eq:infrared-endpoint-norm`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGLocalizedDegreeSum_le_of_completeDegreeMass {r : ℕ}
    (d e : Fin (r + 1) → ℕ) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (d i + 2))
    (κ : ℝ) {s L c₁ cΓ C b : ℝ} (hs : 0 ≤ s) (hL : 0 ≤ L)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 ≤ cΓ)
    (U : Fin (r + 1) → SourceRGRawKernel)
    (hU : ∀ i, i ≠ root → ∀ α x t,
      ‖U i (d i + 2) α (fun f => x f + t)‖ = ‖U i (d i + 2) α x‖) :
    let F i := sourceRGChildMassTerm (i = root) (pivot i) κ s b (U i)
    (∀ i, Summable (F i)) →
    (∑ S : JetKernelOneStepSelections (fun i => d i + 2) e,
      ∑ c : JetKernelOneStepColorFiber d e S,
        let a := jetKernelOneStepDatumOfFiber (Nat.succ_pos r) d e S c
        let N i := ∑' z, if jetKernelOneStepWordColorMask (c.val i) (fun t => (z t).1)
          then F i z else 0
        L ^ (2 * a.external) * (s ^ 2 * sourceRGLocalizedDatumBound a s L c₁ cΓ C b N)) ≤
      (∏ i, ((d i + 2).choose (e i) : ℝ)) *
        sourceRGLocalizedSelectionFactor d e s L c₁ cΓ C b * ∏ i, ∑' z, F i z := by
  intro F hF
  let K := sourceRGLocalizedSelectionFactor d e s L c₁ cΓ C b
  let P := ∏ i, ∑' z, F i z
  have hK : 0 ≤ K := by
    dsimp [K, sourceRGLocalizedSelectionFactor]
    have hmax : 0 ≤ max C c₁ := hc₁.trans (le_max_right _ _)
    positivity
  let N (S : JetKernelOneStepSelections (fun i => d i + 2) e)
      (c : JetKernelOneStepColorFiber d e S) i :=
    ∑' z, if jetKernelOneStepWordColorMask (c.val i) (fun t => (z t).1)
      then F i z else 0
  have he (S : JetKernelOneStepSelections (fun i => d i + 2) e)
      (c : JetKernelOneStepColorFiber d e S) :
      let a := jetKernelOneStepDatumOfFiber (Nat.succ_pos r) d e S c
      L ^ (2 * a.external) * (s ^ 2 * sourceRGLocalizedDatumBound a s L c₁ cΓ C b (N S c)) =
        K * ∏ i, N S c i := by
    intro a
    have hn : a.external = ∑ i, e i := a.external_eq
    have ht : (∑ i, (d i + 2)) = a.pairs + a.pairs + a.external := a.total_degree
    have hq : a.pairs = ((∑ i, (d i + 2)) - ∑ i, e i) / 2 := by omega
    have hd : a.degree = d := rfl
    have he : a.retained = e := rfl
    unfold sourceRGLocalizedDatumBound K sourceRGLocalizedSelectionFactor
    rw [renormalizedExternalExtractionCost_eq_one, hn, hq, hd, he]
    ring
  calc
    _ = ∑ S : JetKernelOneStepSelections (fun i => d i + 2) e, K * ∑ c, ∏ i, N S c i := by
      apply Finset.sum_congr rfl
      intro S _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => he S c
    _ ≤ ∑ _ : JetKernelOneStepSelections (fun i => d i + 2) e, K * P := by
      apply Finset.sum_le_sum
      intro S _
      exact mul_le_mul_of_nonneg_left
        (sourceRGCenteredColorInputs_of_completeDegreeMass d e S root pivot κ s b U hU hF).2 hK
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, jetKernelOneStepSelections_card]
      push_cast
      ring

end TiltedIsing.Impl.RG
