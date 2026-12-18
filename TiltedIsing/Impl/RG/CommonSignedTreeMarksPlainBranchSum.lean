-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPlainCanonical
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPlainGram

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchActivity
import Mathlib.Tactic

/-! # Sum of actual branching covariance marks with plain children -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

/-- A canonical branching address refining one ordered covariance occurrence. -/
@[expose] noncomputable def PlainBranchMarkIndex (I : Type) : Type :=
  (z : (r : ℕ) × JetKernelOneStepColorDatum (r + 2) × (Fin (r + 2) → I)) ×
    WickMarkedRootIndex z.2.1.family

/-- The complete canonical branching sum of original line and entry
marks for plain child kernels. Each ordinary child is charged once.
The tagged restriction retains a required ordinary endpoint activity
in addition to the covariance mark. -/
theorem wickMarkedPlain_branchPretrim_sum_of_shell [JetSamplingKernel]
    (D : InfraredShellData) (k : ℕ)
    {p : Fin 2 → ℝ × ℝ} {g dg : JetKernelOneStepPairingData p} {κ b c₁ cΓ η : ℝ}
    (hκ : 0 ≤ κ) (hb : 0 < b)
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D k) c₁ cΓ)
    (T : JetKernelTreeShellControl dg (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D k) (η * c₁) (η * cΓ))
    (hη : 0 < η) (R : KernelRoots p) (ζ : ℂ) (hζ : ζ ≠ 0)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt ((5 / 4) * cΓ) / b) ≤ 1)
    (x m : ℝ) (hx : 0 ≤ x) (hm : 0 ≤ m) :
    let s := infraredScale D k
    let lam := 2 * (c₁ / cΓ)
    let A i := wickJoinedNormAt (R.term i) κ b s
    lam * x ≤ 1 →
    (∑' i, A i) ≤ ENNReal.ofReal x →
    (∑' i : {i : R.Ix // R.initialR i = true}, A i.val) ≤ ENNReal.ofReal m →
    let B := (r : ℕ) × JetKernelOneStepColorDatum (r + 2) × (Fin (r + 2) → R.Ix)
    let F (z : B) := ∑ i : WickMarkedRootIndex z.2.1.family,
      (wickJoinedReweight (wickMarkedRoot g dg s ζ z.2.1.family z.2.1.mask
        (fun j => R.term (z.2.2 j)) i) κ s).pretrimNorm κ b s
    (∑' z, F z) ≤ ENNReal.ofReal (500 * η * lam * x ^ 2) ∧
      (∑' z : {z : B // (R.contract g).initialR (.inr (.inr z)) = true}, F z.val) ≤
        ENNReal.ofReal (500 * η * lam * x * m) := by
  intro s lam A hsmall hA hI B F
  obtain ⟨S', hS'⟩ := plainGram_exists_with_displacement S
  obtain ⟨T', hT'⟩ := plainGram_exists_with_displacement T
  let a := 1 / Real.sqrt (2 * ‖ζ‖)
  let τ := Real.sqrt ((5 / 4) * cΓ) / b
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hτ : 0 ≤ τ := by dsimp only [τ]; positivity [S.gram_pos]
  have hlam : 0 ≤ lam := by dsimp only [lam]; positivity [S.line_pos, S.gram_pos]
  have hfin (i : R.Ix) : A i < ⊤ := (ENNReal.le_tsum i).trans_lt (hA.trans_lt ENNReal.ofReal_lt_top)
  let P (z : B) : ENNReal := ENNReal.ofReal
    (sineBranchWeight z.2.1 a τ lam * ∏ j, ∑ l,
      if jetKernelOneStepWordColorMask (z.2.1.color j) l then
        sineBranchDegreeWeight b s (z.2.1.degree j + 2) * wickChildLabelBudget (R.term (z.2.2 j)) κ s l
      else 0)
  have hFP (z : B) : F z ≤ ENNReal.ofReal (250 * η) * P z := by
    unfold P
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact wickMarkedPlain_canonicalPretrim_le_of_shell D k hκ hb S' T' hS' hT' (by norm_num)
      hη z.2.1 (fun j => R.term (z.2.2 j)) ζ hζ (fun j => hfin (z.2.2 j))
  have htuple (r : ℕ) (v : Fin (r + 2) → R.Ix) :
      (∑' d, P ⟨r, d, v⟩) ≤
        ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) *
          lam ^ (r + 1) * ((2 : ℝ) ^ (r + 2))⁻¹) * ∏ i, A (v i) := by
    let K i := R.term (v i)
    let U (i : Fin (r + 2)) (n : ℕ) (l : Fin n → JetLeg) := wickChildLabelBudget (K i) κ s l
    have he (i : Fin (r + 2)) : wickSineLabelActivity b s (U i) = A (v i) :=
      wickSineLabelActivity_child_eq_joinedNormAt_of_finite (K i) κ b s hb S.scale_pos (hfin (v i))
    have hh := sineBranch_count_le_of_labelActivities (r := r + 2) (by omega) a τ lam b s ha hτ hlam
      hb S.scale_pos hreserve U (fun i _ l => wickChildLabelBudget_nonneg (K i) κ s l)
      (fun i => (he i).symm ▸ hfin (v i))
    simpa only [P, U, K, show r + 2 - 1 = r + 1 by omega, one_div, inv_pow, he] using hh
  obtain ⟨hp, hpt⟩ := R.branchSeries_le_of_tuple_mass g A lam x m hlam hx hm hsmall hA hI P htuple
  constructor
  · refine (ENNReal.tsum_le_tsum hFP).trans ?_
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul_right hp _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  · refine (ENNReal.tsum_le_tsum (fun z : {z : B // (R.contract g).initialR (.inr (.inr z)) = true} =>
      hFP z.val)).trans ?_
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul_right hpt _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring

end TiltedIsing.Impl.RG.Packet3
