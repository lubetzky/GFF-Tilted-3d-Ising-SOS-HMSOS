-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneQuarticDatumCount
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneCorrectionHistoryCount
import TiltedIsing.Impl.RG.TruncatedExpectationTreeExpansion
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Degree and arity reserves for the pinned plane quartic correction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann
open scoped ENNReal

/-- The selected part of any compatible history has exactly the
arity minus one lines. -/
theorem uvPlaneCorrectionHistory_treeLength {r : ℕ} (d : JetKernelOneStepColorDatum (r+1))
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) :
    h.1.val.toList.length = r := by
  have hc := wickSpanningTrees_card h.1.property
  rw [Fintype.card_fin] at hc
  rw [Finset.length_toList]
  omega

/-- The residual-pair slices cover every compatible quartic history. -/
theorem uvPlaneCorrectionHistory_arity_le_pairs {r : ℕ} (d : JetKernelOneStepColorDatum (r+1))
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) :
    r ≤ d.pairs := by
  exact (uvPlaneCorrectionHistory_treeLength d h).symm.le.trans (contractionHistory_le h.2.val)

private theorem uvPlaneQuartic_historyPower {r k : ℕ} (d : UVPlaneQuarticDatum r k) :
    (∏ i, (4 : ℝ≥0∞) ^ Nat.card {j : Fin d.val.pairs ⊕ Fin d.val.pairs //
      Sum.elim d.val.family.blackVertex d.val.family.whiteVertex j = i}) = 16^(r+k) := by
  let f : Fin d.val.pairs ⊕ Fin d.val.pairs → Fin (r+1) :=
    Sum.elim d.val.family.blackVertex d.val.family.whiteVertex
  let capacity (i : Fin (r+1)) := Nat.card {j // f j = i}
  have hh := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  have h : (∑ i, capacity i) = d.val.pairs + d.val.pairs := by
    simpa only [capacity, Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin,
      Nat.card_eq_fintype_card] using hh
  calc
    _ = (4 : ℝ≥0∞) ^ (∑ i, capacity i) := by
      change (∏ i, (4 : ℝ≥0∞) ^ capacity i) = _
      rw [Finset.prod_pow_eq_pow_sum]
    _ = (4 : ℝ≥0∞) ^ (d.val.pairs + d.val.pairs) := congrArg (fun n : ℕ => (4 : ℝ≥0∞)^n) h
    _ = _ := by
      rw [d.property.2, ← two_mul, pow_mul]
      norm_num

private theorem factorialCast_inv_cancel (n : ℕ) :
    (n.factorial : ℝ≥0∞) * (n.factorial : ℝ≥0∞)⁻¹ = 1 :=
  ENNReal.mul_inv_cancel (by exact_mod_cast (Nat.factorial_ne_zero n)) (ENNReal.natCast_ne_top _)

/-- Pay all actual output permutations and compatible histories at a
single quartet datum, cancelling the connected sibling factorial. -/
theorem uvPlaneQuarticDatum_layoutSum_le_of_layoutCap {r k : ℕ}
    (d : UVPlaneQuarticDatum r k)
    (M : Equiv.Perm (Fin d.val.external) →
      JetKernelOneStepWickHistories d.val.family.blackVertex d.val.family.whiteVertex → ℝ≥0∞)
    (Z : ℝ≥0∞) (hM : ∀ π h, M π h ≤ ((r+1).factorial : ℝ≥0∞)⁻¹ * Z) :
    (∑ π, ∑ h, M π h) ≤ 24 * 16^(r+k) * Z := by
  have hfac : (d.val.external.factorial : ℝ≥0∞) = 24 := by rw [d.property.1]; norm_num
  by_cases hr : r = 0
  · subst r
    refine (@uvPlaneCorrection_selfLayoutSum_le_of_historyMass d.val.pairs d.val.external d.val.family M _ hM).trans ?_
    rw [hfac]
    simp only [zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_mul, mul_assoc]
    exact mul_le_mul' le_rfl (le_mul_of_one_le_left' (one_le_pow₀ (by norm_num)))
  · have h := @uvPlaneCorrection_layoutSum_le_of_historyMass r d.val.pairs d.val.external d.val.family
      (show 1 ≤ r by omega) M _ hM
    rw [hfac] at h
    have h' : (∑ π, ∑ h, M π h) ≤
        24 * (((r-1).factorial : ℝ≥0∞) / 2^(r+1) * 16^(r+k)) *
          (((r+1).factorial : ℝ≥0∞)⁻¹ * Z) :=
      h.trans_eq (congrArg (fun X : ℝ≥0∞ => 24 * (((r-1).factorial : ℝ≥0∞) / 2^(r+1) * X) *
        (((r+1).factorial : ℝ≥0∞)⁻¹ * Z)) (uvPlaneQuartic_historyPower d))
    have hs : ((r-1).factorial : ℝ≥0∞) / 2^(r+1) ≤ ((r+1).factorial : ℝ≥0∞) := by
      apply ENNReal.div_le_of_le_mul
      exact le_trans (by exact_mod_cast (Nat.factorial_le (show r-1 ≤ r+1 by omega)))
        (le_mul_of_one_le_right' (one_le_pow₀ (by norm_num)))
    refine h'.trans ((mul_le_mul' (mul_le_mul' le_rfl
      (mul_le_mul' hs le_rfl)) le_rfl).trans_eq ?_)
    calc
      _ = (24 * 16^(r+k) * Z) *
          (((r+1).factorial : ℝ≥0∞) * ((r+1).factorial : ℝ≥0∞)⁻¹) := by ac_rfl
      _ = _ := by rw [factorialCast_inv_cancel, mul_one]

/-- A common degree radius pays every original child word. One child
has degree above two and therefore uses the ordinary cap. -/
theorem uvPlaneQuarticDatum_childProduct_le {r k : ℕ} (d : UVPlaneQuarticDatum r k)
    {A B T : ℝ≥0∞} (hAB : A ≤ B) (N : Fin (r+1) → ℝ≥0∞)
    (hN : ∀ i, N i ≤ T^((d.val.family.words i).length) *
      (if (d.val.family.words i).length = 2 then B else A)) :
    ∏ i, N i ≤ T^(2*(r+k)+4) * (A * B^r) := by
  obtain ⟨j,hj⟩ := uvPlaneQuarticDatum_exists_largeChild d
  let X (i : Fin (r+1)) : ℝ≥0∞ := if i = j then A else B
  have hX (i : Fin (r+1)) :
      (if (d.val.family.words i).length = 2 then B else A) ≤ X i := by
    by_cases hij : i = j
    · subst i
      simp [X, ne_of_gt hj]
    · simp only [X, ite_eq_right hij]
      split_ifs <;> first | exact le_rfl | exact hAB
  have hp : ∏ i, X i = A * B^r := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    have he : ∏ i ∈ Finset.univ.erase j, X i = B^r := by
      calc
        _ = ∏ _i ∈ Finset.univ.erase j, B :=
          Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi)
        _ = _ := by
          simp only [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
            Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
    rw [he]
    simp only [X, ite_true]
  have hdeg : (∑ i, (d.val.family.words i).length) = 2*(r+k)+4 := by
    simp_rw [d.val.length]
    have h := d.val.total_degree
    rw [d.property.1, d.property.2] at h
    omega
  calc
    _ ≤ ∏ i, T^((d.val.family.words i).length) * X i :=
      Finset.prod_le_prod fun i _ => (hN i).trans (mul_le_mul' le_rfl (hX i))
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg, hp]

/-- Sum the individual pinned quartic correction norms. The factor
`T` is the inverse child degree radius, `G` the residual Gram factor
per pair and `C` the selected line mass. `B` includes the compensator
and `A` is the ordinary activity. The same cap applies with any
independent retained masks by domination of the unmasked sum. -/
theorem uvPlaneQuarticDatum_totalMass_le_of_layoutCap
    (M : (r k : ℕ) → (d : UVPlaneQuarticDatum r k) →
      Equiv.Perm (Fin d.val.external) →
      JetKernelOneStepWickHistories d.val.family.blackVertex d.val.family.whiteVertex → ℝ≥0∞)
    (T G C A B : ℝ≥0∞)
    (hM : ∀ r k d π h, M r k d π h ≤ ((r+1).factorial : ℝ≥0∞)⁻¹ *
      (G^k * C^r * T^(2*(r+k)+4) * (A * B^r))) :
    (∑' r, ∑' k, ∑ d, ∑ π, ∑ h, M r k d π h) ≤
      (24576 * T^4 * A) / ((1-512*T^2*C*B) * (1-1024*T^2*G)) := by
  let D := 24576*T^4*A
  let b := 512*T^2*C*B
  let g := 1024*T^2*G
  have hfinite (r k : ℕ) : (∑ d, ∑ π, ∑ h, M r k d π h) ≤ D * b^r * g^k := by
    let F := 24 * 16^(r+k) * (G^k * C^r * T^(2*(r+k)+4) * (A * B^r))
    have hc : (Fintype.card (UVPlaneQuarticDatum r k) : ℝ≥0∞) ≤ 1024 * 32^r * 64^k := by
      exact_mod_cast uvPlaneQuarticDatum_card_le r k
    calc
      _ ≤ ∑ _ : UVPlaneQuarticDatum r k, F :=
        Finset.sum_le_sum fun d _ => uvPlaneQuarticDatum_layoutSum_le_of_layoutCap d _ _ (hM r k d)
      _ = (Fintype.card (UVPlaneQuarticDatum r k) : ℝ≥0∞) * F := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (1024 * 32^r * 64^k) * F := mul_le_mul' hc le_rfl
      _ = _ := by
        simp only [F, D, b, g, mul_pow, pow_add, pow_mul]
        calc
          _ = ((1024 : ℝ≥0∞) * 24) * ((32 : ℝ≥0∞)^r * 16^r) * ((64 : ℝ≥0∞)^k * 16^k) *
            (T^4 * (T^2)^r * (T^2)^k * A * B^r * C^r * G^k) := by ac_rfl
          _ = _ := by
            rw [← mul_pow (32 : ℝ≥0∞) 16 r, ← mul_pow (64 : ℝ≥0∞) 16 k,
              show (1024 : ℝ≥0∞) * 24 = 24576 by norm_num,
              show (32 : ℝ≥0∞) * 16 = 512 by norm_num,
              show (64 : ℝ≥0∞) * 16 = 1024 by norm_num]
            change (24576 : ℝ≥0∞) * 512^r * 1024^k *
              (T^4 * (T^2)^r * (T^2)^k * A * B^r * C^r * G^k) =
              (24576 * T^4 * A) * (512^r * (T^2)^r * C^r * B^r) *
                (1024^k * (T^2)^k * G^k)
            ring
  refine (ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum (hfinite r)).trans_eq ?_
  have hbt : 1-b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hgt : 1-g ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  calc
    _ = ∑' r, D * b^r * (1-g)⁻¹ := by
      apply tsum_congr
      intro r
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ = ∑' r, (D * (1-g)⁻¹) * b^r := tsum_congr fun _ => by ac_rfl
    _ = _ := by
      change _ = D / ((1-b)*(1-g))
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, div_eq_mul_inv,
        ENNReal.mul_inv (Or.inr hgt) (Or.inl hbt)]
      ac_rfl

end TiltedIsing.Impl.RG.Packet3
