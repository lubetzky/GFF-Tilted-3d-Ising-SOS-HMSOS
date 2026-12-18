-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondSupportOrders
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondTreeMoment
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopRemainder
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopBareMass
import Mathlib.Tactic

/-! # Quantitative first and zeroth moments of dressed Wick orders

The input is an alternating plane kernel at the second preparation.
Pinning the retained word also pins an original support in the BBF
bound. For the two low readouts every external embedding is paid by
one fixed exponential reserve.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG
open scoped ENNReal

/-- An absolute second-shell datum with one spatial moment on the
entire support of the contraction and its insertion factorial. -/
noncomputable def planeSecondWickMass (K : PlaneKernel) (z : ℂ) (s d : ℕ)
    (i : RootedTopWord d × PlaneWickDatum (s + 1) d) : ℝ≥0∞ :=
  ((s + 1).factorial : ℝ≥0∞)⁻¹ *
    ENNReal.ofReal ‖planeWickTerm (planeCovariance 1 z) K i.1.val i.2‖ *
    ENNReal.ofReal (planeTopSupportMoment (Finset.univ.biUnion (planeTopDatumSupport i.2 i.1.val)))

private theorem alternating_injective_of_ne_zero {K : PlaneKernel} (hK : PlaneAlternating K)
    {d : ℕ} {w : Fin (2 * (d + 1)) → Leg} (hw : K d w ≠ 0) :
    Function.Injective w := by
  intro i j h
  by_contra hij
  let σ := Equiv.swap i j
  have he : w ∘ σ = w := by
    funext t
    by_cases hi : t = i
    · subst t
      simp [σ, h]
    by_cases hj : t = j
    · subst t
      simp [σ, h]
    simp [σ, Equiv.swap_apply_of_ne_of_ne hi hj]
  have hn := hK d w σ
  rw [he, show Equiv.Perm.sign σ = -1 from Equiv.Perm.sign_swap hij] at hn
  apply hw
  push_cast at hn
  linear_combination (1 / 2 : ℂ) * hn

private theorem planeWickTerm_norm_le_of_K (K : PlaneKernel) (z : ℂ) {s d : ℕ}
    (w : RootedTopWord d) (D : PlaneWickDatum (s + 1) d) :
    ENNReal.ofReal ‖planeWickTerm (planeCovariance 1 z) K w.val D‖ ≤
      ENNReal.ofReal ‖planeConnectedPfaffian (planeCovariance 1 z) D w.val‖ *
        ∏ i, ENNReal.ofReal ‖K (D.degree i) (fun j => planeDatumLeg D w.val ⟨i, j⟩)‖ := by
  unfold planeWickTerm
  split_ifs
  · simp
  · have hs : ‖planeExternalSign D‖ = 1 := by unfold planeExternalSign; simp
    have hf : (((2 * (d + 1)).factorial : ℝ))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos (2 * (d + 1)))
    simp only [norm_mul, norm_inv, norm_prod, Complex.norm_natCast, norm_fermiPhase_eq_one,
      inv_one, Finset.prod_const_one, hs, mul_one]
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hf (norm_nonneg _)) (Finset.prod_nonneg fun _ _ => norm_nonneg _))).trans_eq ?_
    rw [one_mul, ENNReal.ofReal_mul (norm_nonneg _),
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]

private noncomputable def planeMarkedTuple (K : PlaneKernel) (b : ℝ)
    (M : Position → ℝ) {s : ℕ} (V : Fin (s + 1) → PlaneTopBareVertex) : ℝ≥0∞ :=
  firstTreePatternTupleWeight planeTopBareVertexSupport (planeWordMomentActivity K b 1)
    (fun x y => ENNReal.ofReal (M (x.1 - y.1) + M (y.1 - x.1))) V *
      ∑ i, planeTopOriginMark (planeTopBareVertexSupport (V i))

private theorem planeMarkedTuple_reserve (K : PlaneKernel) (R : ℝ) (hR : 0 ≤ R)
    (M : Position → ℝ) {s : ℕ} (V : Fin (s + 1) → PlaneTopBareVertex) :
    (16 : ℝ≥0∞) ^ Fintype.card (PlaneSlot (fun i => (V i).1)) *
      planeMarkedTuple K R M V = planeMarkedTuple K (16 * R) M V := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, ← Finset.prod_pow_eq_pow_sum]
  have hm (i : Fin (s + 1)) :
      (16 : ℝ≥0∞) ^ (2 * ((V i).1 + 1)) * planeWordMomentActivity K R 1 (V i) =
        planeWordMomentActivity K (16 * R) 1 (V i) := by
    unfold planeWordMomentActivity
    rw [← mul_assoc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), mul_pow]
    congr 2
    ring
  unfold planeMarkedTuple firstTreePatternTupleWeight firstTreePatternUnrootedTerm
  rw [← mul_assoc]
  refine congrArg (fun x => x * ∑ i, planeTopOriginMark (planeTopBareVertexSupport (V i))) ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T _
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  simp only [hm]

private theorem planeSecondWickMass_le_tuple_of_tree_bound (K : PlaneKernel) (hK : PlaneAlternating K)
    (z : ℂ) {s d : ℕ} (R : ℝ) (hR : 0 ≤ R) (M : Position → ℝ)
    (w : RootedTopWord d) (D : PlaneWickDatum (s + 1) d)
    (ht : Function.Injective (fun a : PlaneSlot D.degree => (a.1, planeDatumLeg D w.val a)) →
      let S := planeTopDatumSupport D w.val
      ENNReal.ofReal ‖planeConnectedPfaffian (planeCovariance 1 z) D w.val‖ *
          ENNReal.ofReal (planeTopSupportMoment (Finset.univ.biUnion S) ^ 1) ≤
        ENNReal.ofReal (R ^ Fintype.card (PlaneSlot D.degree)) *
          (∏ i, ENNReal.ofReal (planeTopSupportMoment (S i) ^ 1)) *
          ∑ T : {T : Finset (ForestPair (Fin (s + 1))) // T ∈ wickSpanningTrees},
            ∏ k : Fin s, firstTreeSupportEdge
              (fun x y => ENNReal.ofReal (M (x.1 - y.1) + M (y.1 - x.1)))
              (S (firstTreeLabelledParent T k)) (S k.succ)) :
    let V := ((planeTopRestoredDatum_byWords (s + 1) d).symm
      (planeTopRestoreDatum Subtype.val (w, D))).1
    planeSecondWickMass K z s d (w, D) ≤
      planeMarkedTuple K R M V / ((s + 1).factorial : ℝ≥0∞) := by
  intro V
  let S := planeTopDatumSupport D w.val
  let c (i : Fin (s + 1)) := K (D.degree i) (fun j => planeDatumLeg D w.val ⟨i, j⟩)
  by_cases h : ∃ i, c i = 0
  · obtain ⟨i, hi⟩ := h
    have hz : ∏ j, ENNReal.ofReal ‖c j‖ = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hi]
    have he : ENNReal.ofReal ‖planeWickTerm (planeCovariance 1 z) K w.val D‖ = 0 := by
      apply le_antisymm _ zero_le
      have hW := planeWickTerm_norm_le_of_K K z w D
      change _ ≤ _ * ∏ j, ENNReal.ofReal ‖c j‖ at hW
      simpa only [hz, mul_zero] using hW
    simp [planeSecondWickMass, he]
  · push Not at h
    have hinj : Function.Injective (fun t : PlaneSlot D.degree => (t.1, planeDatumLeg D w.val t)) := by
      rintro ⟨i, x⟩ ⟨j, y⟩ hxy
      have hij : i = j := congrArg Prod.fst hxy
      subst j
      have hpair := congrArg Prod.snd hxy
      have he := alternating_injective_of_ne_zero hK (h i) hpair
      subst y
      rfl
    have hP := ht hinj
    let Tmass := ∑ T : {T : Finset (ForestPair (Fin (s + 1))) // T ∈ wickSpanningTrees},
      ∏ k : Fin s, firstTreeSupportEdge
        (fun x y => ENNReal.ofReal (M (x.1 - y.1) + M (y.1 - x.1)))
        (S (firstTreeLabelledParent T k)) (S k.succ)
    let F := ((s + 1).factorial : ℝ≥0∞)⁻¹
    let P := ENNReal.ofReal ‖planeConnectedPfaffian (planeCovariance 1 z) D w.val‖
    let Q := ENNReal.ofReal (planeTopSupportMoment (Finset.univ.biUnion S))
    have hprod : ENNReal.ofReal (R ^ Fintype.card (PlaneSlot D.degree)) =
        ∏ i, ENNReal.ofReal (R ^ (2 * (D.degree i + 1))) := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => pow_nonneg hR _),
        Finset.prod_pow_eq_pow_sum, Fintype.card_sigma]
      simp only [Fintype.card_fin]
    dsimp only at hP
    simp only [pow_one, hprod] at hP
    change P * Q ≤ _ * _ * Tmass at hP
    have hMark : 1 ≤ ∑ i, planeTopOriginMark (S i) := bareTuple_origin_le D w.val w.property
    change F * _ * Q ≤ _
    calc
      _ ≤ F * (P * ∏ j, ENNReal.ofReal ‖c j‖) * Q :=
        mul_le_mul' (mul_le_mul' le_rfl (planeWickTerm_norm_le_of_K K z w D)) le_rfl
      _ = F * ((P * Q) * ∏ j, ENNReal.ofReal ‖c j‖) := by ac_rfl
      _ ≤ F * ((((∏ i, ENNReal.ofReal (R ^ (2 * (D.degree i + 1)))) *
          (∏ i, ENNReal.ofReal (planeTopSupportMoment (S i)))) *
            Tmass) * (∏ i, ENNReal.ofReal ‖c i‖)) :=
        mul_le_mul' le_rfl (mul_le_mul' hP le_rfl)
      _ = F * ((∏ i, planeWordMomentActivity K R 1 (V i)) * Tmass) := by
        have he (i : Fin (s + 1)) : planeWordMomentActivity K R 1 (V i) =
            ENNReal.ofReal (R ^ (2 * (D.degree i + 1))) *
            ENNReal.ofReal (planeTopSupportMoment (S i)) * ENNReal.ofReal ‖c i‖ := by
          unfold planeWordMomentActivity
          change ENNReal.ofReal (R ^ (2 * (D.degree i + 1)) * planeTopSupportMoment (S i) ^ 1) *
              ‖c i‖ₑ = _
          rw [pow_one, ENNReal.ofReal_mul (pow_nonneg hR _), ofReal_norm]
        simp only [he, Finset.prod_mul_distrib]
        ac_rfl
      _ ≤ F * ((∏ i, planeWordMomentActivity K R 1 (V i)) * Tmass) *
          ∑ i, planeTopOriginMark (S i) := le_mul_of_one_le_right' hMark
      _ = _ := by
        simp only [planeMarkedTuple, firstTreePatternTupleWeight, firstTreePatternUnrootedTerm,
          ← Finset.mul_sum, div_eq_mul_inv, F, Tmass,
          show ∀ i, planeTopBareVertexSupport (V i) = S i from fun _ => rfl]
        ac_rfl

private theorem planeSecondWickMass_order_le_of_tree_bound (K : PlaneKernel)
    (z : ℂ) {s d : ℕ} (hd : d ≤ 1) (R : ℝ) (hR : 0 ≤ R) (M : Position → ℝ)
    (hdatum : ∀ (w : RootedTopWord d) (D : PlaneWickDatum (s + 1) d),
      let V := ((planeTopRestoredDatum_byWords (s + 1) d).symm
        (planeTopRestoreDatum Subtype.val (w, D))).1
      planeSecondWickMass K z s d (w, D) ≤ planeMarkedTuple K R M V /
        ((s + 1).factorial : ℝ≥0∞)) :
    (∑' i, planeSecondWickMass K z s d i) ≤ planeMarkedOrder K (16 * R) 1 M s := by
  let E := planeTopRestoredDatum_byWords (s + 1) d
  let f (i : RootedTopWord d × PlaneWickDatum (s + 1) d) :=
    E.symm (planeTopRestoreDatum Subtype.val i)
  let m (V : Fin (s + 1) → PlaneTopBareVertex) :=
    planeMarkedTuple K R M V / ((s + 1).factorial : ℝ≥0∞)
  calc
    _ ≤ ∑' i, m (f i).1 := ENNReal.tsum_le_tsum fun ⟨w, D⟩ => hdatum w D
    _ ≤ ∑' V, ∑' _e : Fin (2 * (d + 1)) ↪ PlaneSlot (fun i => (V i).1), m V := by
      rw [← ENNReal.tsum_sigma]
      exact ENNReal.tsum_comp_le_tsum_of_injective
        (E.symm.injective.comp (planeTopRestoreDatum_injective Subtype.val Subtype.val_injective))
        (fun V => m V.1)
    _ ≤ ∑' V, planeMarkedTuple K (16 * R) M V / ((s + 1).factorial : ℝ≥0∞) := by
      apply ENNReal.tsum_le_tsum
      intro V
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← planeMarkedTuple_reserve K R hR]
      simp only [m, div_eq_mul_inv, mul_assoc]
      exact mul_le_mul' (by exact_mod_cast external_count_le_reserve hd (fun i => (V i).1)) le_rfl
    _ = _ := by
      unfold planeMarkedOrder planeMarkedTuple
      simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]

/-- Each degree-two and degree-four Wick order on a prepared native
plane kernel is bounded by its marked support tree order. The estimate
uses the signed Pfaffian and keeps the same uniform degree reserve at
every insertion count and at every dressed ratio in the half-disc. -/
theorem planeSecondWickMass_order_le :
    ∃ R : ℝ, 1 ≤ R ∧ ∃ M : Position → ℝ, Summable M ∧ (∀ x, 0 ≤ M x) ∧
      ∀ (K : PlaneKernel), PlaneAlternating K → ∀ (z : ℂ), ‖z‖ ≤ 1 / 2 →
        ∀ s d : ℕ, d ≤ 1 →
          (∑' i, planeSecondWickMass K z s d i) ≤ planeMarkedOrder K R 1 M s := by
  obtain ⟨R, hR, M, hM, hM₀, H⟩ := planeConnectedPfaffian_powerMoment_tree_bound 1 1
    (ρ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨16 * R, by linarith, M, hM, hM₀, fun K hK z hz s d hd => ?_⟩
  exact planeSecondWickMass_order_le_of_tree_bound K z hd R (by linarith) M
    (fun w D => planeSecondWickMass_le_tuple_of_tree_bound K hK z R (by linarith) M w D
      (H z hz D w.val))

end TiltedIsing.Impl.Reference.GMT17Printed
