-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickCofactorBirthMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressChildren

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RecursiveWick
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocatedCover
import Mathlib.Tactic

/-! # The complete cofactor factor in a positive-source unary row -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress

/-- At a regular unary address the forest has no tree lines. Each
selected cofactor costs one relative entry, and the surviving minor uses
the ordinary Gram controls of the two paired covariances. -/
theorem norm_wickFactor_unaryCovariance_le_of_budget
    {D : KernelChart} (X Y : Item5PrescribedExpansion D) (j : ℕ)
    {κ c₁ cΓ M d U activity : ℝ}
    (hX : D.item5ShellControl j (X.oldPair j) κ c₁ cΓ M)
    (hY : D.item5ShellControl j (Y.oldPair j) κ c₁ cΓ M)
    (hXY : X.RelativePairing Y j κ c₁ cΓ M d)
    (hζX : 1 + (X.history j).2 ≠ 0) (hζY : 1 + (Y.history j).2 ≠ 0)
    (hd : 0 ≤ d) (hM : 0 ≤ M) (hΓ : 0 ≤ cΓ) (hU : 1 ≤ U)
    (hUX : ‖1 + (X.history j).2‖ ≤ U) (hUY : ‖1 + (Y.history j).2‖ ≤ U)
    (hact : ‖1 + (Y.history j).2‖ * d + ‖(Y.history j).2 - (X.history j).2‖ ≤ activity)
    {q n : ℕ} {a : GaussianOccurrenceFamily (Fin (0 + 1)) (q + q + n)} {e : SourceWord}
    (v : Item5CenteredAddress a e)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt)
    (hc : v.2.2.2.1 0 (Finset.mem_univ 0) = .regular)
    (i k : Fin (q - v.2.1.1.val.toList.length))
    (hm : v.2.2.2.2 = .inr (.inr (i, k))) :
    let H : Hist j := fun u => X.history u.val
    let K : Hist j := fun u => Y.history u.val
    let s := infraredScale D.shell j
    let z := jetKernelOneStepOccurrences v.2.2.1 l x
    let b (i : Fin q) := z (Fin.castAdd n (Fin.castAdd q i))
    let w (i : Fin q) := z (Fin.castAdd n (Fin.natAdd q i))
    let h := v.2.1
    ‖v.wickFactor (D := D) H K (X.source j) (Y.source j) (mask := mask)
      (X.toPrimitive.paired j).value (Y.toPrimitive.paired j).value l x‖ ≤
      ‖jetKernelOneStepDatumNormalization a‖ * (activity * (U * cΓ * s) ^ q *
        ((∏ i, s ^ (b (contractionResidualBlack h.2.val i)).1.2.order) *
          ∏ i, s ^ (w (contractionResidualWhite h.2.val i)).1.2.order)) := by
  intro H K s z b w h
  let C (Z : Item5PrescribedExpansion D) : Matrix (Fin q) (Fin q) ℂ :=
    fun i k => (Z.toPrimitive.paired j).value (b i) (w k)
  have hlen : h.1.val.toList.length = 0 :=
    (renormalizedVertexBBF_residual_degree h.1.property h.2.val).1
  have hlines (f : Fin h.1.val.toList.length → ℂ) : (∏ i, f i) = 1 := by
    have : IsEmpty (Fin h.1.val.toList.length) := ⟨fun i => by
      have hi := i.isLt
      omega⟩
    exact Finset.prod_of_isEmpty _
  have hC (Z : Item5PrescribedExpansion D) :
      item5CenteredCovariance (Z.toPrimitive.paired j).value
        (fun i => (item5CenteredChild a mask
          ((Item5CenteredState.localState D).component (j := j) (fun u => Z.history u.val)
            (Z.source j) (subword e v.1 i) (v.2.2.2.1 i (Finset.mem_univ i))) i z).1) z = C Z := by
    have horient (i : Fin 1) : (item5CenteredChild a mask
          ((Item5CenteredState.localState D).component (j := j) (fun u => Z.history u.val)
            (Z.source j) (subword e v.1 i) (v.2.2.2.1 i (Finset.mem_univ i))) i z).1 = none := by
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rw [hc]
      rfl
    funext i k
    simp only [item5CenteredCovariance, horient]
    change sineWickCovariance (Z.toPrimitive.paired j).value none none (b i) (w k) = _
    simp [sineWickCovariance, sineWickWeight, sineWickSite, C]
  let atom :=
    ∫ u in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
      item5WickMarkCovarianceFactor a h u (C X) (C Y) (.inr (.inr (i, k)))
  have hfactor : v.wickFactor (D := D) H K (X.source j) (Y.source j) mask
      (X.toPrimitive.paired j).value (Y.toPrimitive.paired j).value l x =
      jetKernelOneStepDatumNormalization a *
        ((a.wickSign * (contractionHistorySign h.2.val : ℂ)) * atom *
          (Grassmann.monomialBasis n).coord (renormalizedExternalMonomial n)
            (ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n))) := by
    have hword : (subword e v.1 (0 : Fin 1)).length = e.length := by
      have h := item5_sum_subword_length e v.1
      change (∑ i : Fin 1, (subword e v.1 i).length) = e.length at h
      simpa only [Fin.sum_univ_one] using h
    have hp : (∏ i : Fin 1, ((subword e v.1 i).length.factorial : ℂ)) =
        (e.length.factorial : ℂ) := by rw [Fin.prod_univ_one, hword]
    unfold wickFactor
    dsimp only
    simp only [show (0 + 1 : ℕ) = 1 from rfl, Nat.factorial_one, Nat.cast_one, inv_one, mul_one,
      hp, hm]
    change _ * ((a.wickSign * (contractionHistorySign h.2.val : ℂ)) *
      (∫ u in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        item5WickMarkCovarianceFactor a h u _ _ (.inr (.inr (i, k)))) * _) = _
    rw [hC X, hC Y]
    have hf : (e.length.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [mul_right_comm ((e.length.factorial : ℂ)⁻¹) (jetKernelOneStepDatumNormalization a)
      (e.length.factorial : ℂ), inv_mul_cancel₀ hf, one_mul]
  obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero (show q - h.1.val.toList.length ≠ 0 by
    intro hz
    have hi := i.isLt
    omega)
  let E := finCongr hp.symm
  have hi : E (E.symm i) = i := E.apply_symm_apply _
  have hk : E (E.symm k) = k := E.apply_symm_apply _
  let G := max ‖1 + (X.history j).2‖ ‖1 + (Y.history j).2‖ * cΓ * s
  let rel := ‖1 + (Y.history j).2‖ * d + ‖(Y.history j).2 - (X.history j).2‖
  let B (t : Fin (p + 1)) := s ^ (b (contractionResidualBlack h.2.val (E t))).1.2.order
  let W (t : Fin (p + 1)) := s ^ (w (contractionResidualWhite h.2.val (E t))).1.2.order
  have hPlain (Z : Item5PrescribedExpansion D) :
      (fun i k => sineWickCovariance (Z.toPrimitive.paired j).value none none (b i) (w k)) = C Z := by
    funext i k
    simp [sineWickCovariance, sineWickWeight, sineWickSite, C]
  have hatom : ‖atom‖ ≤ (rel * (cΓ * s) * B (E.symm i) * W (E.symm k)) *
      ((∏ t, Real.sqrt G * B ((E.symm i).succAbove t)) *
        ∏ t, Real.sqrt G * W ((E.symm k).succAbove t)) := by
    have hle := X.integral_centeredCofactorBirth_norm_le_of_budget Y j hX hY hXY hζX hζY hM hΓ
      a h (fun _ => none) (fun _ => none) b w (Or.inr ⟨fun _ => rfl, fun _ => rfl⟩)
      hp.symm (E.symm i) (E.symm k)
    dsimp only at hle
    simp only [show (finCongr hp.symm) = E from rfl, hPlain, hi, hk, hlines, norm_one, one_mul,
      item5CenteredLegCost, Function.comp_apply, Option.elim_none] at hle
    simpa only [atom, rel, G, B, W, hi, hk] using hle
  have hs : 0 ≤ s := (div_pos D.shell.dStar.property (by positivity)).le
  have hG : 0 ≤ G := by unfold G; positivity
  have hG' : G ≤ U * cΓ * s := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (max_le hUX hUY) hΓ) hs
  have hrel : 0 ≤ rel := add_nonneg (mul_nonneg (norm_nonneg _) hd) (norm_nonneg _)
  have hpow : (Real.sqrt G) ^ p * (Real.sqrt G) ^ p = G ^ p := by
    rw [← mul_pow, Real.mul_self_sqrt hG]
  have hprod :
      (rel * (cΓ * s) * B (E.symm i) * W (E.symm k)) *
        ((∏ t, Real.sqrt G * B ((E.symm i).succAbove t)) *
          ∏ t, Real.sqrt G * W ((E.symm k).succAbove t)) =
        (rel * (cΓ * s) * G ^ p) * ((∏ t, B t) * ∏ t, W t) := by
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc
      _ = (rel * (cΓ * s) * ((Real.sqrt G) ^ p * (Real.sqrt G) ^ p)) *
          ((B (E.symm i) * ∏ t, B ((E.symm i).succAbove t)) *
            (W (E.symm k) * ∏ t, W ((E.symm k).succAbove t))) := by ac_rfl
      _ = _ := by rw [hpow, ← Fin.prod_univ_succAbove B, ← Fin.prod_univ_succAbove W]
  have hpq : p + 1 = q := by omega
  have hprice : rel * (cΓ * s) * G ^ p ≤ activity * (U * cΓ * s) ^ q := by
    have hbase : cΓ * s ≤ U * cΓ * s := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hU hΓ) hs
    calc
      _ ≤ (activity * (U * cΓ * s)) * (U * cΓ * s) ^ p :=
        mul_le_mul (mul_le_mul hact hbase (mul_nonneg hΓ hs) (hrel.trans hact))
          (pow_le_pow_left₀ hG hG' _) (pow_nonneg hG _)
          (mul_nonneg (hrel.trans hact) (by positivity))
      _ = _ := by rw [← hpq, pow_succ]; ring
  obtain ⟨ε, hε⟩ := a.wickSign_is_unit_sign
  rw [hfactor, norm_mul, norm_mul, norm_mul, norm_mul, hε,
    firstTree_unitSign_norm, firstTree_unitSign_norm, one_mul, one_mul]
  change ‖jetKernelOneStepDatumNormalization a‖ * (‖atom‖ * renormalizedExternalExtractionCost n) ≤ _
  rw [renormalizedExternalExtractionCost_eq_one, mul_one]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [hprod] at hatom
  change ‖atom‖ ≤ _
  refine hatom.trans ?_
  let Mb (i : Fin (q - h.1.val.toList.length)) :=
    s ^ (b (contractionResidualBlack h.2.val i)).1.2.order
  let Mw (i : Fin (q - h.1.val.toList.length)) :=
    s ^ (w (contractionResidualWhite h.2.val i)).1.2.order
  rw [show (∏ t, B t) = ∏ t, Mb t from E.prod_comp Mb,
    show (∏ t, W t) = ∏ t, Mw t from E.prod_comp Mw]
  exact mul_le_mul_of_nonneg_right hprice
    (mul_nonneg (Finset.prod_nonneg fun _ _ => pow_nonneg hs _)
      (Finset.prod_nonneg fun _ _ => pow_nonneg hs _))

end TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress
