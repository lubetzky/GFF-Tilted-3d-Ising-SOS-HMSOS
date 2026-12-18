-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferJet
public import TiltedIsing.Impl.Reference.LabelledRetainedTranslation
import TiltedIsing.Impl.Reference.LabelledSubsetTorusPair
import all TiltedIsing.Impl.RG.UVNativeCellFourier

/-! # Reanchoring a receiving test with marked transfers -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The inverse translation character is the positive Fourier test of
the periodic source index. The half-integer shifts of both fields cancel. -/
theorem finiteWindowTransferCharacter_inv_eq_fourier (T : ℝ) (x : ℝ × ℝ) (q : ℤ × ℤ) :
    (finiteWindowTransferCharacter T x q)⁻¹ =
      Complex.exp (Complex.I * (dot (packet7C3WardPeriodicMode T q) x : ℂ)) := by
  simp only [finiteWindowTransferCharacter, ← Complex.exp_neg]
  congr 1
  simp only [referenceDensityTorusRawFourierPhase, referenceDensityShellMomentum,
    referenceDensityPhysicalModeMomentum, referenceDensityModeCoordinate, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, Prod.fst_neg, Prod.snd_neg, Prod.fst_zero, Prod.snd_zero,
    packet7C3WardPeriodicMode, dot]
  push_cast
  ring

private theorem inverse_transferCharacter_add (T : ℝ) (x z : ℝ × ℝ) (q : ℤ × ℤ) :
    (finiteWindowTransferCharacter T (x + z) q)⁻¹ =
      (finiteWindowTransferCharacter T x q)⁻¹ * (finiteWindowTransferCharacter T z q)⁻¹ := by
  simp only [finiteWindowTransferCharacter_inv_eq_fourier, ← Complex.exp_add]
  congr 1
  simp only [dot, Prod.fst_add, Prod.snd_add]
  push_cast
  ring

private theorem inverse_transferCharacter_image (T : ℝ) (hT : 0 < T) (x : ℝ × ℝ)
    (q k : ℤ × ℤ) :
    (finiteWindowTransferCharacter T (x + referenceUV_imageDisplacement T k) q)⁻¹ =
      (finiteWindowTransferCharacter T x q)⁻¹ := by
  simp only [finiteWindowTransferCharacter_inv_eq_fourier]
  exact source_shift T hT q k x

/-- With the transfer conservation condition, the combined receiving
field coordinate and periodic source test is invariant under common
translation. The source test uses the inverse character of each slot. -/
theorem finiteWindowTransferTest_translate (c L T : ℝ) (a : ℂ)
    (u : Finset (Fin (4*irDim c L))) {n m : ℕ}
    (β : Fin n → Bool × Bool) (dirs : Fin n → List (ℝ × ℝ)) (q : Fin m → ℤ × ℤ)
    (x : (Fin n ⊕ Fin m) → ℝ × ℝ) (z : ℝ × ℝ)
    (h : (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) =
      ∏ l, finiteWindowTransferCharacter T z (q l)) :
    let F (y : (Fin n ⊕ Fin m) → ℝ × ℝ) :=
      nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord u) β dirs (y ∘ Sum.inl) *
        ∏ l, (finiteWindowTransferCharacter T (y (.inr l)) (q l))⁻¹
    F (fun l => x l + z) = F x := by
  intro F
  have hf := nativeOrdinaryLabelledRetainedRead_coord_translate c L T a u n β dirs (x ∘ Sum.inl) z
  change nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord u) β dirs
      (fun l => x (.inl l) + z) = _ at hf
  change nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord u) β dirs
    (fun l => x (.inl l) + z) * _ = _
  rw [hf, h]
  simp only [F, inverse_transferCharacter_add, Finset.prod_mul_distrib]
  simp only [Finset.prod_inv_distrib]
  have hne : (∏ l, finiteWindowTransferCharacter T z (q l)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ => Complex.exp_ne_zero _
  let P := ∏ l, finiteWindowTransferCharacter T z (q l)
  let V := nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord u) β dirs (x ∘ Sum.inl)
  let G := (∏ l, finiteWindowTransferCharacter T (x (.inr l)) (q l))⁻¹
  change (P * V) * (G * P⁻¹) = V * G
  calc
    _ = (P * P⁻¹) * (V * G) := by ring
    _ = V * G := by rw [mul_inv_cancel₀ hne, one_mul]

private theorem transferTest_image (c L T : ℝ) (hT : 0 < T) (a : ℂ)
    (u : Finset (Fin (4*irDim c L))) {n m : ℕ}
    (β : Fin n → Bool × Bool) (dirs : Fin n → List (ℝ × ℝ)) (q : Fin m → ℤ × ℤ)
    (x : (Fin n ⊕ Fin m) → ℝ × ℝ) (k : (Fin n ⊕ Fin m) → ℤ × ℤ) :
    let F (y : (Fin n ⊕ Fin m) → ℝ × ℝ) :=
      nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord u) β dirs (y ∘ Sum.inl) *
        ∏ l, (finiteWindowTransferCharacter T (y (.inr l)) (q l))⁻¹
    F (fun l => x l + referenceUV_imageDisplacement T (k l)) =
      referenceUV_liftSign k * F x := by
  intro F
  unfold F nativeOrdinaryLabelledRetainedRead
  simp only [Function.comp_apply, nativeOrdinaryOccurrenceJet_add_image c L T hT,
    inverse_transferCharacter_image T hT]
  rw [AlternatingMap.map_smul_univ, map_smul, smul_eq_mul, mul_assoc]
  rfl

/-- Reanchoring a tested marked word preserves its signed readout on a
transfer-conserving coordinate. The wrap sign includes every retained
fermionic occurrence, and both source positions use periodic images. -/
theorem finiteWindowTransferTest_wrapReanchor (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (u : Finset (Fin (4*irDim c L))) {n m : ℕ}
    (β : Fin n → Bool × Bool) (dirs : Fin n → List (ℝ × ℝ)) (q : Fin m → ℤ × ℤ)
    (x : (Fin n ⊕ Fin m) → ℝ × ℝ) (anchor : Fin n ⊕ Fin m)
    (h : ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) =
      ∏ l, finiteWindowTransferCharacter T z (q l)) :
    let F (y : (Fin n ⊕ Fin m) → ℝ × ℝ) :=
      nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord u) β dirs (y ∘ Sum.inl) *
        ∏ l, (finiteWindowTransferCharacter T (y (.inr l)) (q l))⁻¹
    referenceUV_liftSign (referenceUV_wrapImages T anchor x) *
      F (referenceUV_wrapReanchor T anchor x) = F x := by
  intro F
  let k := referenceUV_wrapImages T anchor x
  let y (l : Fin n ⊕ Fin m) := x l + -x anchor
  have he : referenceUV_wrapReanchor T anchor x =
      fun l => y l + referenceUV_imageDisplacement T (k l) := by
    funext l
    simpa only [y, sub_eq_add_neg, k, referenceUV_wrapImages] using referenceUV_wrapReanchor_apply_eq_add_image T anchor x l
  have him := transferTest_image c L T Fact.out a u β dirs q y k
  have ht := finiteWindowTransferTest_translate c L T a u β dirs q x (-x anchor) (h _)
  change F (fun l => y l + referenceUV_imageDisplacement T (k l)) = referenceUV_liftSign k * F y at him
  change F y = F x at ht
  change referenceUV_liftSign k * F (referenceUV_wrapReanchor T anchor x) = F x
  rw [he, him, ht, ← mul_assoc, ← pow_two]
  have hSign : (referenceUV_liftSign k)^2 = 1 := by
    simp only [referenceUV_liftSign, ← Finset.prod_pow]
    exact Finset.prod_eq_one fun l _ => referenceUV_imageSign_sq _
  rw [hSign, one_mul]

/-- A fixed-transfer test is measurable and bounded by the same
bound as its exterior coordinate. -/
theorem finiteWindowTransferTest_measurable_bounded (c L T : ℝ) (a : ℂ)
    (u : Finset (Fin (4*irDim c L))) {n m : ℕ}
    (β : Fin n → Bool × Bool) (dirs : Fin n → List (ℝ × ℝ)) (q : Fin m → ℤ × ℤ) :
    let F (y : (Fin n ⊕ Fin m) → ℝ × ℝ) :=
      nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord u) β dirs (y ∘ Sum.inl) *
        ∏ l, (finiteWindowTransferCharacter T (y (.inr l)) (q l))⁻¹
    Measurable F ∧ ∃ B : ℝ, ∀ y, ‖F y‖ ≤ B := by
  intro F
  obtain ⟨hRead, B, hB⟩ :=
    nativeOrdinaryLabelledRetainedRead_measurable_bounded c L T a ((basis _).coord u) β dirs
  refine ⟨?_, B, fun y => ?_⟩
  · refine (hRead.comp (Measurable.of_eval fun _ => measurable_pi_apply _)).mul ?_
    apply Finset.measurable_prod
    intro l _
    simp_rw [finiteWindowTransferCharacter_inv_eq_fourier]
    unfold dot
    fun_prop
  · simp only [F, norm_mul, norm_prod, finiteWindowTransferCharacter_inv_eq_fourier,
      Complex.norm_exp_I_mul_ofReal, Finset.prod_const_one, mul_one]
    exact hB (y ∘ Sum.inl)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
