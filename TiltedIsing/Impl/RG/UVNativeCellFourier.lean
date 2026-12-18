-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVNativeCellTransport
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusShellTwist
import Mathlib.Tactic

/-! # Fourier characters of the signed lower-closed UV cell -/

public section

open MeasureTheory Set
open scoped ENNReal
open TiltedIsing.Impl.Reference.GMT20Parameters

namespace TiltedIsing.Impl.RG.Weak51

private noncomputable def character (k x : ℝ × ℝ) : ℂ :=
  Complex.exp (Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ))

private theorem field_shift (L : ℝ) (hL : 0 < L) (n a : ℤ × ℤ) (b : Bool)
    (x : ℝ × ℝ) :
    character (if b then adaptedMode L n else -adaptedMode L n)
        (x + referenceUV_imageDisplacement L a) =
      referenceDensityTorusImageSign a *
        character (if b then adaptedMode L n else -adaptedMode L n) x := by
  have hm : referenceDensityShellMomentum L n = adaptedMode L n := rfl
  have hneg (y : ℝ × ℝ) : character (-adaptedMode L n) y =
      Complex.exp (referenceDensityTorusRawFourierPhase L n y) := by
    simp [character, referenceDensityTorusRawFourierPhase, hm] <;> ring_nf
  have hpos (y : ℝ × ℝ) : character (adaptedMode L n) y =
      Complex.exp (referenceDensityTorusRawFourierPhase L n (-y)) := by
    simp [character, referenceDensityTorusRawFourierPhase, hm] <;> ring_nf
  cases b
  · simp only [Bool.false_eq_true, ite_false, hneg, referenceUV_imageDisplacement]
    exact referenceTorus_rawPhase_add_image L hL n a x
  · simp only [ite_true, hpos, neg_add]
    have he : -referenceUV_imageDisplacement L a = referenceUV_imageDisplacement L (-a) := by
      simp [referenceUV_imageDisplacement]
    rw [he]
    simpa [referenceUV_imageDisplacement, referenceDensityTorusImageSign_neg] using
      referenceTorus_rawPhase_add_image L hL n (-a) (-x)

private theorem source_shift (L : ℝ) (hL : 0 < L) (n a : ℤ × ℤ) (x : ℝ × ℝ) :
    character (2*Real.pi/L*n.1, 2*Real.pi/L*n.2) (x + referenceUV_imageDisplacement L a) =
      character (2*Real.pi/L*n.1, 2*Real.pi/L*n.2) x := by
  unfold character
  rw [show Complex.I * (( (2*Real.pi/L*(n.1 : ℝ)) *
          (x + referenceUV_imageDisplacement L a).1 + (2*Real.pi/L*(n.2 : ℝ)) *
          (x + referenceUV_imageDisplacement L a).2 : ℝ) : ℂ) =
      ((n.1*a.1 + n.2*a.2 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) +
        Complex.I * (((2*Real.pi/L*(n.1 : ℝ)) * x.1 + (2*Real.pi/L*(n.2 : ℝ)) * x.2 : ℝ) : ℂ) by
    have h : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    simp only [referenceUV_imageDisplacement, Prod.fst_add, Prod.snd_add]
    push_cast
    field_simp
    ring]
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

private noncomputable def cellImage {f m : ℕ} (L dilation : ℝ)
    (x : (Fin f ⊕ Fin m) → ℝ × ℝ) (i : Fin f ⊕ Fin m) : ℤ × ℤ :=
  (-⌊dilation * (x i).1 / L + 1/2⌋, -⌊dilation * (x i).2 / L + 1/2⌋)

private theorem signed_phase {f m : ℕ} (h : 0 < f + m) {L : ℝ} (hL : 0 < L)
    (dilation : ℝ) (n : Fin f → ℤ × ℤ) (b : Fin f → Bool) (v : Fin m → ℤ × ℤ)
    (x : (Fin f ⊕ Fin m) → ℝ × ℝ) (hpin : x (packet8UVNativeAnchor h) = 0) :
    let q := fun i => if b i then adaptedMode L (n i) else -adaptedMode L (n i)
    let p : Fin m → ℝ × ℝ := fun i => (2*Real.pi/L*(v i).1, 2*Real.pi/L*(v i).2)
    let k := Sum.elim q p
    let e := finSumFinEquiv (m := f) (n := m)
    (∏ i, character (k i) (posV2 (packet9UVNativeCellMap L dilation x) (e i))) =
      referenceUV_liftSign (cellImage L dilation x) *
        ∏ i, character (k i) (dilation • x i) := by
  intro q p k e
  let y := fun i => dilation • x i + referenceUV_imageDisplacement L (cellImage L dilation x i)
  have hy : y (packet8UVNativeAnchor h) = 0 := by
    norm_num [y, hpin, cellImage, referenceUV_imageDisplacement]
  have he (i : Fin f ⊕ Fin m) :
      posV2 (packet9UVNativeCellMap L dilation x) (e i) = y i := by
    change posV2 (packet8UVNativeRelativeCoordinates y) (e i) = y i
    rw [packet8UVNativeRelativeCoordinates_posV2 h y hy]
    simp [e]
  simp_rw [he]
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  have hf (i : Fin f) : character (k (.inl i)) (y (.inl i)) =
      referenceDensityTorusImageSign (cellImage L dilation x (.inl i)) *
        character (k (.inl i)) (dilation • x (.inl i)) :=
    field_shift L hL (n i) _ (b i) _
  have hs (i : Fin m) : character (k (.inr i)) (y (.inr i)) =
      character (k (.inr i)) (dilation • x (.inr i)) :=
    source_shift L hL (v i) _ _
  simp_rw [hf, hs, Finset.prod_mul_distrib, referenceUV_liftSign, mul_assoc]

/-- Signed lower-closed periodization preserves the projection of a
dilated pinned native coefficient, including on cell boundary atoms. -/
theorem projectionV2_nativeCellMeasure {f m : ℕ} (h : 0 < f + m) {L : ℝ} (hL : 0 < L)
    (dilation : ℝ) (n : Fin f → ℤ × ℤ) (b : Fin f → Bool) (v : Fin m → ℤ × ℤ)
    (μ : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (hμ : μ.variation univ < ⊤)
    (hpin : ∀ᵐ x ∂μ.variation, x (packet8UVNativeAnchor h) = 0) :
    let q := fun i => if b i then adaptedMode L (n i) else -adaptedMode L (n i)
    let p : Fin m → ℝ × ℝ := fun i => (2*Real.pi/L*(v i).1, 2*Real.pi/L*(v i).2)
    projectionV2 L q p (packet9UVNativeCellMeasure L dilation μ) =
      projectionV2 L q p
        (μ.map (fun x => packet8UVNativeRelativeCoordinates (fun i => dilation • x i))) := by
  classical
  intro q p
  let X := (Fin f ⊕ Fin m) → ℝ × ℝ
  let π : X → RelV2 (f + m) := fun x =>
    packet8UVNativeRelativeCoordinates (fun i => dilation • x i)
  let w : X → RelV2 (f + m) := packet9UVNativeCellMap L dilation
  let E : Set X := packet9UVNativeCellPositive L dilation
  let η := μ.restrict E - μ.restrict Eᶜ
  let k := Fin.addCases (motive := fun (_ : Fin (f + m)) => ℝ × ℝ) q p
  let phase (z : RelV2 (f + m)) := Complex.exp
    (Complex.I * ((∑ i, ((k i).1 * (posV2 z i).1 + (k i).2 * (posV2 z i).2)) : ℝ))
  have hπ : Continuous π := by
    apply continuous_pi
    intro i
    exact (continuous_apply (packet8UVNativeRelativeSlot i)).const_smul dilation
  have hw : Measurable w := measurable_packet9UVNativeCellMap L dilation
  have hE : MeasurableSet E := measurableSet_packet9UVNativeCellPositive L dilation
  have hpos (i : Fin (f + m)) : Continuous (fun z : RelV2 (f + m) => posV2 z i) := by
    unfold posV2
    split
    · exact continuous_const
    · exact continuous_apply _
  have hc : Continuous phase := by
    unfold phase
    fun_prop
  have hnorm (z : RelV2 (f + m)) : ‖phase z‖ = 1 := by
    unfold phase
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hprod (z : RelV2 (f + m)) : phase z =
      ∏ i : Fin f ⊕ Fin m, character (Sum.elim q p i) (posV2 z (finSumFinEquiv i)) := by
    unfold phase character
    rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    refine Fintype.prod_equiv finSumFinEquiv.symm _ _ fun i => ?_
    rw [Equiv.apply_symm_apply]
    have hk (i : Fin f ⊕ Fin m) : k (finSumFinEquiv i) = Sum.elim q p i := by
      cases i <;> simp [k]
    rw [← hk, Equiv.apply_symm_apply]
  have hphase : ∀ᵐ x ∂μ.variation, phase (w x) =
      referenceUV_liftSign (cellImage L dilation x) * phase (π x) := by
    filter_upwards [hpin] with x hx
    rw [hprod, hprod]
    change x (packet8UVNativeAnchor h) = 0 at hx
    have hpin' : (fun i => dilation • x i) (packet8UVNativeAnchor h) = 0 := by simp [hx]
    unfold π
    simp_rw [packet8UVNativeRelativeCoordinates_posV2 h (fun i => dilation • x i) hpin',
      Equiv.symm_apply_apply]
    exact signed_phase h hL dilation n b v x hx
  have hsign (x : X) : referenceUV_liftSign (cellImage L dilation x) = 1 ∨
      referenceUV_liftSign (cellImage L dilation x) = -1 := by
    apply sq_eq_one_iff.mp
    simp [referenceUV_liftSign, ← Finset.prod_pow, referenceUV_imageSign_sq]
  let : IsFiniteMeasure μ.variation := ⟨hμ⟩
  have hη : η.variation ≤ μ.variation := by
    refine VectorMeasure.variation_sub_le.trans_eq ?_
    rw [VectorMeasure.variation_restrict hE, VectorMeasure.variation_restrict hE.compl,
      Measure.restrict_add_restrict_compl hE]
  let : IsFiniteMeasure η.variation := isFiniteMeasure_of_le _ hη
  have hread (a : ℂ → ℝ) (ha : Continuous a) (hbound : ∀ z, |a z| ≤ ‖z‖)
      (hneg : ∀ z, a (-z) = -a z) :
      (∫ᵛ z, a (phase z) ∂•(η.map w)) = ∫ᵛ z, a (phase z) ∂•(μ.map π) := by
    let F := a ∘ phase
    have hF : Continuous F := ha.comp hc
    have hI (τ : VectorMeasure X ℂ) [IsFiniteMeasure τ.variation]
        (p : X → RelV2 (f + m)) (hp : Measurable p) : τ.Integrable (F ∘ p) :=
      Integrable.of_bound (hF.measurable.comp hp).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x =>
          (Real.norm_eq_abs _).trans_le ((hbound _).trans_eq (hnorm _)))
    change (∫ᵛ z, F z ∂•(η.map w)) = ∫ᵛ z, F z ∂•(μ.map π)
    rw [VectorMeasure.integral_map hw hF.aestronglyMeasurable (hI η w hw),
      VectorMeasure.integral_map hπ.measurable hF.aestronglyMeasurable (hI μ π hπ.measurable)]
    change (∫ᵛ z, (F ∘ w) z ∂•(μ.restrict E - μ.restrict Eᶜ)) = _
    rw [VectorMeasure.integral_sub_vectorMeasure (hI _ w hw) (hI _ w hw)]
    have hEq (s : Set X) (hs : MeasurableSet s) (a' : ℝ → ℝ)
        (heq : ∀ x ∈ s, referenceUV_liftSign (cellImage L dilation x) = 1 →
          a (phase (π x)) = a' (a (phase (π x))))
        (hneg' : ∀ x ∈ s, referenceUV_liftSign (cellImage L dilation x) = -1 →
          -a (phase (π x)) = a' (a (phase (π x)))) :
        (∫ᵛ z, (F ∘ w) z ∂•(μ.restrict s)) =
          ∫ᵛ z, a' ((F ∘ π) z) ∂•(μ.restrict s) := by
      apply VectorMeasure.integral_congr_ae
      rw [VectorMeasure.variation_restrict hs]
      filter_upwards [ae_mono Measure.restrict_le_self hphase, ae_restrict_mem hs] with x hx hxs
      change a (phase (w x)) = a' (a (phase (π x)))
      rw [hx]
      rcases hsign x with h | h
      · simpa [h] using heq x hxs h
      · simpa [h, hneg] using hneg' x hxs h
    rw [hEq E hE id (by simp) (fun x hx h => by
      have hp : referenceUV_liftSign (cellImage L dilation x) = 1 := hx
      rw [h] at hp
      norm_num at hp),
      hEq Eᶜ hE.compl Neg.neg (fun x hx h => False.elim (hx h)) (by simp)]
    change (∫ᵛ z, (F ∘ π) z ∂•(μ.restrict E)) -
        (∫ᵛ z, (-(F ∘ π)) z ∂•(μ.restrict Eᶜ)) = _
    rw [VectorMeasure.integral_neg, sub_neg_eq_add]
    exact VectorMeasure.setIntegral_add_compl hE (hI μ π hπ.measurable)
  unfold projectionV2
  dsimp only
  split
  · change _ * ((∫ᵛ z, (phase z).re ∂•(η.map w)) +
        Complex.I * (∫ᵛ z, (phase z).im ∂•(η.map w))) =
      _ * ((∫ᵛ z, (phase z).re ∂•(μ.map π)) +
        Complex.I * (∫ᵛ z, (phase z).im ∂•(μ.map π)))
    rw [hread Complex.re Complex.continuous_re Complex.abs_re_le_norm Complex.neg_re,
      hread Complex.im Complex.continuous_im Complex.abs_im_le_norm Complex.neg_im]
  · rfl

end TiltedIsing.Impl.RG.Weak51
