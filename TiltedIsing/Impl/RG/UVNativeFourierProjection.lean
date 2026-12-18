-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVNativeCoordinates
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.FunProp

/-! # Fourier projection of a native pinned UV measure -/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- The projection of the relative pushforward reads the original signed
native phase, with the same momentum selection and ordered-word Haar factor. -/
theorem projectionV2_map_nativePinned {f m : ℕ} (h : 0 < f + m) (L dilation : ℝ)
    (q : Fin f → ℝ × ℝ) (p : Fin m → ℝ × ℝ)
    (μ : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (hμ : μ.variation univ < ⊤)
    (hpin : ∀ᵐ x ∂μ.variation, x (packet8UVNativeAnchor h) = 0) :
    let k := Sum.elim q p
    let phase (x : (Fin f ⊕ Fin m) → ℝ × ℝ) := Complex.exp
      (Complex.I * ((∑ i, ((k i).1 * (dilation * (x i).1) + (k i).2 * (dilation * (x i).2)) : ℝ) : ℂ))
    projectionV2 L q p (μ.map (fun x => packet8UVNativeRelativeCoordinates (fun i => dilation • x i))) =
      if (∑ i, q i) + (∑ j, p j) = 0 then
        (f.factorial : ℂ) * (L : ℂ)^2 / (L : ℂ)^(2*f) *
          ((∫ᵛ x, (phase x).re ∂•μ) + Complex.I * (∫ᵛ x, (phase x).im ∂•μ))
      else 0 := by
  intro k phase
  let π : ((Fin f ⊕ Fin m) → ℝ × ℝ) → RelV2 (f + m) :=
    fun x => packet8UVNativeRelativeCoordinates (fun i => dilation • x i)
  let k' := Fin.addCases (motive := fun (_ : Fin (f + m)) => ℝ × ℝ) q p
  let phase' (x : RelV2 (f + m)) := Complex.exp
    (Complex.I * ((∑ i, ((k' i).1 * (posV2 x i).1 + (k' i).2 * (posV2 x i).2) : ℝ) : ℂ))
  have hπ : Continuous π := by
    apply continuous_pi
    intro i
    change Continuous (fun x : (Fin f ⊕ Fin m) → ℝ × ℝ =>
      dilation • x (packet8UVNativeRelativeSlot i))
    exact (continuous_apply (packet8UVNativeRelativeSlot i)).const_smul dilation
  have hpos (i : Fin (f + m)) : Continuous (fun x : RelV2 (f + m) => posV2 x i) := by
    unfold posV2
    split
    · exact continuous_const
    · exact continuous_apply _
  have hc : Continuous phase' := by
    unfold phase'
    fun_prop
  have hnorm (x : RelV2 (f + m)) : ‖phase' x‖ = 1 := by
    unfold phase'
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have he : ∀ᵐ x ∂μ.variation, phase' (π x) = phase x := by
    filter_upwards [hpin] with x hx
    have hk (i : Fin f ⊕ Fin m) : k' (finSumFinEquiv i) = k i := by
      cases i <;> simp [k, k']
    unfold phase' phase
    apply congrArg (fun z : ℝ => Complex.exp (Complex.I * (z : ℂ)))
    apply Fintype.sum_equiv finSumFinEquiv.symm
    intro i
    have hx' : (fun j => dilation • x j) (packet8UVNativeAnchor h) = 0 := by
      simp [hx]
    change _ = _
    rw [show posV2 (π x) i = dilation • x (finSumFinEquiv.symm i) from
      packet8UVNativeRelativeCoordinates_posV2 h _ hx' i]
    have hi := hk (finSumFinEquiv.symm i)
    rw [Equiv.apply_symm_apply] at hi
    rw [hi]
    rfl
  have hread (a : ℂ → ℝ) (ha : Continuous a) (hbound : ∀ z, |a z| ≤ ‖z‖) :
      (∫ᵛ x, a (phase' x) ∂•(μ.map π)) = ∫ᵛ x, a (phase x) ∂•μ := by
    letI : IsFiniteMeasure μ.variation := ⟨hμ⟩
    have htest : Continuous (fun x => a (phase' x)) := ha.comp hc
    have hintegrable : μ.Integrable (fun x => a (phase' (π x))) :=
      Integrable.of_bound (htest.comp hπ).aestronglyMeasurable 1 (Eventually.of_forall fun x =>
        (Real.norm_eq_abs _).trans_le ((hbound _).trans_eq (hnorm _)))
    rw [VectorMeasure.integral_map hπ.measurable htest.aestronglyMeasurable hintegrable]
    exact VectorMeasure.integral_congr_ae (he.mono fun _ hx => congrArg a hx)
  unfold projectionV2
  dsimp only
  split
  · change _ * ((∫ᵛ x, (phase' x).re ∂•(μ.map π)) +
        Complex.I * (∫ᵛ x, (phase' x).im ∂•(μ.map π))) = _
    rw [hread Complex.re Complex.continuous_re Complex.abs_re_le_norm,
      hread Complex.im Complex.continuous_im Complex.abs_im_le_norm]
  · rfl

end TiltedIsing.Impl.RG.Weak51
