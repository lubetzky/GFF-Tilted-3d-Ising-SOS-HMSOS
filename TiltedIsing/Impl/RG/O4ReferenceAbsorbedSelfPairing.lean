-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceAbsorbedTorusMass
public import TiltedIsing.Impl.RG.O4ReferenceAbsorbedShellResidualGram
public import TiltedIsing.Impl.RG.ReferenceUVTorusBilinearRepin
import all TiltedIsing.Impl.RG.ReferenceUVTorusWrapCocycle
import TiltedIsing.Impl.RG.ReferenceUVTorusProjectedPairing
import TiltedIsing.Impl.RG.ReferenceUVTorusBilinearFourierFamily
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusShellTwist
import Mathlib.Tactic

/-! # Pinning the phased determinant of an absorbed self-contraction -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

private theorem o4WrappedCoefficient_pair_complex
    {f q : ℕ} (L : ℝ) [Fact (0 < L)] (j : Fin f ⊕ Fin q)
    (μ : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (T : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ) (hT : Measurable T)
    (K : ℝ) (hK : ∀ x, ‖T x‖ ≤ K)
    (hInv : ∀ x t a, T (fun i => x i + t + referenceUV_imageDisplacement L (a i)) =
      referenceUV_liftSign a * T x) :
    (∫ᵛ x, T x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_wrappedCoefficientReanchor L j μ]) =
      ∫ᵛ x, T x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  classical
  let B := ContinuousLinearMap.mul ℝ ℂ
  let S := referenceUV_positiveWrap L j
  let p := referenceUV_wrapReanchor L j
  let g := T ∘ p
  let G := S.piecewise g (-g)
  let η := μ.restrict S - μ.restrict Sᶜ
  have hp : Measurable p := referenceUV_wrapReanchor_measurable L j
  have hs : MeasurableSet S := referenceUV_positiveWrap_measurable L j
  have hg : Measurable g := hT.comp hp
  have hI (τ : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
      [IsFiniteMeasure τ.variation] : τ.Integrable g :=
    Integrable.of_bound hg.aestronglyMeasurable K (Filter.Eventually.of_forall fun x => hK (p x))
  have : IsFiniteMeasure η.variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hG : G = T := by
    funext x
    have he : p x = fun i => x i + (-x j) +
        referenceUV_imageDisplacement L (referenceUV_wrapImages L j x i) := by
      funext i
      exact (referenceUV_wrapReanchor_apply_eq_add_image L j x i).trans (by rw [sub_eq_add_neg]; rfl)
    have hsign := hInv x (-x j) (referenceUV_wrapImages L j x)
    rw [← he] at hsign
    by_cases hx : x ∈ S
    · have hpos : referenceUV_liftSign (referenceUV_wrapImages L j x) = 1 := hx
      change S.piecewise g (-g) x = T x
      rw [Set.piecewise_eq_of_mem _ _ _ hx]
      simpa only [g, Function.comp_apply, hpos, one_mul] using hsign
    · have hneg : referenceUV_liftSign (referenceUV_wrapImages L j x) = -1 :=
        (referenceUV_wrapSign_one_or_neg_one _).resolve_left hx
      simp only [G, Set.piecewise_eq_of_notMem S g (-g) hx, Pi.neg_apply,
        g, Function.comp_apply, hsign, hneg, neg_mul, one_mul, neg_neg]
  change (∫ᵛ x, T x ∂[B;η.map p]) = ∫ᵛ x, T x ∂[B;μ]
  rw [VectorMeasure.integral_map hp hT.aestronglyMeasurable (hI η)]
  change (∫ᵛ x, g x ∂[B;μ.restrict S - μ.restrict Sᶜ]) = _
  have hGi : μ.Integrable G := by
    rw [hG]
    exact Integrable.of_bound hT.aestronglyMeasurable K (Filter.Eventually.of_forall hK)
  rw [VectorMeasure.integral_sub_vectorMeasure (hI _) (hI _),
    ← hG, ← VectorMeasure.setIntegral_add_compl hs hGi,
    VectorMeasure.setIntegral_congr_fun (show Set.EqOn G g S from fun x hx =>
      Set.piecewise_eq_of_mem _ _ _ hx),
    VectorMeasure.setIntegral_congr_fun (show Set.EqOn G (-g) Sᶜ from fun x hx =>
      Set.piecewise_eq_of_notMem _ _ _ hx), VectorMeasure.integral_neg, sub_eq_add_neg]

/-- A bounded complex test with the fermion translation character
factors exactly the common Haar area out of the restored coefficient.
The slot degree, both chiralities and the cutoff stay unchanged. -/
theorem o4RestoredBilinearCoefficient_pair_eq_area_mul_pinned
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : ReferenceUVBilinearChiralities q) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (j : Fin f ⊕ Fin q)
    (T : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ) (hT : Measurable T)
    (K : ℝ) (hK : ∀ x, ‖T x‖ ≤ K)
    (hInv : ∀ x t a, T (fun i => x i + t + referenceUV_imageDisplacement L (a i)) =
      referenceUV_liftSign a * T x) :
    (∫ᵛ x, T x ∂[ContinuousLinearMap.mul ℝ ℂ;
      referenceUV_torusRestoredBilinearCoefficient (r := r) L hL v χ α M h n j]) =
      (L : ℂ)^2 * ∫ᵛ x, T x ∂[ContinuousLinearMap.mul ℝ ℂ;
        referenceUV_torusBilinearCoefficient (r := r) L hL v χ α M h n j] := by
  let μ := referenceUV_torusRestoredBilinearCoefficient (r := r) L hL v χ α M h n j
  let ν := referenceUV_torusBilinearCoefficient (r := r) L hL v χ α M h n j
  letI : IsFiniteMeasure μ.variation :=
    referenceUV_torusRestoredBilinearCoefficient_finiteVariation L hL v hv χ α M h n j
  change (∫ᵛ x, T x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
    (L : ℂ)^2 * ∫ᵛ x, T x ∂[ContinuousLinearMap.mul ℝ ℂ; ν]
  rw [← o4WrappedCoefficient_pair_complex L j μ T hT K hK hInv,
    referenceUV_torusRestoredBilinearCoefficient_wrapped_eq_pinned L hL v hv χ α M h n j j,
    ← Complex.ofReal_pow, referenceUV_pair_real_smul_vectorMeasure]

/-- Rows and columns account for all contracted slots; the single
Fourier phase accounts for the remaining black and white slots.
This gives the exact signed change of lifts for a self-contraction. -/
theorem o4AbsorbedSelfDeterminant_image_character {m f q : ℕ}
    (L : ℝ) (hL : 0 < L) (N : ℕ) (h : ℤ) (z : ℂ) (p : ℤ × ℤ)
    (ω η : Fin m → Bool) (e : (Fin m ⊕ Fin m) ⊕ Fin 2 ≃ Fin f)
    (x : (Fin f ⊕ Fin q) → ℝ × ℝ) (t : ℝ × ℝ)
    (a : (Fin f ⊕ Fin q) → ℤ × ℤ) :
    let b i := Sum.inl (e (.inl (.inl i)))
    let w i := Sum.inl (e (.inl (.inr i)))
    let u (i : Fin 2) := Sum.inl (e (.inr i))
    let T (y : (Fin f ⊕ Fin q) → ℝ × ℝ) :=
      Complex.exp (referenceDensityTorusRawFourierPhase L p (y (u 0)-y (u 1))) *
        (o4SpatialAbsorbedOccurrenceCovariance L hL N h z ω η (y ∘ b) (y ∘ w)).det
    T (fun i => x i + t + referenceUV_imageDisplacement L (a i)) =
      referenceUV_liftSign a * T x := by
  intro b w u T
  let σ := fun i => referenceDensityTorusImageSign (a i)
  let y := fun i => x i + t + referenceUV_imageDisplacement L (a i)
  let A := o4SpatialAbsorbedOccurrenceCovariance L hL N h z ω η (x ∘ b) (x ∘ w)
  have hd (i k : Fin f ⊕ Fin q) :
      y i - y k = x i - x k + referenceUV_imageDisplacement L (a i - a k) := by
    rw [imageDisplacement_sub]
    unfold y
    abel
  have he : o4SpatialAbsorbedOccurrenceCovariance L hL N h z ω η (y ∘ b) (y ∘ w) =
      Matrix.of (fun i k => (σ (b i) * A i k) * σ (w k)) := by
    ext i k
    simp only [A, o4SpatialAbsorbedOccurrenceCovariance, Matrix.of_apply, Function.comp_apply, hd]
    by_cases hχ : ω i = η k
    · simp only [hχ, ite_true, referenceUV_imageDisplacement, o4SpatialWeightedShellKernel_add_image,
        imageSign_sub, σ]
      ring
    · simp [hχ]
  have hdet :
      (o4SpatialAbsorbedOccurrenceCovariance L hL N h z ω η (y ∘ b) (y ∘ w)).det =
        (∏ i, σ (b i)) * (∏ i, σ (w i)) * A.det := by
    rw [he, show (Matrix.of (fun i k : Fin m => (σ (b i) * A i k) * σ (w k))) =
        Matrix.of (fun i k => σ (w k) * (Matrix.of (fun i k => σ (b i)*A i k)) i k) by
      ext i k
      simp only [Matrix.of_apply, mul_comm (σ (w k))]]
    rw [Matrix.det_mul_row, Matrix.det_mul_column]
    ring
  have hphase : Complex.exp (referenceDensityTorusRawFourierPhase L p (y (u 0)-y (u 1))) =
      (σ (u 0)*σ (u 1)) *
        Complex.exp (referenceDensityTorusRawFourierPhase L p (x (u 0)-x (u 1))) := by
    rw [hd, referenceUV_imageDisplacement, referenceTorus_rawPhase_add_image L hL, imageSign_sub]
  have hsign : referenceUV_liftSign a =
      ((∏ i, σ (b i)) * ∏ i, σ (w i)) * (σ (u 0)*σ (u 1)) := by
    rw [referenceUV_liftSign, ← e.prod_comp]
    simp only [Fintype.prod_sum_type, Fin.prod_univ_two, b, w, u, σ]
  change Complex.exp (referenceDensityTorusRawFourierPhase L p (y (u 0)-y (u 1))) *
    (o4SpatialAbsorbedOccurrenceCovariance L hL N h z ω η (y ∘ b) (y ∘ w)).det =
      referenceUV_liftSign a *
        (Complex.exp (referenceDensityTorusRawFourierPhase L p (x (u 0)-x (u 1))) * A.det)
  rw [hphase, hdet, hsign]
  ring

end TiltedIsing.Impl.RG
