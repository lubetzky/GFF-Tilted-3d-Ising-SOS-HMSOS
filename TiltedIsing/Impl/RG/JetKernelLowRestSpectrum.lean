-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelLowJetProduct
public import TiltedIsing.Impl.RG.JetKernelFirstSpectralForm
import Mathlib.Tactic

/-!
# Fubini over all remaining low legs

 The measures below are the original finite
spectral measures of the actual fields. Derivative labels multiply their
densities; they do not change the measures. There is one joint integral
for all remaining legs, including atomic and singular spectral measures.
-/

public section
open Classical MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The original product spectral measure on the legs following the anchor. -/
@[expose] noncomputable def JetLowFamily.restMeasure {R : ℝ} {n : ℕ}
    (φ : JetLowFamily R (n + 1)) (α : Fin (n + 1) → Fin 4) :
    Measure (Fin n → ℂ) :=
  Measure.pi (fun i => (φ i.succ (α i.succ)).spectralMeasure)

/-- The total signed quasi-momentum of the remaining legs. -/
@[expose] def jetRestMomentum {n : ℕ} (α : Fin (n + 1) → Fin 4)
    (q : Fin n → ℂ) : ℝ × ℝ :=
  ∑ i, jetSignedCoordinates (α i.succ) (q i)

/-- Relative Fourier phases times the original, jet-multiplied densities. -/
@[expose] noncomputable def JetLowFamily.restIntegrand {R : ℝ} {n : ℕ}
    (φ : JetLowFamily R (n + 1)) (a : Fin (n + 1) → JetLeg)
    (z : RGAnchoredPositionTuple n) (q : Fin n → ℂ) : ℂ :=
  ∏ i, Complex.exp (Complex.I *
    ((jetLabelSign (a i.succ).1 *
      momentumPairing ((q i).re, (q i).im) (rgIntegerDisplacement (z.val i.succ))) : ℂ)) *
    ((φ i.succ (a i.succ).1).jet (a i.succ).2).density (q i)

/-- An integrable dominating function independent of all positions. -/
@[expose] noncomputable def JetLowFamily.restMajorant {R : ℝ} {n : ℕ}
    (φ : JetLowFamily R (n + 1)) (a : Fin (n + 1) → JetLeg)
    (q : Fin n → ℂ) : ℝ :=
  ∏ i, ‖((φ i.succ (a i.succ).1).jet (a i.succ).2).density (q i)‖

/-- The product density has finite absolute mass before any Fubini exchange. -/
theorem JetLowFamily.restMajorant_integrable {R : ℝ} {n : ℕ}
    (φ : JetLowFamily R (n + 1)) (a : Fin (n + 1) → JetLeg) :
    Integrable (φ.restMajorant a) (φ.restMeasure (fun i => (a i).1)) := by
  letI : ∀ i : Fin n, IsFiniteMeasure (φ i.succ (a i.succ).1).spectralMeasure :=
    fun i => (φ i.succ (a i.succ).1).finite
  unfold restMajorant restMeasure
  apply Integrable.fintype_prod
    (f := fun i : Fin n => fun q : ℂ =>
      ‖((φ i.succ (a i.succ).1).jet (a i.succ).2).density q‖)
  intro i
  have h := ((φ i.succ (a i.succ).1).jet (a i.succ).2).density_integrable.norm
  rwa [JetLowFunction.jet_spectralMeasure] at h

/-- All relative-position phases have modulus one. -/
theorem JetLowFamily.restIntegrand_norm {R : ℝ} {n : ℕ}
    (φ : JetLowFamily R (n + 1)) (a : Fin (n + 1) → JetLeg)
    (z : RGAnchoredPositionTuple n) (q : Fin n → ℂ) :
    ‖φ.restIntegrand a z q‖ = φ.restMajorant a q := by
  simp [restIntegrand, restMajorant, norm_prod, norm_mul, Complex.norm_exp]

/-- Joint measurability needs only the actual integrable densities. -/
theorem JetLowFamily.restIntegrand_aestronglyMeasurable {R : ℝ} {n : ℕ}
    (φ : JetLowFamily R (n + 1)) (a : Fin (n + 1) → JetLeg)
    (z : RGAnchoredPositionTuple n) :
    AEStronglyMeasurable (φ.restIntegrand a z)
      (φ.restMeasure (fun i => (a i).1)) := by
  letI : ∀ i : Fin n, IsFiniteMeasure (φ i.succ (a i.succ).1).spectralMeasure :=
    fun i => (φ i.succ (a i.succ).1).finite
  apply Finset.aestronglyMeasurable_fun_prod
  intro i _
  have hd := ((φ i.succ (a i.succ).1).jet (a i.succ).2).density_integrable.aestronglyMeasurable
  rw [JetLowFunction.jet_spectralMeasure] at hd
  have hp : Continuous (fun q : Fin n → ℂ =>
      Complex.exp (Complex.I *
        ((jetLabelSign (a i.succ).1 * momentumPairing ((q i).re, (q i).im)
          (rgIntegerDisplacement (z.val i.succ))) : ℂ))) := by
    fun_prop [momentumPairing, sourceMomentumDot]
  exact hp.aestronglyMeasurable.mul (hd.comp_quasiMeasurePreserving
    (MeasureTheory.Measure.quasiMeasurePreserving_eval _ i))

/-- Fubini identifies the product of the actual remaining fields with
one joint spectral integral in anchor-relative coordinates. -/
theorem JetLowFamily.rest_product_eq_spectralRest {R : ℝ} {n : ℕ}
    (φ : JetLowFamily R (n + 1)) (a : Fin (n + 1) → JetLeg)
    (x : Fin (n + 1) → ℤ × ℤ) :
    (∏ i : Fin n, φ.jetValue i.succ (a i.succ) (x i.succ)) =
      jetSpectralRest n (jetRestMomentum (fun i => (a i).1))
        (φ.restMeasure (fun i => (a i).1)) (φ.restIntegrand a) x := by
  have hh := JetLowFamily.jetValue_prod_eq_integral
    (fun i : Fin n => φ i.succ) (fun i => a i.succ) (fun i => x i.succ)
  change (∏ i, JetLowFamily.jetValue (fun j : Fin n => φ j.succ) i (a i.succ) (x i.succ)) = _
  rw [hh]
  unfold jetSpectralRest
  apply integral_congr_ae
  filter_upwards with q
  simp only [JetLowFunction.jet_density, jetSpectralRest, restIntegrand, restMeasure,
    jetRestMomentum, momentumPairing, sourceMomentumDot, jetSignedCoordinates,
    rgIntegerDisplacement, Prod.fst_sum, Prod.snd_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib, Complex.ofReal_sum, Finset.mul_sum,
    Complex.exp_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  change Complex.exp _ * _ = (Complex.exp _ * (Complex.exp _ * _))
  simp only [← mul_assoc, ← Complex.exp_add]
  congr 2
  simp [jetPositionAnchorEquiv, real_inner_eq_re_inner ℂ, rgIntegerDisplacement,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  push_cast
  ring

/-- The actual ordered low-field sector is the first Fourier series
paired with all remaining spectral measures. Absolute mass is supplied
by the product densities, without extra assumptions on those fields. -/
theorem JetKernel.sectorForm_lowRest_pairing {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) {R : ℝ} (n : ℕ) (φ : JetLowFamily R (n + 1))
    (a : Fin (n + 1) → JetLeg)
    (hK : Summable (fun z : RGAnchoredPositionTuple n => ‖K.value (n + 1) a z.val‖))
    (hφ : Summable (fun b => ‖φ.jetValue 0 (a 0) b‖)) :
    K.sectorForm n a (fun b => φ.jetValue 0 (a 0) b)
      (fun x => ∏ i : Fin n, φ.jetValue i.succ (a i.succ) (x i.succ)) =
    ∫ q, jetLatticeFourier (fun b => φ.jetValue 0 (a 0) b)
        (-(jetWordMomentum p a + jetRestMomentum (fun i => (a i).1) q)) *
      (∑' z : RGAnchoredPositionTuple n,
        K.value (n + 1) a z.val * φ.restIntegrand a z q)
      ∂φ.restMeasure (fun i => (a i).1) := by
  have he : (fun x => ∏ i : Fin n, φ.jetValue i.succ (a i.succ) (x i.succ)) =
      jetSpectralRest n (jetRestMomentum (fun i => (a i).1))
        (φ.restMeasure (fun i => (a i).1)) (φ.restIntegrand a) :=
    funext (φ.rest_product_eq_spectralRest a)
  rw [he]
  apply K.sectorForm_firstFourier_pairing n a hK _ hφ _ ?_
    _ _ (φ.restIntegrand_aestronglyMeasurable a) _ (φ.restMajorant_integrable a)
  · intro z
    exact Filter.Eventually.of_forall (fun q => (φ.restIntegrand_norm a z q).le)
  · fun_prop [jetRestMomentum, jetSignedCoordinates]

end TiltedIsing.Impl.RG
