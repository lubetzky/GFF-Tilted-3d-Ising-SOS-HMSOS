-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepMultiplierSlices
public import TiltedIsing.Impl.RG.JetKernelNormSummability
public import TiltedIsing.Impl.RG.InfraredCovarianceFourier
public import Mathlib.MeasureTheory.Integral.Pi
import TiltedIsing.Impl.RG.JetKernelWeights
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! # Spectral representation of a tested Wick product with inherited weights -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

/-- An absolutely summable signed coefficient, including an inherited
kernel and its external slope test, can be taken to momentum space
against the actual differentiated shell lines. The line factors keep
their black-white orientation and inverse-transform normalization.
This supplies the Fourier interchange before imposing momentum routing
for the inherited endpoint (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem coefficientRgReferenceContractedWeight_tsum_eq_integral
    {X E : Type*} [Countable X] [Fintype E]
    (a : X → ℂ) (ha : Summable fun x => ‖a x‖)
    (f : E → Fin 2 → ℂ → ℂ) (w : E → Fin 2)
    (m m' : E → JetMultiIndex) (d : X → E → ℤ × ℤ) :
    let F (e : E) (q : ℂ) :=
      jetLegMultiplier (jetBlackLabel (w e)) (m e) (q.re, q.im) *
        jetLegMultiplier (jetWhiteLabel (w e)) (m' e) (q.re, q.im) * f e (w e) q
    (∀ e, Integrable (F e)) →
    (∑' x, a x * ∏ e, jetShellMultiplierJets (f e) (m e) (m' e) (w e) (d x e)) =
      ∫ q : E → ℂ, (∏ e, F e (q e)) *
        ∑' x, a x * ∏ e, jetShellPhase (jetBlackLabel (w e)) (q e) (jetShellSite (d x e)) := by
  classical
  intro F hF
  let P (x : X) (e : E) (q : ℂ) := jetShellPhase (jetBlackLabel (w e)) q (jetShellSite (d x e))
  let G (x : X) (q : E → ℂ) := a x * ∏ e, P x e (q e) * F e (q e)
  have hP (x : X) (e : E) (q : ℂ) : ‖P x e q‖ = 1 := by
    simp [P, jetShellPhase, Complex.norm_exp]
  have hGF (x : X) (e : E) : Integrable (fun q => P x e q * F e q) := by
    have hc : Continuous (P x e) := by
      unfold P jetShellPhase
      fun_prop
    apply (hF e).norm.mono' (hc.aestronglyMeasurable.mul (hF e).aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun q => by
      change ‖P x e q * F e q‖ ≤ ‖F e q‖
      rw [norm_mul, hP, one_mul]
  have hG (x : X) : Integrable (G x) :=
    (Integrable.fintype_prod (hGF x)).const_mul (a x)
  have hGnorm (x : X) (q : E → ℂ) : ‖G x q‖ = ‖a x‖ * ∏ e, ‖F e (q e)‖ := by
    simp only [G, norm_mul, norm_prod, hP, one_mul]
  have hsum : Summable (fun x => ∫ q : E → ℂ, ‖G x q‖) := by
    simp_rw [hGnorm, integral_const_mul]
    exact ha.mul_right (∫ q : E → ℂ, ∏ e, ‖F e (q e)‖)
  have hpoint (x : X) :
      (∫ q : E → ℂ, G x q) =
        a x * ∏ e, jetShellMultiplierJets (f e) (m e) (m' e) (w e) (d x e) := by
    unfold G
    rw [integral_const_mul, integral_fintype_prod_volume_eq_prod (E := fun _ : E => ℂ)
      (fun e q => P x e q * F e q)]
    rfl
  simp_rw [← hpoint]
  rw [integral_tsum_of_summable_integral_norm hG hsum]
  apply integral_congr_ae
  filter_upwards with q
  rw [← tsum_mul_left]
  apply tsum_congr
  intro x
  dsimp only [G]
  rw [Finset.prod_mul_distrib]
  ring

/-- A finite weighted inherited endpoint supplies the summable signed
first-moment weight for the spectral interchange. The first moment is
the physical momentum pairing with the displacement between the tested
fields. The complete ordered word and both shell jet factors remain in
the identity (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem JetKernel.FiniteAt.contractedSlopeWeight_tsum_eq_integral
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s : ℝ} (hK : K.FiniteAt κ ρ s)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (n : ℕ) (α : Fin (n + 2) → JetLeg) (i j : Fin (n + 2)) (u : ℝ × ℝ)
    {E : Type*} [Fintype E] (f : E → Fin 2 → ℂ → ℂ) (w : E → Fin 2)
    (m m' : E → JetMultiIndex) (black white : E → Fin (n + 2)) :
    let F (e : E) (q : ℂ) :=
      jetLegMultiplier (jetBlackLabel (w e)) (m e) (q.re, q.im) *
        jetLegMultiplier (jetWhiteLabel (w e)) (m' e) (q.re, q.im) * f e (w e) q
    let a (x : RGAnchoredPositionTuple (n + 1)) :=
      K.value (n + 2) α x.val *
        (-Complex.I * (momentumPairing u (rgIntegerDisplacement (x.val j - x.val i)) : ℂ))
    let d (x : RGAnchoredPositionTuple (n + 1)) e := x.val (black e) - x.val (white e)
    (∀ e, Integrable (F e)) →
    (∑' x, a x * ∏ e, jetShellMultiplierJets (f e) (m e) (m' e) (w e) (d x e)) =
      ∫ q : E → ℂ, (∏ e, F e (q e)) *
        ∑' x, a x * ∏ e, jetShellPhase (jetBlackLabel (w e)) (q e) (jetShellSite (d x e)) := by
  intro F a d hF
  apply coefficientRgReferenceContractedWeight_tsum_eq_integral a ?_ f w m m' d hF
  obtain ⟨C, hC, hmoment⟩ := jetPositionWeight_scale_moment κ hκ
  have hw := (hK.weighted_summable hρ hs n α).mul_left
    (2 * ‖u‖ * (C / (s / 2)) / s ^ jetWordOrder α)
  apply hw.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro x
  let v := rgIntegerDisplacement (x.val j - x.val i)
  have hdiam : ‖v‖ ≤ jetPositionDiameter x.val := by
    change (‖v‖₊ : ℝ) ≤ _
    exact_mod_cast (Finset.le_sup (f := fun ij : Fin (n + 2) × Fin (n + 2) =>
      ‖rgIntegerDisplacement (x.val ij.1 - x.val ij.2)‖₊) (Finset.mem_univ (j, i)))
  have hpair : |momentumPairing u v| ≤ 2 * ‖u‖ * ‖v‖ := by
    have h₁ : |u.1| * |v.1| ≤ ‖u‖ * ‖v‖ :=
      mul_le_mul (norm_fst_le u) (norm_fst_le v) (abs_nonneg _) (norm_nonneg _)
    have h₂ : |u.2| * |v.2| ≤ ‖u‖ * ‖v‖ :=
      mul_le_mul (norm_snd_le u) (norm_snd_le v) (abs_nonneg _) (norm_nonneg _)
    simp only [momentumPairing]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    linarith
  have ht : 0 < s / 2 := half_pos hs
  have hweight : 1 ≤ jetPositionWeight κ (s / 2) x.val :=
    Real.one_le_exp (mul_nonneg hκ.le (Real.sqrt_nonneg _))
  have hdiam' : (jetPositionDiameter x.val : ℝ) ≤ C / (s / 2) * jetPositionWeight κ s x.val := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ht, mul_comm _ (s / 2)]
    have h := hmoment s (s / 2) hs ht.le (by linarith) (n + 2) x.val 1 (by decide)
    rw [pow_one] at h
    exact (le_mul_of_one_le_right (by positivity) hweight).trans h
  simp only [a, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real, one_mul, Real.norm_eq_abs]
  calc
    _ ≤ ‖K.value (n + 2) α x.val‖ * (2 * ‖u‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left hpair (norm_nonneg _)
    _ ≤ ‖K.value (n + 2) α x.val‖ *
        (2 * ‖u‖ * (C / (s / 2) * jetPositionWeight κ s x.val)) := by
      gcongr
      exact hdiam.trans hdiam'
    _ = _ := by field_simp

end TiltedIsing.Impl.RG
