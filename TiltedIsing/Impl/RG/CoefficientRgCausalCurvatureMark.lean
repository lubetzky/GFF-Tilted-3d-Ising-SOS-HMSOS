-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourcePropagatorMemory
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksShell
import TiltedIsing.Impl.RG.CoefficientRgShellControlGevrey
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksSourcePencil
import Mathlib.Tactic

/-! # The signed curvature difference as a marked shell -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped InnerProductSpace

private theorem shellPairing_value_const_mul (D : AdaptedInfraredCutoffData)
    (f : Fin 2 → ℝ × ℝ → ℂ) (c : ℂ) (l m : JetLeg × (ℤ × ℤ)) :
    (sourceRGShellPairing D (fun w q => c * f w q)).value l m =
      c * (sourceRGShellPairing D f).value l m := by
  simp only [sourceRGShellPairing, jetKernelOneStepShellPairingData, jetKernelOneStepShellPairing]
  split_ifs
  · change (∫ q, jetShellPairingIntegrand (fun w p => c * f w p) _ _ _ _ q) =
      c * ∫ q, jetShellPairingIntegrand f _ _ _ _ q
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with q
    simp only [jetShellPairingIntegrand, jetShellInverseDensity]
    ring
  · rw [mul_zero]

/-- Multiplying a normalized marked multiplier by a positive real scalar
multiplies its line and Gram constants by that scalar
(Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Lemma 5.20 [`lem:running-curvature`]). -/
theorem SourceRGShellBounds.const_mul_pos
    {D : AdaptedInfraredCutoffData} {j : ℕ} {κ c₁ cΓ a : ℝ}
    {f : Fin 2 → ℝ × ℝ → ℂ} (ha : 0 < a) (hf : SourceRGShellBounds D j κ c₁ cΓ f) :
    SourceRGShellBounds D j κ (a * c₁) (a * cΓ) (fun w q => (a : ℂ) * f w q) := by
  obtain ⟨⟨hsupp, ⟨G⟩⟩, hsm⟩ := hf
  refine ⟨⟨fun w q hq => hsupp w (fun hn => hq (by simp [hn])), ?_⟩,
    fun w n => contDiff_const.mul (hsm w n)⟩
  let s := infraredScale D.shell j
  let _ : NormedAddCommGroup G.gramSpace := G.normedGroup
  let _ : InnerProductSpace ℂ G.gramSpace := G.innerSpace
  let r : ℂ := (Real.sqrt a : ℂ)
  have hsq : r * r = (a : ℂ) := by
    change ((Real.sqrt a : ℝ) : ℂ) * ((Real.sqrt a : ℝ) : ℂ) = (a : ℂ)
    rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt ha.le]
  have hnorm : ‖r‖ = Real.sqrt a := by
    rw [show r = ((Real.sqrt a : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  have hGnorm (l : JetLeg × (ℤ × ℤ)) (v : G.gramSpace)
      (hv : ‖v‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order) :
      ‖r • v‖ ≤ Real.sqrt (a * cΓ * s) * s ^ l.1.2.order := by
    rw [norm_smul, hnorm, mul_assoc a cΓ s, Real.sqrt_mul ha.le]
    exact (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _)).trans_eq
      (mul_assoc _ _ _).symm
  refine ⟨{
    gramSpace := G.gramSpace
    left := fun l => r • G.left l
    right := fun m => r • G.right m
    kappa_nonneg := G.kappa_nonneg
    scale_pos := G.scale_pos
    line_pos := mul_pos ha G.line_pos
    gram_pos := mul_pos ha G.gram_pos
    gram := ?_
    left_bound := fun l => hGnorm l _ (G.left_bound l)
    right_bound := fun m => hGnorm m _ (G.right_bound m)
    line_summable := ?_
    line_bound := ?_ }⟩
  · intro l m
    rw [shellPairing_value_const_mul, inner_smul_left, inner_smul_right,
      show (starRingEnd ℂ) r = r from Complex.conj_ofReal _, ← mul_assoc, hsq, G.gram]
  all_goals
    intro l m
    have heq (x : ℤ × ℤ) :
        ‖(sourceRGShellPairing D (fun w q => (a : ℂ) * f w q)).value (l, x) (m, 0)‖ *
          jetKernelOneStepLineWeight κ s x =
        a * (‖(sourceRGShellPairing D f).value (l, x) (m, 0)‖ * jetKernelOneStepLineWeight κ s x) := by
      rw [shellPairing_value_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
        mul_assoc]
    have hf : (fun x : ℤ × ℤ =>
        ‖(sourceRGShellPairing D (fun w q => (a : ℂ) * f w q)).value (l, x) (m, 0)‖ *
          jetKernelOneStepLineWeight κ s x) =
        (fun x => a * (‖(sourceRGShellPairing D f).value (l, x) (m, 0)‖ *
          jetKernelOneStepLineWeight κ s x)) := funext heq
  · change Summable (fun x : ℤ × ℤ =>
      ‖(sourceRGShellPairing D (fun w q => (a : ℂ) * f w q)).value (l, x) (m, 0)‖ *
        jetKernelOneStepLineWeight κ s x)
    rw [hf]
    exact (G.line_summable l m).mul_left a
  · change (∑' x : ℤ × ℤ,
      ‖(sourceRGShellPairing D (fun w q => (a : ℂ) * f w q)).value (l, x) (m, 0)‖ *
        jetKernelOneStepLineWeight κ s x) ≤ (a * c₁) * s ^ (l.2.order + m.2.order) / s
    rw [hf, tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left (G.line_bound l m) ha.le).trans_eq (by ring)

/-- Enlarge the Gram constant without changing the signed shell or its
line bound. This lets the ordinary and marked pairings use the common
Gram reserve required by the one-step insertion estimate. -/
theorem SourceRGShellBounds.gram_mono
    {D : AdaptedInfraredCutoffData} {j : ℕ} {κ C γ Γ : ℝ}
    {f : Fin 2 → ℝ × ℝ → ℂ} (h : SourceRGShellBounds D j κ C γ f) (hle : γ ≤ Γ) :
    SourceRGShellBounds D j κ C Γ f := by
  obtain ⟨⟨hsupp, ⟨G⟩⟩, hsm⟩ := h
  let s := infraredScale D.shell j
  have hb (n : ℕ) : Real.sqrt (γ * s) * s ^ n ≤ Real.sqrt (Γ * s) * s ^ n :=
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hle G.scale_pos.le))
      (pow_nonneg G.scale_pos.le _)
  exact ⟨⟨hsupp, ⟨{ G with
    gram_pos := G.gram_pos.trans_le hle
    left_bound := fun l => (G.left_bound l).trans (hb _)
    right_bound := fun m => (G.right_bound m).trans (hb _) }⟩⟩, hsm⟩

/-- Use the unnormalized signed ordinary-minus-reference multiplier as
the mark, with the geometric curvature gain in its Gram and line
constants. The input is the normalized curvature estimate supplied on
the physical moving chart (the proof of Lemma 5.20 [`lem:running-curvature`]). -/
theorem sourceRGShellBounds_sub_of_normalizedCurvature
    {D : AdaptedInfraredCutoffData} {j : ℕ} {κ C γ μ : ℝ} (hμ : 0 < μ)
    (g g₀ : Fin 2 → ℝ × ℝ → ℂ)
    (h : SourceRGShellBounds D j κ C γ (fun w q => (μ : ℂ)⁻¹ * (g w q - g₀ w q))) :
    SourceRGShellBounds D j κ (μ * C) (μ * γ) (fun w q => g w q - g₀ w q) := by
  have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  simpa only [← mul_assoc, mul_inv_cancel₀ hμc, one_mul] using h.const_mul_pos hμ

private theorem jetShellPairingIntegrand_integrable_of_bounds
    {D : AdaptedInfraredCutoffData} {j : ℕ} {κ C γ : ℝ}
    {f : Fin 2 → ℝ × ℝ → ℂ} (hf : SourceRGShellBounds D j κ C γ f)
    (m m' : JetMultiIndex) (w : Fin 2) (x : ℤ × ℤ) :
    Integrable (jetShellPairingIntegrand f m m' w x) := by
  let e := Complex.equivRealProdCLM.toHomeomorph
  have hfc : HasCompactSupport (fun q : ℂ => f w (q.re, q.im)) :=
    (hasCompactSupport_of_support_adaptedAnnulus D j (hf.1.1 w)).comp_homeomorph e
  have hfd : Continuous (fun q : ℂ => f w (q.re, q.im)) :=
    (hf.2 w 0).continuous.comp e.continuous
  have hphase : Continuous (fun q : ℂ => jetShellPhase (jetBlackLabel w) q (jetShellSite x)) := by
    unfold jetShellPhase
    exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_id.inner continuous_const))))
  have hleg (α : Fin 4) (k : JetMultiIndex) :
      Continuous (fun q : ℂ => jetLegMultiplier α k (q.re, q.im)) := by
    unfold jetLegMultiplier
    apply continuous_finsetProd
    intro b _
    have hcoord : Continuous (fun q : ℂ => jetMomentumCoordinate (q.re, q.im) b) := by
      unfold jetMomentumCoordinate
      split
      · exact Complex.continuous_re
      · exact Complex.continuous_im
    exact (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul hcoord))).pow _
  let density := jetShellInverseDensity 1 (f w)
  have hdc : Continuous density := continuous_const.mul hfd
  have hds : HasCompactSupport density := hfc.mul_left
  let legs : ℂ → ℂ := fun q => jetLegMultiplier (jetBlackLabel w) m (q.re, q.im) *
    jetLegMultiplier (jetWhiteLabel w) m' (q.re, q.im)
  have hl : Continuous legs :=
    (hleg (jetBlackLabel w) m).mul (hleg (jetWhiteLabel w) m')
  have hls : HasCompactSupport (legs * density) := hds.mul_left
  exact (hphase.mul (hl.mul hdc)).integrable_of_hasCompactSupport hls.mul_left

/-- The actual differentiated pairing of the ordinary shell is the pure
reference pairing with the signed curvature mark inserted at parameter
one. The cutoff and smoothness fields give Fourier integrability of
each differentiated line (Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Lemma 5.20 [`lem:running-curvature`]). -/
theorem sourceRGShellPairing_eq_curvaturePencil_of_bounds
    {D : AdaptedInfraredCutoffData} {j : ℕ} {κ C γ C' γ' : ℝ}
    (g g₀ : Fin 2 → ℝ × ℝ → ℂ)
    (h₀ : SourceRGShellBounds D j κ C γ g₀)
    (hΔ : SourceRGShellBounds D j κ C' γ' (fun w q => g w q - g₀ w q)) :
    sourceRGShellPairing D g =
      (sourceRGShellPairing D g₀).perturb (sourceRGShellPairing D (fun w q => g w q - g₀ w q)) 1 := by
  have h := sourceRGShellPairing_affine_of_integrable D g₀ (fun w q => g w q - g₀ w q) 1
    (jetShellPairingIntegrand_integrable_of_bounds h₀) (jetShellPairingIntegrand_integrable_of_bounds hΔ)
  have he : (fun w q => g₀ w q + (1 : ℂ) * (g w q - g₀ w q)) = g := by
    funext w q
    rw [one_mul]
    abel
  rw [he] at h
  exact h

/-- Package the two concrete causal shells and their curvature difference
with the common Gram constant for a marked one-step integration
(Theorem 5.17 [`thm:conditional-renormalized-trees`]; §5.4.2 [`sec:critical-flow`]). -/
theorem sourceRGShellPairing_curvatureMarkInput_of_normalizedCurvature
    {D : AdaptedInfraredCutoffData} {j : ℕ} {κ C cΓ γ μ : ℝ} (hμ : 0 < μ)
    (g g₀ : Fin 2 → ℝ × ℝ → ℂ)
    (h : SourceRGShellBounds D j κ C cΓ g)
    (h₀ : SourceRGShellBounds D j κ C cΓ g₀)
    (hΔ : SourceRGShellBounds D j κ C γ (fun w q => (μ : ℂ)⁻¹ * (g w q - g₀ w q))) :
    let Γ := max cΓ γ
    let Δ := fun w q => g w q - g₀ w q
    SourceRGShellBounds D j κ C Γ g ∧
    SourceRGShellBounds D j κ C Γ g₀ ∧
    SourceRGShellBounds D j κ (μ * C) (μ * Γ) Δ ∧
    sourceRGShellPairing D g =
      (sourceRGShellPairing D g₀).perturb (sourceRGShellPairing D Δ) 1 := by
  intro Γ Δ
  have hd := sourceRGShellBounds_sub_of_normalizedCurvature hμ g g₀
    (hΔ.gram_mono (le_max_right cΓ γ))
  exact ⟨h.gram_mono (le_max_left cΓ γ), h₀.gram_mono (le_max_left cΓ γ), hd,
    sourceRGShellPairing_eq_curvaturePencil_of_bounds g g₀ h₀ hd⟩

end TiltedIsing.Impl.RG
