-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepWickCanonicalDatum
public import TiltedIsing.Impl.RG.JetKernelFlowMajorant
import TiltedIsing.Impl.RG.JetKernelPretrimComparison
import Mathlib.Tactic

/-! # Representation of the normally summed shell integration on low classes -/

public section
open Classical
open scoped ENNReal ContDiff BigOperators
namespace TiltedIsing.Impl.RG

/-- Lowering the engineering scale by one dyadic step costs at most
two for a general input kernel. The cost is the quadratic constant
sector, and the pre-trimming spatial weight stays at the input scale. -/
theorem JetKernel.pretrimNorm_le_twice_normAt
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) :
    K.pretrimNorm κ ρ s ≤ 2 * K.normAt κ ρ s := by
  unfold JetKernel.pretrimNorm JetKernel.normAt
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  have hD : K.pretrimDegreeNorm κ s n ≤ K.degreeNorm κ s n := by
    rw [K.pretrimDegreeNorm_eq_at_zero, JetKernel.degreeNorm]
    apply mul_le_mul_right
    apply ENNReal.tsum_le_tsum
    intro a
    rw [K.sectorNorm_eq_at κ s (n + 1) a 0]
    simp only [add_zero]
    apply ENNReal.tsum_le_tsum
    intro x
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  let e : ℝ := (n + 2 : ℝ) / 2 - 2
  have he : -1 ≤ e := by dsimp [e]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have h2 : ((1 / 2 : ℝ) ^ e) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) he).trans_eq (by norm_num)
  have hscale : (s / 2) ^ e ≤ 2 * s ^ e := by
    rw [show s / 2 = s * (1 / 2) by ring, Real.mul_rpow hs.le (by norm_num), mul_comm 2]
    exact mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hs.le _)
  have hc : ENNReal.ofReal (ρ ^ (n + 2) * (s / 2) ^ e) ≤
      2 * ENNReal.ofReal (ρ ^ (n + 2) * s ^ e) := by
    rw [show (2 : ENNReal) = ENNReal.ofReal (2 : ℝ) by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact ENNReal.ofReal_le_ofReal (by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hscale (pow_nonneg hρ.le _))
  change ENNReal.ofReal (ρ ^ (n + 2) * (s / 2) ^ e) * K.pretrimDegreeNorm κ s n ≤ _
  rw [← mul_assoc]
  exact mul_le_mul hc hD bot_le bot_le

private theorem jetWick_normalize_one {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) :
    K.normalize 1 = K := by
  apply JetKernel.ext_value
  funext n a x
  simp [JetKernel.normalize]

/-- The actual Gaussian cumulant integration descends to the next
low ball. The primitive hypotheses are exactly Fourier realization,
(G1)–(G2), and the convergence regime of the branching series.
The carry is included exactly once. -/
theorem jetWickCanonicalIntegration_lowEquivalent
    {p : Fin 2 → ℝ × ℝ} (h : ℕ) (g : ℕ → JetKernelOneStepPairingData p)
    {R R' : ℝ} (hR : R < Real.pi) (hR' : R' ≤ R)
    (F : Fin 2 → ℝ × ℝ → ℂ) (hF : ∀ w, ContDiff ℝ ∞ (F w))
    (hsupp : ∀ w (q : ℂ), F w (q.re, q.im) ≠ 0 → ‖q‖ ≤ R)
    (hg : g h = jetKernelOneStepShellPairingData p
      (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (F w))))
    {κ ρ s c₁ cΓ : ℝ} (hρ : 0 < ρ)
    (S : JetKernelTreeShellControl (g h) κ s c₁ cΓ)
    (hreserve : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (K L : JetKernel p) (hKL : K.LowEquivalent R L)
    (x : ℝ) (hx : 0 ≤ x) (hsmall : c₁ / cΓ * x ≤ 1)
    (hK : K.normAt κ ρ s ≤ ENNReal.ofReal x) (hL : L.normAt κ ρ s ≤ ENNReal.ofReal x) :
    ((jetKernelCanonicalIntegration g).integration h K).LowEquivalent R'
      ((jetKernelCanonicalIntegration g).integration h L) := by
  let G := jetKernelCanonicalIntegration g
  have hKs : K.FiniteAt κ ρ s := hK.trans_lt ENNReal.ofReal_lt_top
  have hLs : L.FiniteAt κ ρ s := hL.trans_lt ENNReal.ofReal_lt_top
  have hhalf (V : JetKernel p) (hV : V.FiniteAt κ ρ s) : V.FiniteAt κ ρ (s / 2) := by
    apply V.finiteAt_half_of_pretrimNorm_lt_top S.kappa_nonneg S.scale_pos.le
    exact (V.pretrimNorm_le_twice_normAt κ ρ s hρ S.scale_pos).trans_lt
      (ENNReal.mul_lt_top (by norm_num) hV)
  have hA := S.oneStepEstimate ρ 0 1 hρ (by norm_num)
  have hA' : G.OneStepEstimate h κ ρ s c₁ cΓ jetKernelOneStepSelfConstant 0 1 := hA
  have hcon (r : ℕ) (d : JetKernelOneStepColorDatum (r + 1)) :
      (JetKernel.oneStepColorContraction (g h) (r + 1) d (fun _ => K)).LowEquivalent R'
        (JetKernel.oneStepColorContraction (g h) (r + 1) d (fun _ => L)) := by
    have S' : JetKernelTreeShellControl (jetKernelOneStepShellPairingData p
        (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (F w)))) κ s c₁ cΓ := hg ▸ S
    rw [hg]
    exact (jetWickCanonicalDatum_lowEquivalent hR F hF hsupp hρ S' d _ _
      (fun _ => hKs) (fun _ => hLs) (fun _ => hKL)).mono hR'
  apply G.integration_lowEquivalent_of_contractions h S.kappa_nonneg hρ (half_pos S.scale_pos)
    hR' hKL (hhalf K hKs) (hhalf L hLs)
  · intro d
    exact hcon 0 d.datum
  · intro r d
    exact hcon (r + 1) d
  · intro V hV
    have hn : V.normAt κ ρ s ≤ ENNReal.ofReal x := by
      rcases Finset.mem_insert.mp hV with he | he
      · rwa [he]
      · rw [Finset.mem_singleton.mp he]
        exact hL
    have hself := (hA' (by simp) hreserve).2 V
    simp only [jetWick_normalize_one] at hself
    exact (ENNReal.tsum_le_tsum (fun d => (G.self h d V).normAt_half_le_pretrimNorm
      κ ρ s S.kappa_nonneg S.scale_pos.le)).trans_lt
      (hself.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hn.trans_lt ENNReal.ofReal_lt_top)))
  · intro V hV
    have hn : V.normAt κ ρ s ≤ ENNReal.ofReal x := by
      rcases Finset.mem_insert.mp hV with he | he
      · rwa [he]
      · rw [Finset.mem_singleton.mp he]
        exact hL
    have hb := G.branchingDatumSeries_bound_of_oneStepNormEstimate h κ ρ s c₁ cΓ
      jetKernelOneStepSelfConstant 0 1 hA' (by simp) hreserve V x hx hn
      (div_nonneg S.line_pos.le S.gram_pos.le) hsmall
    simp only [jetWick_normalize_one] at hb
    apply lt_of_le_of_lt ?_ (hb.trans_lt ENNReal.ofReal_lt_top)
    apply ENNReal.tsum_le_tsum
    intro r
    apply ENNReal.tsum_le_tsum
    intro d
    exact JetKernel.normAt_half_le_pretrimNorm _ κ ρ s S.kappa_nonneg S.scale_pos.le

end TiltedIsing.Impl.RG
