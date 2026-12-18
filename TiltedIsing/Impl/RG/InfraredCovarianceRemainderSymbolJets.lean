-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredCovarianceRemainderFactorization
import Mathlib.Tactic

/-! # Uniform Gevrey jets of the actual rescaled comparison multiplier

The source's `b_j` is a product of the fixed cutoff, the normalized
quadratic Taylor numerator and the two reciprocal denominators
(the proof of Lemma 5.18 [`lem:infrared-covariance`]). Each bound here concerns actual derivatives.
-/

public section
open scoped ContDiff Topology
open Filter
namespace TiltedIsing.Impl.RG

/-- Uniform factorial-square coordinate bounds of the source comparison
symbol on the entire momentum carrier. -/
theorem rescaledShellMultiplierRemainder_uniform_coordinate_jets (D : InfraredShellData) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ j flavor q a b,
      ‖shellMultiPartial (rescaledShellMultiplierRemainder D j flavor) (a, b) q‖ ≤
        C * R ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  obtain ⟨hcut, Ac, Rc, hAc, hRc, hcutbound⟩ := isGevreyTwo_neg
    (isGevreyTwo_ofReal (rescaledInfraredShellCutoff_isGevreyTwo D 0))
  obtain ⟨Ae, Re, hAe, hRe, he⟩ := normalizedRescaledDispersionRemainder_uniform_derivatives D
  obtain ⟨Ad, Rd, hAd, hRd, hd⟩ := normalizedRescaledLocalDispersion_inverse_uniform_jets D
  obtain ⟨Al, Rl, hAl, hRl, hl⟩ := linearDispersion_inverse_uniform_jets D
  obtain ⟨δd, hδd, hdlower⟩ := normalizedRescaledLocalDispersion_uniform_lower D
  obtain ⟨δl, hδl, hllower⟩ := linearDispersion_uniform_lower D
  let R := Rc + Re + Rd + Rl
  have hR : 0 < R := by dsimp [R]; positivity
  have hRcR : Rc ≤ R := by dsimp [R]; linarith
  have hReR : Re ≤ R := by dsimp [R]; linarith
  have hRdR : Rd ≤ R := by dsimp [R]; linarith
  have hRlR : Rl ≤ R := by dsimp [R]; linarith
  refine ⟨Ac * (Ae * (Ad * Al)), 8 * R, by positivity, by positivity, ?_⟩
  intro j flavor q a b
  by_cases hq : 1 / 2 ≤ momentumNorm q ∧ momentumNorm q ≤ 2
  · let d := normalizedRescaledLocalDispersion D j flavor
    let l := linearDispersion D flavor
    let e := normalizedRescaledDispersionRemainder D j flavor
    let c := fun y => -(rescaledInfraredShellCutoff D j y : ℂ)
    let U := {y | d y ≠ 0 ∧ l y ≠ 0}
    have hds : ContDiff ℝ ∞ d := normalizedRescaledLocalDispersion_contDiff D j flavor
    have hls : ContDiff ℝ ∞ l := (D.differential flavor).contDiff
    have hes : ContDiff ℝ ∞ e := normalizedRescaledDispersionRemainder_contDiff D j flavor
    have hcs : ContDiff ℝ ∞ c := by
      have hcj : c = fun y => -(rescaledInfraredShellCutoff D 0 y : ℂ) := by
        dsimp [c]; rw [rescaledInfraredShellCutoff_eq_zeroScale]
      rw [hcj]
      exact hcut
    have hU : IsOpen U := (isOpen_ne_fun hds.continuous continuous_const).inter
      (isOpen_ne_fun hls.continuous continuous_const)
    have hqd : d q ≠ 0 := norm_pos_iff.mp (hδd.trans_le (hdlower j flavor q hq.1 hq.2))
    have hql : l q ≠ 0 := norm_pos_iff.mp (hδl.trans_le (hllower flavor q hq.1 hq.2))
    have hmem : q ∈ U := ⟨hqd, hql⟩
    have hdi : ContDiffOn ℝ ∞ (fun y => (d y)⁻¹) U :=
      hds.contDiffOn.inv (fun _ hy => hy.1)
    have hli : ContDiffOn ℝ ∞ (fun y => (l y)⁻¹) U :=
      hls.contDiffOn.inv (fun _ hy => hy.2)
    have hdjet (u v : ℕ) : ‖shellMultiPartial (fun y => (d y)⁻¹) (u, v) q‖ ≤
        Ad * R ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 :=
      (hd j flavor q hq.1 hq.2 u v).trans (by gcongr)
    have hljet (u v : ℕ) : ‖shellMultiPartial (fun y => (l y)⁻¹) (u, v) q‖ ≤
        Al * R ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 :=
      (hl flavor q hq.1 hq.2 u v).trans (by gcongr)
    have hejet (u v : ℕ) : ‖shellMultiPartial e (u, v) q‖ ≤
        Ae * (2 * R) ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 :=
      (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hes.contDiffOn q
        (Set.mem_univ q) u v).trans ((he j flavor q hq.2 (u + v)).trans (by gcongr; linarith))
    have hcjet (u v : ℕ) : ‖shellMultiPartial c (u, v) q‖ ≤
        Ac * (4 * R) ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
      have hcj : c = fun y => -(rescaledInfraredShellCutoff D 0 y : ℂ) := by
        dsimp [c]; rw [rescaledInfraredShellCutoff_eq_zeroScale]
      rw [hcj]
      exact (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hcut.contDiffOn q
        (Set.mem_univ q) u v).trans ((hcutbound (u + v) q).trans (by gcongr; linarith))
    let i := fun y => (d y)⁻¹ * (l y)⁻¹
    have his : ContDiffOn ℝ ∞ i U := hdi.mul hli
    have hijet (u v : ℕ) : ‖shellMultiPartial i (u, v) q‖ ≤
        (Ad * Al) * (2 * R) ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 :=
      shellMultiPartial_mul_gevreyTwo_bound hU hdi hli q hmem Ad Al R
        hAd.le hAl.le hR.le hdjet hljet u v
    let t := fun y => e y * i y
    have hts : ContDiffOn ℝ ∞ t U := hes.contDiffOn.mul his
    have htjet (u v : ℕ) : ‖shellMultiPartial t (u, v) q‖ ≤
        (Ae * (Ad * Al)) * (4 * R) ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
      convert shellMultiPartial_mul_gevreyTwo_bound hU hes.contDiffOn his q hmem Ae (Ad * Al)
        (2 * R) hAe.le (mul_nonneg hAd.le hAl.le) (by positivity) hejet hijet u v using 1 <;> ring
    have hprod := shellMultiPartial_mul_gevreyTwo_bound hU hcs.contDiffOn hts q hmem
      Ac (Ae * (Ad * Al)) (4 * R) hAc.le (by positivity) (by positivity) hcjet htjet a b
    have hfactor := rescaledShellMultiplierRemainder_partial_eq_taylor_factors D j flavor q hqd hql a b
    have hfun : (fun y => -(rescaledInfraredShellCutoff D j y : ℂ) *
        normalizedRescaledDispersionRemainder D j flavor y *
        (normalizedRescaledLocalDispersion D j flavor y)⁻¹ * (linearDispersion D flavor y)⁻¹) =
        fun y => c y * t y := by funext y; dsimp [c, t, i, d, l, e]; ring
    rw [hfactor, hfun]
    convert hprod using 1 <;> ring
  · have hclosed : IsClosed {y : ℝ × ℝ | 1 / 2 ≤ momentumNorm y ∧ momentumNorm y ≤ 2} := by
      have hc : Continuous momentumNorm := by unfold momentumNorm; fun_prop
      exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
    have hz : rescaledShellMultiplierRemainder D j flavor =ᶠ[𝓝 q] (fun _ => (0 : ℂ)) := by
      filter_upwards [hclosed.isOpen_compl.mem_nhds hq] with y hy
      exact rescaledShellMultiplierRemainder_eq_zero_of_not_mem_common_annulus D j flavor y hy
    have hzero : shellMultiPartial (rescaledShellMultiplierRemainder D j flavor) (a, b) q = 0 := by
      simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
        ← infraredDirectionalJet_eq_partialY]
      rw [(infraredDirectionalJet_congr (1, 0) a
        (infraredDirectionalJet_congr (0, 1) b hz)).eq_of_nhds]
      simp [infraredDirectionalJet_const]
    rw [hzero, norm_zero]
    positivity

end TiltedIsing.Impl.RG
