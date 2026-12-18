-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalSiteProbeScale
public import TiltedIsing.Impl.Reference.GMT17PureLocalSiteSpatial
public import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase
public import Mathlib.Analysis.Normed.Group.AddCircle
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniformTorus

/-!
# Polynomial tree-line rows in torus scale units

The positions used by the Steiner bound live in the metric quotient
torus. Its edge weight at exponent zero is `(1 + dist)^2` and is bounded
by the product weight in the uniform shell-grid moment bound.
See GMT17 §6.1 (arXiv:1406.7710) and GMT20 §6.4.1 (arXiv:1904.07526).
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG SiteCluster

/-- The absolute distance to the period lattice is the norm in the additive circle. -/
theorem norm_addCircle_eq_circDist {L : ℝ} (hL : 0 < L) (x : ℝ) :
    ‖(x : AddCircle L)‖ = circDist L x := by
  let m : ℤ := round (L⁻¹ * x)
  have hround := abs_sub_round (L⁻¹ * x)
  have hsmall : |x - L * (m : ℝ)| ≤ L / 2 := by
    have he : x - L * (m : ℝ) = L * (L⁻¹ * x - (m : ℝ)) := by field_simp
    rw [he, abs_mul, abs_of_pos hL]
    exact (mul_le_mul_of_nonneg_left hround hL.le).trans_eq (by ring)
  rw [AddCircle.norm_eq, ← circDist_sub_int_mul L x m, circDist_eq_abs hL.le hsmall, mul_comm]

/-- Sampled position in the scale-rescaled quotient torus. -/
noncomputable def scaleTorusPoint (L : ℝ) (N k : ℕ) (j : Fin N × Fin N) :
    AddCircle (L / (2 : ℝ) ^ k) × AddCircle (L / (2 : ℝ) ^ k) :=
  (↑((GMT20Parameters.samplePoint L N j).1 / (2 : ℝ) ^ k),
    ↑((GMT20Parameters.samplePoint L N j).2 / (2 : ℝ) ^ k))

/-- The quotient distance in scale units is bounded coordinatewise by the product moment. -/
theorem steinerEdgeWeight_scaleTorusPoint_le {L : ℝ} (hL : 0 < L) (N k : ℕ)
    (j j' : Fin N × Fin N) :
    referenceUV_steinerEdgeWeight 0 (scaleTorusPoint L N k j) (scaleTorusPoint L N k j') ≤
      (1 + circDist L (GMT20Parameters.samplePoint L N j -
        GMT20Parameters.samplePoint L N j').1 / 2 ^ k) ^ 2 *
      (1 + circDist L (GMT20Parameters.samplePoint L N j -
        GMT20Parameters.samplePoint L N j').2 / 2 ^ k) ^ 2 := by
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have hLk : 0 < L / 2 ^ k := div_pos hL hk
  have hd : dist (scaleTorusPoint L N k j) (scaleTorusPoint L N k j') =
      max (circDist L (GMT20Parameters.samplePoint L N j - GMT20Parameters.samplePoint L N j').1 /
        2 ^ k)
        (circDist L (GMT20Parameters.samplePoint L N j - GMT20Parameters.samplePoint L N j').2 /
        2 ^ k) := by
    rw [Prod.dist_eq]
    simp only [scaleTorusPoint, dist_eq_norm, ← QuotientAddGroup.mk_sub,
      norm_addCircle_eq_circDist hLk, ← sub_div, circDist_div _ _ hk, Prod.fst_sub, Prod.snd_sub]
  simp only [referenceUV_steinerEdgeWeight, mul_zero, zero_mul, Real.exp_zero, mul_one, hd]
  set a := circDist L (GMT20Parameters.samplePoint L N j -
    GMT20Parameters.samplePoint L N j').1
  set b := circDist L (GMT20Parameters.samplePoint L N j -
    GMT20Parameters.samplePoint L N j').2
  have ha : 0 ≤ a / 2 ^ k := div_nonneg (circDist_nonneg _ _) hk.le
  have hb : 0 ≤ b / 2 ^ k := div_nonneg (circDist_nonneg _ _) hk.le
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  apply le_trans (add_le_add le_rfl (max_le (le_add_of_nonneg_right hb) (le_add_of_nonneg_left ha)))
  nlinarith [mul_nonneg ha hb]

namespace GMT20Parameters

variable (P : GMT20Parameters) (c0 : ℝ)

/-- The weighted value-probe row for the quadratic polynomial Steiner weight, uniform in scale,
volume and grid. The factor `4` counts the symmetric envelope and its two generator colors. -/
theorem probeScale_genKernel_steiner_row_le (hc : 0 < c0) :
    ∃ ρ D : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ 0 ≤ D ∧ ∀ z : ℂ, ‖z‖ ≤ ρ → ∀ (k : ℕ) (L : ℝ), 0 < L →
      ∀ N : ℕ, 0 < N → L ≤ N * (Real.pi / c0) → ∀ g : Fin (2 * probeDim N),
        let pos : Fin (2 * probeDim N) → _ :=
          fun i => scaleTorusPoint L N k ((probeEquiv N).symm (genSite i)).1
        (∑' g', 2 * genKernel (P.probeCovarianceScale c0 L N k z) g g' *
          ENNReal.ofReal (referenceUV_steinerEdgeWeight 0 (pos g) (pos g'))) ≤
            ENNReal.ofReal (4 * ((N / L) ^ 2 * (D * 2 ^ k))) := by
  obtain ⟨ρ, D, hρ, hρ2, hD, hbd⟩ := P.shellGridDecay_moment_scale c0 hc 2
  refine ⟨ρ, D, hρ, hρ2, hD, fun z hz k L hL N hN hsp g => ?_⟩
  dsimp only
  let C := P.probeCovarianceScale c0 L N k z
  let a := (probeEquiv N).symm (genSite g)
  let s (j : Fin N × Fin N) := scaleTorusPoint L N k j
  let W (j j' : Fin N × Fin N) := referenceUV_steinerEdgeWeight 0 (s j) (s j')
  let G (u : ℤˣ) (j j' : Fin N × Fin N) :=
    ‖P.positionPropagator c0 L k z u (samplePoint L N j' - samplePoint L N j)‖
  let M (j j' : Fin N × Fin N) :=
    (1 + circDist L (samplePoint L N j' - samplePoint L N j).1 / 2 ^ k) ^ 2 *
      (1 + circDist L (samplePoint L N j' - samplePoint L N j).2 / 2 ^ k) ^ 2
  have hs (j j' : Fin N × Fin N) : W j j' = W j' j := by
    unfold W referenceUV_steinerEdgeWeight
    rw [dist_comm]
  have hW (j j' : Fin N × Fin N) : W j j' ≤ M j j' := by
    rw [hs]
    exact steinerEdgeWeight_scaleTorusPoint_le hL N k j' j
  have hnonneg (j j' : Fin N × Fin N) : 0 ≤ W j j' := by
    unfold W referenceUV_steinerEdgeWeight
    positivity
  have hterm (j : Fin N × Fin N) :
      (G a.2 a.1 j + G a.2 j a.1) * W a.1 j ≤
        G a.2 a.1 j * M a.1 j + G a.2 j a.1 * M j a.1 := by
    rw [add_mul]
    apply add_le_add (mul_le_mul_of_nonneg_left (hW a.1 j) (norm_nonneg _))
    rw [hs a.1 j]
    exact mul_le_mul_of_nonneg_left (hW j a.1) (norm_nonneg _)
  let B (p : Fin (probeDim N)) :=
    (‖C (genSite g) p‖ + ‖C p (genSite g)‖) * W a.1 ((probeEquiv N).symm p).1
  have hrow : ∑ p, B p = ∑ j : Fin N × Fin N, (G a.2 a.1 j + G a.2 j a.1) * W a.1 j := by
    rw [← (probeEquiv N).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single a.2]
    · have hg : genSite g = probeEquiv N a := by simp [a]
      simp [B, C, probeCovarianceScale, hg, G]
    · intro w _ hw
      have hg : genSite g = probeEquiv N a := by simp [a]
      simp [B, C, probeCovarianceScale, hg, hw, Ne.symm hw]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsum : ∑ p, B p ≤ (N / L) ^ 2 * (D * 2 ^ k) := by
    rw [hrow]
    refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
    have h := hbd z hz k L hL N hN hsp a.2 a.1
    change (L / N) ^ 2 * ∑ j, (G a.2 a.1 j * M a.1 j + G a.2 j a.1 * M j a.1) ≤ _ at h
    have hNc : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    calc _ = (N / L) ^ 2 * ((L / N) ^ 2 *
          ∑ j, (G a.2 a.1 j * M a.1 j + G a.2 j a.1 * M j a.1)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg _)
  change (∑' g', 2 * genKernel C g g' *
    ENNReal.ofReal (W a.1 ((probeEquiv N).symm (genSite g')).1)) ≤ _
  rw [tsum_fintype]
  have he (g' : Fin (2 * probeDim N)) :
      2 * genKernel C g g' * ENNReal.ofReal (W a.1 ((probeEquiv N).symm (genSite g')).1) =
        2 * ENNReal.ofReal (B (genSite g')) := by
    rw [genKernel, mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  simp_rw [he]
  rw [← Finset.mul_sum, sum_genSite (f := fun p => ENNReal.ofReal (B p)),
    ← ENNReal.ofReal_sum_of_nonneg
    (fun p _ => mul_nonneg (by positivity) (hnonneg _ _))]
  calc _ ≤ 2 * (2 * ENNReal.ofReal ((N / L) ^ 2 * (D * 2 ^ k))) := by gcongr
    _ = _ := by
      rw [← mul_assoc, show (2 : ℝ≥0∞) * 2 = ENNReal.ofReal 4 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]

end GMT20Parameters
end TiltedIsing.Impl.Reference
