-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Height.HeightLowMomentumAssembly
import Mathlib.Tactic

/-!
# B4: from the tested identity to the almost-everywhere decomposition

See the proof of Lemma 5.52 [`lem:low-momentum-density-comparison`]: the edge spectral
density `f`, an ultraviolet multiplier `UV`, a dyadic series of shell multipliers `R j` and a Ward
multiplier `W` satisfy, for every real test function `ψ ∈ C_c^∞(ball r \ {0})`,
`∫ ψ f = ∫ ψ UV + ∑'_j ∫ ψ R_j + ∫ ψ W`. If `UV`, `R j`, `W` are measurable and bounded on the
ball with `‖R j‖ ≤ B q^j`, `q < 1`, then `f = UV + ∑' R j + W` almost everywhere on the ball
(`ae_decomposition_of_tested`). Interchange of the sum and the integral is dominated convergence;
the identification is `ae_eq_of_tested_eq`.
-/

@[expose] public section

open MeasureTheory Set Metric Filter
open scoped ContDiff Topology

namespace TiltedIsing.Impl.Height

noncomputable section

local notation "Plane" => HeightTestPlane

/-- A measurable function bounded on a ball is integrable on it. -/
theorem integrableOn_ball_of_bound {r M : ℝ} {h : Plane → ℂ}
    (hm : AEStronglyMeasurable h (volume.restrict (ball (0 : Plane) r)))
    (hb : ∀ p ∈ ball (0 : Plane) r, ‖h p‖ ≤ M) : IntegrableOn h (ball (0 : Plane) r) := by
  refine Integrable.mono' (g := fun _ => M) (integrableOn_const (measure_ball_lt_top.ne)) hm ?_
  exact (ae_restrict_iff' measurableSet_ball).2 (Filter.Eventually.of_forall hb)

/-- The sum of a family bounded on the ball by a summable geometric series is a.e. strongly
measurable on the ball. -/
theorem aestronglyMeasurable_tsum_ball {r B q : ℝ} (hq1 : q < 1) (hq0 : 0 ≤ q) {R : ℕ → Plane → ℂ}
    (hm : ∀ j, AEStronglyMeasurable (R j) (volume.restrict (ball (0 : Plane) r)))
    (hb : ∀ j, ∀ p ∈ ball (0 : Plane) r, ‖R j p‖ ≤ B * q ^ j) :
    AEStronglyMeasurable (fun p => ∑' j, R j p) (volume.restrict (ball (0 : Plane) r)) := by
  have hgeo : Summable fun j : ℕ => B * q ^ j :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left B
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
    (f := fun n p => ∑ j ∈ Finset.range n, R j p)
    (fun n => Finset.aestronglyMeasurable_fun_sum _ (fun j _ => hm j)) ?_
  filter_upwards [(ae_restrict_iff' measurableSet_ball).2 (Filter.Eventually.of_forall
    (fun p (hp : p ∈ ball (0 : Plane) r) => hp))] with p hp
  exact ((Summable.of_norm_bounded hgeo (fun j => hb j p hp)).hasSum).tendsto_sum_nat

/-- **B4.** The tested identity gives the almost-everywhere decomposition on the ball.

Fix `r > 0`, `B ≥ 0`, `q ∈ [0,1)` and `f, UV, W : Plane → ℂ`, `R : ℕ → Plane → ℂ`. Assume `f`
integrable on the ball, `UV`, `W`, `R j` a.e. strongly measurable on it, `‖UV‖ ≤ MU`, `‖W‖ ≤ MW`,
`‖R j‖ ≤ B q^j` on it, and the tested identity for every `ψ ∈ C_c^∞` with
`tsupport ψ ⊆ ball r \ {0}`. Then `f = UV + ∑' R j + W` almost everywhere on the ball. -/
theorem ae_decomposition_of_tested {r B q MU MW : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {f UV W : Plane → ℂ} {R : ℕ → Plane → ℂ}
    (hf : IntegrableOn f (ball (0 : Plane) r))
    (hUVm : AEStronglyMeasurable UV (volume.restrict (ball (0 : Plane) r)))
    (hUVb : ∀ p ∈ ball (0 : Plane) r, ‖UV p‖ ≤ MU)
    (hRm : ∀ j, AEStronglyMeasurable (R j) (volume.restrict (ball (0 : Plane) r)))
    (hRb : ∀ j, ∀ p ∈ ball (0 : Plane) r, ‖R j p‖ ≤ B * q ^ j)
    (hWm : AEStronglyMeasurable W (volume.restrict (ball (0 : Plane) r)))
    (hWb : ∀ p ∈ ball (0 : Plane) r, ‖W p‖ ≤ MW)
    (htest : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ ball (0 : Plane) r \ {0} →
      ∫ p, ψ p • f p = (∫ p, ψ p • UV p) + ∑' j, (∫ p, ψ p • R j p) + ∫ p, ψ p • W p) :
    ∀ᵐ p ∂(volume.restrict (ball (0 : Plane) r)), f p = UV p + (∑' j, R j p) + W p := by
  set G : Plane → ℂ := fun p => UV p + (∑' j, R j p) + W p with hG
  have hgeo : Summable fun j : ℕ => B * q ^ j :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left B
  have hRsum : ∀ p ∈ ball (0 : Plane) r, Summable fun j => R j p := fun p hp =>
    Summable.of_norm_bounded hgeo (fun j => hRb j p hp)
  have hTm := aestronglyMeasurable_tsum_ball hq1 hq0 hRm hRb
  have hTb : ∀ p ∈ ball (0 : Plane) r, ‖∑' j, R j p‖ ≤ B * (1 - q)⁻¹ := fun p hp => by
    calc ‖∑' j, R j p‖ ≤ ∑' j, ‖R j p‖ := norm_tsum_le_tsum_norm (hRsum p hp).norm
      _ ≤ ∑' j, B * q ^ j := (hRsum p hp).norm.tsum_le_tsum (fun j => hRb j p hp) hgeo
      _ = B * (1 - q)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
  have hGm : AEStronglyMeasurable G (volume.restrict (ball (0 : Plane) r)) :=
    (hUVm.add hTm).add hWm
  have hGb : ∀ p ∈ ball (0 : Plane) r, ‖G p‖ ≤ MU + B * (1 - q)⁻¹ + MW := fun p hp =>
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (hUVb p hp) (hTb p hp))) (hWb p hp))
  have hGi : IntegrableOn G (ball (0 : Plane) r) := integrableOn_ball_of_bound hGm hGb
  have hUi : IntegrableOn UV (ball (0 : Plane) r) := integrableOn_ball_of_bound hUVm hUVb
  have hWi : IntegrableOn W (ball (0 : Plane) r) := integrableOn_ball_of_bound hWm hWb
  have hRi : ∀ j, IntegrableOn (R j) (ball (0 : Plane) r) := fun j =>
    integrableOn_ball_of_bound (hRm j) (hRb j)
  have hTi : IntegrableOn (fun p => ∑' j, R j p) (ball (0 : Plane) r) :=
    integrableOn_ball_of_bound hTm hTb
  set U : Set Plane := ball (0 : Plane) r \ {0} with hUdef
  have hU : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hUsub : U ⊆ ball (0 : Plane) r := sdiff_subset
  have hlocG : LocallyIntegrableOn G U := hGi.locallyIntegrableOn.mono_set hUsub
  have hlocf : LocallyIntegrableOn f U := hf.locallyIntegrableOn.mono_set hUsub
  have hmain : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∫ p, ψ p • f p = ∫ p, ψ p • G p := by
    intro ψ hψ hc hs
    have hψ0 : ∀ p, p ∉ ball (0 : Plane) r → ψ p = 0 := fun p hp =>
      image_eq_zero_of_notMem_tsupport (fun h => hp (hUsub (hs h)))
    have hint : ∀ {h : Plane → ℂ}, IntegrableOn h (ball (0 : Plane) r) →
        Integrable (fun p => ψ p • h p) := fun {h} hh =>
      integrable_smul_of_locIntOn hh.locallyIntegrableOn hψ hc (hs.trans hUsub)
    have hψi : Integrable (fun p => ‖ψ p‖) :=
      (hψ.continuous.norm).integrable_of_hasCompactSupport hc.norm
    -- the interchange of the series and the integral
    have hFint : ∀ j, Integrable (fun p => ψ p • R j p) := fun j => hint (hRi j)
    have hFb : ∀ j p, ‖ψ p • R j p‖ ≤ ‖ψ p‖ * (B * q ^ j) := fun j p => by
      rw [norm_smul]
      by_cases hp : p ∈ ball (0 : Plane) r
      · exact mul_le_mul_of_nonneg_left (hRb j p hp) (norm_nonneg _)
      · simp [hψ0 p hp]
    have hFsum : Summable fun j => ∫ p, ‖ψ p • R j p‖ := by
      refine Summable.of_nonneg_of_le (fun j => integral_nonneg (fun p => norm_nonneg _))
        (fun j => ?_) (hgeo.mul_left (∫ p, ‖ψ p‖))
      calc ∫ p, ‖ψ p • R j p‖ ≤ ∫ p, ‖ψ p‖ * (B * q ^ j) :=
            integral_mono (hFint j).norm (hψi.mul_const _) (fun p => hFb j p)
        _ = (∫ p, ‖ψ p‖) * (B * q ^ j) := integral_mul_const _ _
    have hswap := integral_tsum_of_summable_integral_norm hFint hFsum
    have hpt : ∀ p, ∑' j, ψ p • R j p = ψ p • ∑' j, R j p := fun p => by
      simp only [Complex.real_smul]
      exact tsum_mul_left
    simp only [hpt] at hswap
    have hψG : ∀ p, ψ p • G p = ψ p • UV p + ψ p • (∑' j, R j p) + ψ p • W p := fun p => by
      simp only [hG, smul_add]
    have hGi' : ∫ p, ψ p • G p =
        (∫ p, ψ p • UV p) + ∑' j, (∫ p, ψ p • R j p) + ∫ p, ψ p • W p := by
      simp only [hψG]
      have e1 : ∫ p, (ψ p • UV p + ψ p • (∑' j, R j p) + ψ p • W p) =
          (∫ p, (ψ p • UV p + ψ p • (∑' j, R j p))) + ∫ p, ψ p • W p :=
        integral_add ((hint hUi).add (hint hTi)) (hint hWi)
      have e2 : ∫ p, (ψ p • UV p + ψ p • (∑' j, R j p)) =
          (∫ p, ψ p • UV p) + ∫ p, ψ p • (∑' j, R j p) :=
        integral_add (hint hUi) (hint hTi)
      rw [e1, e2, ← hswap]
    rw [htest ψ hψ hc hs, hGi']
  have hae := ae_eq_of_tested_eq hU hlocf hlocG hmain
  rw [ae_restrict_iff' measurableSet_ball]
  have h0 : ∀ᵐ p ∂(volume : Measure Plane), p ∉ ({0} : Set Plane) :=
    measure_eq_zero_iff_ae_notMem.1 (measure_singleton _)
  filter_upwards [hae, h0] with p hp hp0 hpb
  exact hp ⟨hpb, hp0⟩

end

end TiltedIsing.Impl.Height

