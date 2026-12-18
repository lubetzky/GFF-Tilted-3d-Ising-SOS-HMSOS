-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceTerminalConnected
import all TiltedIsing.Impl.Transfer.LastModeMovingTerminalConnected
import all TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import all TiltedIsing.Impl.RG.FirstSourcesFiniteAlgebraNorm
import TiltedIsing.Impl.RG.ReferenceUVNormalizedLog
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! # Stability of the positive-source terminal contraction on the native stop -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Filter
open scoped FirstSourceGaussianBanach Topology

noncomputable section

local instance sourceTerminalStabilityRing (d : ℕ) : IsTopologicalRing (Algebra d) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra d) inferInstance

local instance sourceTerminalStabilitySMul (d : ℕ) : ContinuousSMul ℂ (Algebra d) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra d).norm_smul_le).continuousSMul

private theorem norm_sub_le_on_ball_of_contDiffAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → F} {x : E} (hf : ContDiffAt ℂ 1 f x) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ u v, ‖u - x‖ < r → ‖v - x‖ < r → ‖f u - f v‖ ≤ C * ‖u - v‖ := by
  obtain ⟨K, s, hs, hLip⟩ := hf.exists_lipschitzOnWith
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨r, max 1 (K : ℝ), hr, zero_lt_one.trans_le (le_max_left ..), ?_⟩
  intro u v hu hv
  have huv := hLip.dist_le_mul u
    (hsub (by simpa only [Metric.mem_ball, dist_eq_norm] using hu)) v
    (hsub (by simpa only [Metric.mem_ball, dist_eq_norm] using hv))
  rw [dist_eq_norm, dist_eq_norm] at huv
  exact huv.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))

private theorem norm_sub_le_on_zero_ball_of_contDiffAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → F} (hf : ContDiffAt ℂ 1 f 0) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ u v, ‖u‖ < r → ‖v‖ < r → ‖f u - f v‖ ≤ C * ‖u - v‖ := by
  simpa only [sub_zero] using norm_sub_le_on_ball_of_contDiffAt hf

private theorem norm_sub_pair_same_right {E : Type*} [NormedAddCommGroup E] (u v : E) :
    ‖(u, v) - (v, v)‖ = ‖u - v‖ := by
  simp [Prod.norm_def]

private theorem terminalReadout_stability_near_one :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ Z₀ Z₁ : Algebra 2,
      ‖Z₀ - 1‖ < r → ‖Z₁ - 1‖ < r →
      let a₀ := grassmannScalarPart 2 Z₀
      let a₁ := grassmannScalarPart 2 Z₁
      a₀ ≠ 0 ∧ a₁ ≠ 0 ∧
      ‖Complex.log (a₁ / a₀)‖ ≤ C * ‖Z₁ - Z₀‖ ∧
      ‖finiteVolumeConnectedInteraction (a₁⁻¹ • Z₁) -
        finiteVolumeConnectedInteraction (a₀⁻¹ • Z₀)‖ ≤ C * ‖Z₁ - Z₀‖ := by
  let a := (grassmannScalarPart 2).toContinuousLinearMap
  have ha : a 1 = 1 := referenceUV_scalarPart_one 2
  have hn : a 1 ≠ 0 := ha ▸ (by norm_num : (1 : ℂ) ≠ 0)
  let f (Z : Algebra 2) := finiteVolumeConnectedInteraction ((a Z)⁻¹ • Z)
  let lift := (Algebra.linearMap ℂ (Algebra 2)).toContinuousLinearMap
  have hnorm : ContDiffAt ℂ 1 (fun Z : Algebra 2 => (a Z)⁻¹ • Z) 1 := by
    have hLift : ContDiffAt ℂ 1 (fun Z => lift (a Z)⁻¹) (1 : Algebra 2) := lift.contDiff.contDiffAt.comp (1 : Algebra 2) (a.contDiff.contDiffAt.inv hn)
    have heq (Z : Algebra 2) : (a Z)⁻¹ • Z = lift (a Z)⁻¹ * Z :=
      Algebra.smul_def _ _
    simp only [heq]
    exact hLift.mul contDiffAt_id
  have hf : ContDiffAt ℂ 1 f 1 := by
    dsimp only [f, finiteVolumeConnectedInteraction]
    apply ContDiffAt.sum
    intro n _
    let c : ℂ := (-1) ^ (n - 1) / (n : ℂ)
    simp only [Algebra.smul_def]
    exact contDiffAt_const.mul ((hnorm.sub (contDiffAt_const (c := (1 : Algebra 2)))).pow n)
  obtain ⟨rf, Cf, hrf, hCf, hF⟩ := norm_sub_le_on_ball_of_contDiffAt hf
  let g (Z : Algebra 2 × Algebra 2) := Complex.log (a Z.1 / a Z.2)
  have hg : ContDiffAt ℂ 1 g (1, 1) := by
    have hdiv : ContDiffAt ℂ 1 (fun Z : Algebra 2 × Algebra 2 => a Z.1 / a Z.2) (1, 1) :=
      (a.contDiff.contDiffAt.comp (1, 1) contDiffAt_fst).div
        (a.contDiff.contDiffAt.comp (1, 1) contDiffAt_snd) hn
    exact (Complex.contDiffAt_log (by simp [ha, Complex.mem_slitPlane_iff])).comp (1, 1) hdiv
  obtain ⟨rg, Cg, hrg, hCg, hG⟩ := norm_sub_le_on_ball_of_contDiffAt hg
  obtain ⟨ra, hra, hA⟩ := Metric.eventually_nhds_iff.mp (a.continuous.continuousAt.eventually_ne hn)
  let r := min ra (min rf rg)
  refine ⟨r, max Cf Cg, lt_min hra (lt_min hrf hrg), hCf.trans_le (le_max_left ..), ?_⟩
  intro Z₀ Z₁ h₀ h₁ a₀ a₁
  have hn₀ := hA (show dist Z₀ 1 < ra by rw [dist_eq_norm]; exact h₀.trans_le (min_le_left ..))
  have hn₁ := hA (show dist Z₁ 1 < ra by rw [dist_eq_norm]; exact h₁.trans_le (min_le_left ..))
  have hr_f : r ≤ rf := (min_le_right ..).trans (min_le_left ..)
  have hr_g : r ≤ rg := (min_le_right ..).trans (min_le_right ..)
  have hpair (u v : Algebra 2) (hu : ‖u - 1‖ < r) (hv : ‖v - 1‖ < r) :
      ‖(u, v) - ((1, 1) : Algebra 2 × Algebra 2)‖ < rg := by
    rw [Prod.norm_def]
    exact max_lt (hu.trans_le hr_g) (hv.trans_le hr_g)
  have hlog := hG (Z₁, Z₀) (Z₀, Z₀) (hpair Z₁ Z₀ h₁ h₀) (hpair Z₀ Z₀ h₀ h₀)
  change a Z₀ ≠ 0 at hn₀
  change a Z₁ ≠ 0 at hn₁
  simp only [g, div_self hn₀, Complex.log_one, sub_zero, norm_sub_pair_same_right] at hlog
  refine ⟨hn₀, hn₁, hlog.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)), ?_⟩
  exact (hF Z₁ Z₀ (h₁.trans_le hr_f) (h₀.trans_le hr_f)).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))

/-- Uniform two-input stability of the selected terminal moment. A source
difference in the rescaled prepared action bounds both the relative
vacuum logarithm and the difference of the normalized connected actions
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem physicalT3_terminalSelectedSource_stability (b : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ m ≤ b, ∀ (g : Fin m → ℂ), (∀ i, ‖g i‖ ≤ B) →
      ∀ U₀ U₁ : Algebra (m + 2), ‖U₀‖ < η → ‖U₁‖ < η →
      let Z U := finiteVolumeShellMoment (Matrix.diagonal g)
        (lastModeGridRestriction (Fin.castAdd 2 : Fin m → Fin (m + 2)))
        (lastModeGridRestriction (Fin.natAdd m : Fin 2 → Fin (m + 2))) (NormedSpace.exp U)
      let a U := grassmannScalarPart 2 (Z U)
      a U₀ ≠ 0 ∧ a U₁ ≠ 0 ∧
      ‖Complex.log (a U₁ / a U₀)‖ ≤ C * ‖U₁ - U₀‖ ∧
      ‖finiteVolumeConnectedInteraction ((a U₁)⁻¹ • Z U₁) -
        finiteVolumeConnectedInteraction ((a U₀)⁻¹ • Z U₀)‖ ≤ C * ‖U₁ - U₀‖ := by
  obtain ⟨r, L, hr, hL, hRead⟩ := terminalReadout_stability_near_one
  have fixed (m : ℕ) : ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ (g : Fin m → ℂ), (∀ i, ‖g i‖ ≤ B) →
      ∀ U₀ U₁ : Algebra (m + 2), ‖U₀‖ < η → ‖U₁‖ < η →
      let Z U := finiteVolumeShellMoment (Matrix.diagonal g)
        (lastModeGridRestriction (Fin.castAdd 2 : Fin m → Fin (m + 2)))
        (lastModeGridRestriction (Fin.natAdd m : Fin 2 → Fin (m + 2))) (NormedSpace.exp U)
      let a U := grassmannScalarPart 2 (Z U)
      a U₀ ≠ 0 ∧ a U₁ ≠ 0 ∧
      ‖Complex.log (a U₁ / a U₀)‖ ≤ C * ‖U₁ - U₀‖ ∧
      ‖finiteVolumeConnectedInteraction ((a U₁)⁻¹ • Z U₁) -
        finiteVolumeConnectedInteraction ((a U₀)⁻¹ • Z U₀)‖ ≤ C * ‖U₁ - U₀‖ := by
    let ξ := lastModeGridRestriction (Fin.castAdd 2 : Fin m → Fin (m + 2))
    let ψ := lastModeGridRestriction (Fin.natAdd m : Fin 2 → Fin (m + 2))
    obtain ⟨K, hK, hmoment⟩ := lastMode_terminalPartialMoment_bound ξ ψ B hB
    obtain ⟨s, M, hs, hM, hexp⟩ := norm_sub_le_on_zero_ball_of_contDiffAt
      ((NormedSpace.exp_analytic (𝕂 := ℂ) (𝔸 := Algebra (m + 2)) (0 : Algebra (m + 2))).contDiffAt)
    let D := K * M
    have hD : 0 < D := mul_pos hK hM
    refine ⟨min s (r / D), L * D, lt_min hs (div_pos hr hD), mul_pos hL hD, ?_⟩
    intro g hg U₀ U₁ h₀ h₁ Z a
    have hm (U V : Algebra (m + 2)) (hU : ‖U‖ < s) (hV : ‖V‖ < s) :
        ‖Z U - Z V‖ ≤ D * ‖U - V‖ := by
      have heq : Z U - Z V = finiteVolumeShellMoment (Matrix.diagonal g) ξ ψ
          (NormedSpace.exp U - NormedSpace.exp V) := by
        simp only [finiteVolumeShellMoment, map_sub, Z, ξ, ψ]
      rw [heq, mul_assoc]
      exact (hmoment g hg _).trans (mul_le_mul_of_nonneg_left
        (hexp U V hU hV) hK.le)
    have hZzero : Z 0 = 1 := by
      simp only [Z, NormedSpace.exp_zero]
      exact lastMode_terminalPartialMoment_one (Matrix.diagonal g) ξ ψ
    have hZ (U : Algebra (m + 2)) (hU : ‖U‖ < min s (r / D)) : ‖Z U - 1‖ < r := by
      rw [← hZzero]
      refine (hm U 0 (hU.trans_le (min_le_left ..)) (by rw [show ‖(0 : Algebra (m + 2))‖ = 0 from norm_zero]; exact hs)).trans_lt ?_
      rw [show U - 0 = U from sub_zero U, mul_comm]
      exact (lt_div_iff₀ hD).mp (hU.trans_le (min_le_right ..))
    obtain ⟨ha₀, ha₁, hscalar, hconn⟩ := hRead (Z U₀) (Z U₁) (hZ U₀ h₀) (hZ U₁ h₁)
    have hdiff := hm U₁ U₀ (h₁.trans_le (min_le_left ..)) (h₀.trans_le (min_le_left ..))
    exact ⟨ha₀, ha₁, hscalar.trans (by rw [mul_assoc]; gcongr),
      hconn.trans (by rw [mul_assoc]; gcongr)⟩
  induction b with
  | zero =>
    obtain ⟨η, C, hη, hC, h⟩ := fixed 0
    exact ⟨η, C, hη, hC, fun m hm => Nat.eq_zero_of_le_zero hm ▸ h⟩
  | succ b ih =>
    obtain ⟨η, C, hη, hC, h⟩ := ih
    obtain ⟨η', C', hη', hC', h'⟩ := fixed (b + 1)
    refine ⟨min η η', max C C', lt_min hη hη', hC.trans_le (le_max_left ..), ?_⟩
    intro m hm g hg U₀ U₁ h₀ h₁ Z a
    rcases Nat.lt_or_eq_of_le hm with hm | rfl
    · obtain ⟨h₀', h₁', hs, hc⟩ := h m (Nat.le_of_lt_succ hm) g hg U₀ U₁
        (h₀.trans_le (min_le_left ..)) (h₁.trans_le (min_le_left ..))
      exact ⟨h₀', h₁', hs.trans (by gcongr; exact le_max_left ..),
        hc.trans (by gcongr; exact le_max_left ..)⟩
    · obtain ⟨h₀', h₁', hs, hc⟩ := h' g hg U₀ U₁
        (h₀.trans_le (min_le_right ..)) (h₁.trans_le (min_le_right ..))
      exact ⟨h₀', h₁', hs.trans (by gcongr; exact le_max_right ..),
        hc.trans (by gcongr; exact le_max_right ..)⟩

end

end TiltedIsing.Impl.RG.Packet3
