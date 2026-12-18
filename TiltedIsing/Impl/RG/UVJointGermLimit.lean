-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVJointTaylor
public import TiltedIsing.Impl.RG.UVRetainedCoordinates
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Cutoff limits of positive-field UV joint source germs -/

public section

open Filter
open scoped ENNReal NNReal Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TwoBlock GMT20Parameters

/-- A common majorant and coefficientwise norm convergence of the
physical positive-field joint series give its analytic limit on that
same ball, with convergence of each mixed Taylor coefficient. -/
theorem packet9UV_jointGerm_limit_of_projectedSeries
    (D : AdaptedInfraredCutoffData) (L : ℝ) {m : ℕ}
    (J : Fin m → ℤˣ → ℝ × ℝ → ℂ)
    (S : Finset (Fin (4 * irDim (packet7InitialRadius D) L)))
    {R : ℝ≥0} (hR : 0 < R)
    (pN : ℤ → FormalMultilinearSeries ℂ (ℂ × (Fin m → ℂ)) ℂ)
    (p : FormalMultilinearSeries ℂ (ℂ × (Fin m → ℂ)) ℂ) (B : ℕ → ℝ) :
    let c := packet7InitialRadius D
    let raw N g t := coordV2 S (gmt20NativeRestrictModes c c L
      (gmt20SignedUVWeight (packet7C3Parameters D) packet7C3UVProfile
        c packet7Gaussian g J L N t))
    Summable (fun n => B n * (R : ℝ)^n) →
    (∀ᶠ N : ℤ in atTop, ∀ n, ‖pN N n‖ ≤ B n) →
    (∀ n, Tendsto (fun N => pN N n) atTop (𝓝 (p n))) →
    (∀ᶠ N : ℤ in atTop, HasFPowerSeriesOnBall
      (fun z : ℂ × (Fin m → ℂ) => raw N z.1 z.2) (pN N) 0 R) →
    let F g t := limUnder (atTop : Filter ℤ) (fun N => raw N g t)
    HasFPowerSeriesOnBall (fun z : ℂ × (Fin m → ℂ) => F z.1 z.2) p 0 R ∧
      ∀ r, Tendsto (fun N => taylorV2 r (raw N)) atTop (𝓝 (taylorV2 r F)) := by
  intro c raw hSum hBound hLimit hFinite F
  have hNorm (n : ℕ) : ‖p n‖ ≤ B n :=
    le_of_tendsto (hLimit n).norm (hBound.mono fun _ h => h n)
  have hRadius : (R : ℝ≥0∞) ≤ p.radius :=
    FormalMultilinearSeries.le_radius_of_summable_norm _
      (hSum.of_nonneg_of_le (fun n => by positivity) (fun n =>
        mul_le_mul_of_nonneg_right (hNorm n) (by positivity)))
  have hP : HasFPowerSeriesOnBall (fun z : ℂ × (Fin m → ℂ) => F z.1 z.2) p 0 R := by
    refine ⟨hRadius, by exact_mod_cast hR, ?_⟩
    intro z hz
    simp only [zero_add]
    have hz' : ‖z‖ ≤ (R : ℝ) := by exact_mod_cast (mem_eball_zero_iff.mp hz).le
    have hTerm (n : ℕ) : Tendsto (fun N => pN N n (fun _ => z)) atTop
        (𝓝 (p n (fun _ => z))) :=
      (continuous_eval_const (fun _ : Fin n => z)).continuousAt.tendsto.comp (hLimit n)
    have hDom : ∀ᶠ N : ℤ in atTop, ∀ n, ‖pN N n (fun _ => z)‖ ≤ B n * (R : ℝ)^n := by
      filter_upwards [hBound] with N hN n
      refine ((pN N n).le_opNorm _).trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul (hN n) (pow_le_pow_left₀ (norm_nonneg _) hz' _) (by positivity)
        ((norm_nonneg _).trans (hN n))
    have hCutoff := tendsto_tsum_of_dominated_convergence hSum hTerm hDom
    have hEq := hFinite.mono fun N hN => by
      simpa only [zero_add] using (hN.hasSum hz).tsum_eq
    have hValue : F z.1 z.2 = ∑' n, p n (fun _ => z) := (hCutoff.congr' hEq).limUnder_eq
    rw [hValue]
    exact (p.summable_norm_apply (Metric.eball_subset_eball hRadius hz)).of_norm.hasSum
  refine ⟨hP, fun r => ?_⟩
  let v (i : Fin (m+r)) : ℂ × (Fin m → ℂ) :=
    if hi : i.val < r then (1, 0) else (0, Pi.single ⟨i.val-r, by omega⟩ 1)
  let d : ℂ := ((r.factorial : ℂ) * (m.factorial : ℂ))⁻¹
  have hTaylor := taylorV2_eq_jointIteratedFDeriv r F hP.analyticAt
  change taylorV2 r F = d * iteratedFDeriv ℂ (m+r)
    (fun z => F z.1 z.2) 0 v at hTaylor
  rw [hTaylor, hP.iteratedFDeriv_eq_sum_of_completeSpace v]
  refine ((tendsto_finsetSum (Finset.univ : Finset (Equiv.Perm (Fin (m+r)))) fun σ _ =>
    (continuous_eval_const (fun i => v (σ i))).continuousAt.tendsto.comp (hLimit (m+r))).const_mul d).congr' ?_
  filter_upwards [hFinite] with N hN
  have hN' := taylorV2_eq_jointIteratedFDeriv r (raw N) hN.analyticAt
  change taylorV2 r (raw N) = d * iteratedFDeriv ℂ (m+r)
    (fun z => raw N z.1 z.2) 0 v at hN'
  rw [hN', hN.iteratedFDeriv_eq_sum_of_completeSpace v]
  rfl

end TiltedIsing.Impl.RG.Weak51
