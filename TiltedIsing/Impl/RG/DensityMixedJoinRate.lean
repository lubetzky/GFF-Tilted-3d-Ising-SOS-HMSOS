-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityMixedJoinLimits
public import TiltedIsing.Impl.Reference.Geometric
import Mathlib.Tactic

/-! # Quarter-rate bounds from signed two-source joins -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter Finset TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG GMT20Parameters TwoBlock

private theorem sum_joinWeights_le {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (hsr : s < r)
    {k j : ℕ} (hkj : k ≤ j) :
    (∑ t ∈ Ico k j, s ^ (j - (t + 1)) * r ^ (t - k)) ≤
      r ^ (j - k) / (r * (1 - s / r)) := by
  have hgap : 0 < 1 - s / r := sub_pos.mpr ((div_lt_one hr).mpr hsr)
  rcases hkj.eq_or_lt with rfl | hlt
  · simp only [Ico_self, sum_empty, Nat.sub_self, pow_zero]
    positivity
  let n := j - (k + 1)
  have hn : j - k = n + 1 := by omega
  rw [sum_Ico_eq_sum_range, hn, show r ^ (n + 1) / (r * (1 - s / r)) =
    r ^ n / (1 - s / r) by rw [pow_succ]; field_simp]
  refine le_trans (le_of_eq ?_) (geometric_convolution_le hr hs hsr n)
  apply sum_congr rfl
  intro t ht
  have htn := mem_range.mp ht
  rw [show j - (k + t + 1) = n - t by omega, show k + t - k = t by omega]

/-- The mixed receiving scalar spends the quarter-rate along the first
label and a faster rate after the join. Each join is priced on its signed
scalar readout, including the propagated joint seed and the terminal join. -/
theorem nativeReceivingMixed_evolution_eventually_le_of_join_bounds
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {k j : ℕ} (hk : k ≤ j)
    (Y : (L : ℝ) → ℕ → Alg (irDim (packet7InitialRadius D) L))
    (X H : (L : ℝ) → Alg (irDim (packet7InitialRadius D) L))
    {s A B C : ℝ} (hs : 0 ≤ s) (hsr : s < decay (1 / 4)) (hC : 0 ≤ C) :
    let r := decay (1 / 4)
    let R L := trimSourceTransfer (fun t => nativeReceivingPairStep D g L t (Y L t))
      (fun t => (nativeOutgoingProbe D g w L t).comp (LinearMap.fst ℂ _ _))
      (fun t => (nativeSourceUnit D g w L t, 0))
    let U L := nativeReceivingRemainder D g w L
    let T L := nativeReceivingTransfer D g L
    let emit L := scalarPart.comp (nativeReceivingMixed D g L j (Y L j))
    (∀ᶠ L in atTop, ‖emit L (sourceRemainderEvolution (U L) k j (X L), 0)‖ ≤
      A * r ^ (j - k)) →
    (∀ᶠ L in atTop, ‖emit L (0, sourceRemainderEvolution (T L) k j (H L))‖ ≤
      B * r ^ (j - k)) →
    (∀ t ∈ Ico k j, ∀ᶠ L in atTop, ‖emit L
      (0, sourceRemainderEvolution (T L) (t + 1) j
        (((R L) t (sourceRemainderEvolution (U L) k t (X L), 0)).2))‖ ≤
      C * (s ^ (j - (t + 1)) * r ^ (t - k))) →
    ∀ᶠ L in atTop, ‖emit L (sourceRemainderEvolution (R L) k j (X L, H L))‖ ≤
      (A + B + C / (r * (1 - s / r))) * r ^ (j - k) := by
  intro r R U T emit hTerminal hSeed hJoin
  have hJoin' := (eventually_all_finset (Ico k j)).mpr hJoin
  filter_upwards [hTerminal, hSeed, hJoin'] with L hTerm hH hEach
  let join t := emit L (0, sourceRemainderEvolution (T L) (t + 1) j
    (((R L) t (sourceRemainderEvolution (U L) k t (X L), 0)).2))
  have hSum : ‖∑ t ∈ Ico k j, join t‖ ≤ C * (r ^ (j - k) / (r * (1 - s / r))) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum hEach).trans ?_)
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_joinWeights_le (decay_pos _) hs hsr hk) hC
  rw [nativeReceivingMixed_evolution_scalar_eq_join_sum D g w L (Y L) k j (X L) (H L)]
  change ‖emit L (sourceRemainderEvolution (U L) k j (X L), 0) +
    emit L (0, sourceRemainderEvolution (T L) k j (H L)) + ∑ t ∈ Ico k j, join t‖ ≤ _
  calc
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ A * r ^ (j - k) + B * r ^ (j - k) + C * (r ^ (j - k) / (r * (1 - s / r))) :=
      add_le_add (add_le_add hTerm hH) hSum
    _ = _ := by ring

end TiltedIsing.Impl.Reference.Packet7R1
