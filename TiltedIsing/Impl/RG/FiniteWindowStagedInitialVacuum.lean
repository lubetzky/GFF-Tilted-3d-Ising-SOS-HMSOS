-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVPhysicalPeriodBall
import TiltedIsing.Impl.RG.FiniteWindowStagedInitialWindow

/-! # The finite UV vacuum on a smaller closed coupling disc -/

public section

open Filter Metric TiltedIsing.Impl.Reference GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann
open scoped ENNReal NNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The zero-source restriction of the physical UV ball supplies the
stage-zero vacuum on every smaller closed disc, with one cutoff threshold
for the entire disc at each period. -/
theorem packet9StageZero_vacuum_of_physicalRescaledBall
    (D : AdaptedInfraredCutoffData) {r R : ℝ≥0} (hr : r < R)
    (hBall : ∀ {L : ℝ}, 0 < L → 1 ≤ (packet7InitialRadius D / 2) * L →
      Packet9UVPhysicalRescaledBallAt D L (Fin.elim0 : Fin 0 → ℤˣ) (Fin.elim0 : Fin 0 → ℤ × ℤ) R) :
    ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
      ∀ z ∈ closedBall (0 : ℂ) r,
        scalarPart (gmt20NativeUVWeight (packet7C3Parameters D) packet7C3UVProfile
          (packet7InitialRadius D) packet7Gaussian z L M) ≠ 0 := by
  obtain ⟨_, _, _, hWin⟩ := packet9StageZero_eventually_nativeTop D
  filter_upwards [hWin] with L hLwin hL
  obtain ⟨δ, hδ, B, hVac, _⟩ := hBall hL (hLwin hL).1
  have hN := (tendsto_natCast_atTop_atTop (R := ℤ)).eventually hVac
  filter_upwards [hN] with M hM z hz
  have hR : ‖z‖ < (R : ℝ) :=
    (mem_closedBall_zero_iff.mp hz).trans_lt (by exact_mod_cast hr)
  have hZ : (z, (0 : Fin 0 → ℂ)) ∈ Metric.eball (0 : ℂ × (Fin 0 → ℂ)) (R : ℝ≥0∞) := by
    rw [Metric.mem_eball, ← ENNReal.ofReal_coe_nnreal, edist_lt_ofReal]
    change dist (z, (0 : Fin 0 → ℂ)) (0, 0) < (R : ℝ)
    simpa only [Prod.dist_eq, dist_self, dist_zero_right, max_eq_left (norm_nonneg z)] using hR
  simpa only [Prod.fst, Prod.snd, smul_zero, gmt20SignedUVWeight_zero] using hM (z, 0) hZ

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
