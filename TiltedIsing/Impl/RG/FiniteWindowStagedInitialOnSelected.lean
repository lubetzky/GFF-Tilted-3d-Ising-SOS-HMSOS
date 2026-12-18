-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedInitialSelected
import TiltedIsing.Impl.RG.FiniteWindowStagedFullProfileBounds

/-! # The stage-zero jet estimate on the selected charts -/

public section

open Filter MeasureTheory Set
open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock
open scoped ENNReal NNReal SchwartzMap BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TwoRun Packet7R1

/-- The selected chart and its physical UV ball give the stage-zero estimate
for the actual Schwartz tests on a common coupling disc. -/
theorem packet9StagedInitialJetEstimates_on_selected_of_physicalBall
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {v : {x : ℝ // 0 < x}} (P : VacuumPacketOneMember W support v b)
    (H : ℝ) (hH : 0 < H) {R₀ : ℝ≥0} (hR₀ : 0 < R₀)
    (hBall : ∀ i : W.weights × DressedSourceParameter v.val b,
      let D := packet7C3SelectedChart P i
      ∀ {L : ℝ}, 0 < L → 1 ≤ (packet7InitialRadius D / 2) * L →
        Packet9UVPhysicalRescaledBallAt D L (Fin.elim0 : Fin 0 → ℤˣ)
          (Fin.elim0 : Fin 0 → ℤ × ℤ) R₀) :
    ∃ δ > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter v.val b) (u : ℝ), |u| < δ →
      ∀ {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)),
        ∃ B : ℕ → ℝ, Packet9StagedInitialJetEstimates (packet7C3SelectedChart P i) u J H B := by
  classical
  obtain ⟨δ, hδ, hInit⟩ :=
    packet9StagedInitialJetEstimates_on_selected_of_physicalBall_and_fullProfileBounds
      P H hH hR₀ hBall
  refine ⟨δ, hδ, fun i u hu m J => ?_⟩
  let D := packet7C3SelectedChart P i
  let s := packet7InitialRadius D / 2
  have hs : 0 < s := packet7InitialRadius_half_pos D
  have hNorm (p : Fin m × Bool) := packet9StageZero_fullProfile_norms D (J p.1 p.2)
  choose B C hBC using hNorm
  let Bsum := ∑ p, ENNReal.ofReal (B p)
  let Csum := ∑ p, max 0 (C p)
  have hFin : Bsum < ⊤ := ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top
  refine hInit i u hu J Bsum Csum hFin ?_
  filter_upwards [eventually_ge_atTop (1 / s)] with L hlarge hL
  have hSide : 1 ≤ s * L := by
    simpa only [mul_comm s L] using (div_le_iff₀ hs).mp hlarge
  dsimp only
  intro k ω
  have h := hBC (k, ω) L hL hSide
  have hB : ENNReal.ofReal (B (k, ω)) ≤ Bsum := by
    unfold Bsum
    exact Finset.single_le_sum (f := fun p => ENNReal.ofReal (B p))
      (fun _ _ => zero_le) (Finset.mem_univ (k, ω))
  have hC : max 0 (C (k, ω)) ≤ Csum := by
    unfold Csum
    exact Finset.single_le_sum (f := fun p => max 0 (C p))
      (fun p _ => le_max_left 0 (C p)) (Finset.mem_univ (k, ω))
  exact ⟨h.1.trans hB, fun x => (h.2 x).trans ((le_max_right 0 _).trans hC)⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
