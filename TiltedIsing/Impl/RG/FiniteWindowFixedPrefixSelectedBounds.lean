-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedSelectedGuards
public import TiltedIsing.Impl.RG.FiniteWindowStagedVacuaOnSelected
import TiltedIsing.Impl.RG.FiniteWindowFixedPrefixStagedVacuum
import TiltedIsing.Impl.RG.FiniteWindowFixedStopTail
import Mathlib.Tactic

/-! # Uniform cutoff bounds along a fixed regular prefix -/

public section

open Filter TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock
open scoped ENNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- At each fixed depth the selected cap gives a positive vacuum floor
independent of the UV cutoff. The floor is allowed to depend on the period. -/
theorem packet9FixedPrefix_finiteBounds_of_ordinaryCap
    {Ws : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember Ws support s b) :
    ∃ t₀ > (0 : ℝ), ∀ (i : Ws.weights × DressedSourceParameter s.val b) (u : ℝ)
      {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (H : ℕ) (A κ t : ℝ),
    let D := packet7C3SelectedChart P i
    let F := packet9BareProfileFourier J (packet9InitialDensity D u)
    20 * Real.sqrt stagedWordConst ≤ A → 0 ≤ κ → t ≤ t₀ →
    (∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, ∀ᶠ M : ℕ in atTop,
      StagedStepGuards ⟨D,L,h,M⟩ u) →
    Packet9StagedOrdinaryCap D u J A κ t → Packet9JointStopVacua D u J →
    ∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, ∀ᶠ M : ℕ in atTop,
      let w : Window := ⟨D,L,h,M⟩
      ∀ j < H, ‖zAt w u j‖ ≤ 1 / 2 ∧
        (1 / 2 : ℝ)^(4 * irDim (packet7InitialRadius D) L + 1) ≤
          ‖scalarPart (W w u F (j + 1) 0)‖ := by
  obtain ⟨t₀, ht₀, hFloor⟩ := packet9FixedPrefix_vacuumNorm_succ_ge_of_ordinaryCap P
  refine ⟨t₀, ht₀, ?_⟩
  intro i u m J H A κ t D F hA hκ ht hGuard hCap hVac
  have hSize (j : ℕ) : ∀ᶠ L : ℝ in atTop, 8 ≤ packet9TorusSize D L j := by
    have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
    have hT : Tendsto (fun L => packet9TorusSize D L j) atTop atTop :=
      (tendsto_id.atTop_mul_const hs).atTop_div_const
        (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
    exact hT.eventually_ge_atTop 8
  filter_upwards [hSize 0, hSize H, hGuard, hCap, hVac] with L h0 hH hGL hCL hVL h
  filter_upwards [hGL h, hCL h, hVL h] with M hG hC hV
  intro w j hj
  have hjw : j < jointStop w := hj.trans_le (packet9_le_jointStop_of_torusSize D L h M H h0 hH)
  have hz := (hG j hjw).1
  exact ⟨hz, hFloor i u L h M j F A κ hjw hz hA hκ
    ((hC j hjw).trans (ENNReal.ofReal_le_ofReal ht)) (hV j hjw.le)⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
