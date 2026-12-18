-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedChecklist
import TiltedIsing.Impl.RG.FiniteWindowStagedRootRegular
import TiltedIsing.Impl.RG.FiniteWindowStagedClusterBound
import TiltedIsing.Impl.RG.FiniteWindowStagedFactoring

/-! # Regular scalar roots on the selected finite windows -/

public section

open Filter TiltedIsing.Impl.Reference GMT20Parameters TwoBlock
open scoped Topology SchwartzMap ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The regular stages of the root estimate on the selected chart.
The threshold is common to the connected series and its cluster envelope. -/
theorem packet9StagedRegularRootBounds_of_ordinaryCap
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ t₀ : ℝ, 0 < t₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (u : ℝ) {m : ℕ}
        (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (H κ t : ℝ),
        let D := packet7C3SelectedChart P i
        packet7InitialRadius D / 2 ≤ 1 → 20 * Real.sqrt stagedWordConst ≤ H →
        16 * Real.sqrt (max 1 (384 / Real.pi^2)) ≤ H → 0 ≤ κ → 0 ≤ t → t ≤ t₀ →
        (∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, ∀ᶠ M : ℕ in atTop, StagedStepGuards ⟨D,L,h,M⟩ u) →
        Packet9JointStopGuards D u J → Packet9JointStopVacua D u J →
        Packet9JointStopTerminalVacuum D u J → Packet9StagedOrdinaryCap D u J H κ t →
        ∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, ∀ᶠ M : ℕ in atTop,
          let w : Window := ⟨D,L,h,M⟩
          ∀ j < jointStop w, Packet9PreparedRootBounds w u
            (packet9BareProfileFourier J (packet9InitialDensity D u)) (fun _ => PreparedTame w)
            (stagedSeminormOf w H) (fun n => 2^(n+1) * (n : ℝ)^n) j := by
  obtain ⟨ε, hε, hRoot⟩ := packet9PreparedShellRoot_regular_bound_of_ordinaryCap P
  obtain ⟨δ, hδ, hCluster⟩ := packet9StagedClusterBound_holds P
  refine ⟨min ε δ, lt_min hε hδ, ?_⟩
  intro i u m J H κ t D hD hH hH' hκ ht ht₀ hGuard hReg hVac hTerm hCap
  filter_upwards [hGuard, hReg, hVac, hTerm, hCap] with L hgL hrL hvL htL hcL hL
  filter_upwards [hgL hL, hrL hL, hvL hL, htL hL, hcL hL] with M hg hr hv hterm hcap
  intro w j hj n hn y hy
  let F := packet9BareProfileFourier J (packet9InitialDensity D u)
  let X := packet9PreparedShellCoordinates w u F j 0
  have hregular : Packet9TelescopeRegularity w u F (jointStop w) :=
    ⟨hv, hr.1, hr.2, hterm⟩
  have hScalar : (fun z => packet9PreparedShellCoordinates w u F j z ∅) =ᶠ[𝓝 0]
      (fun _ => 0) :=
    packet9PreparedShellCoordinates_scalar_eventually_zero w u J j hj.le hregular
  have hXzero : X ∅ = 0 := hScalar.eq_of_nhds
  have hX : X ∈ PreparedTame w := fun S hS => by
    rcases hS with rfl | hOdd
    · exact hXzero
    · exact packet9PreparedShellCoordinates_odd w u F j 0 S hOdd
  have hvac := stagedBaseVacuum_ne_zero w u F j hj (hv (j + 1) hj)
  have hSide := staged_side_ge_one_before_stop w hD j hj
  obtain ⟨hz, hz'⟩ := hg j hj
  refine hRoot i u j L hL M hj hz hSide H κ t hH hH' hκ ht (ht₀.trans (min_le_left _ _))
    X hX hvac (hcap j hj) ?_ n (by omega) y hy
  intro Y hY
  obtain ⟨ρ, hρ, hEnv⟩ := hCluster i u j L hL M F H κ t hz hz' hSide hH hκ ht
    (ht₀.trans (min_le_right _ _)) hvac (hcap j hj) hXzero (PreparedTame w) (fun _ h => h) Y hY
  refine ⟨ρ, hρ, fun S => ?_⟩
  obtain ⟨a, ha, hPrice⟩ := hEnv S
  refine ⟨a, ha, fun p z hz₀ => ?_⟩
  have hTame : z • Y ∈ PreparedTame w := fun U hU => by
    change z * Y U = 0
    rw [hY U hU, mul_zero]
  have hEq := staged_subst_add w X (z • Y) hTame
  rw [map_smul] at hEq
  simp only [stagedCumulantTest_apply, hEq]
  simpa only [stagedCumulantTest_apply] using hPrice p z hz₀

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
