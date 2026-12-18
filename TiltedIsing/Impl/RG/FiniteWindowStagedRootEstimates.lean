-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedRootSelected
import TiltedIsing.Impl.RG.FiniteWindowStagedTerminalRoot
import TiltedIsing.Impl.RG.FiniteWindowStagedTerminalAction
import TiltedIsing.Impl.RG.FiniteWindowStagedClusterBound

/-! # Regular and terminal roots on the same selected finite windows -/

public section

open Filter TiltedIsing.Impl.Reference GMT20Parameters TwoBlock
open scoped Topology SchwartzMap ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The ordinary cap, cluster envelope, and finite-window regularity give
the two scalar root estimates with one threshold and one derivative
sequence. Both are uniform in the period, window and stage. -/
theorem packet9StagedRootEstimates_of_ordinaryCap
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n) ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (u : ℝ) {m : ℕ}
        (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (H κ t : ℝ),
        let D := packet7C3SelectedChart P i
        packet7InitialRadius D / 2 ≤ 1 → 20 * Real.sqrt stagedWordConst ≤ H →
        16 * Real.sqrt (max 1 (384 / Real.pi^2)) ≤ H →
        16 * Real.sqrt (max 1 (169 / (4 * Real.pi))) ≤ H →
        0 ≤ κ → 0 ≤ t → t ≤ t₀ →
        (∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, ∀ᶠ M : ℕ in atTop, StagedStepGuards ⟨D,L,h,M⟩ u) →
        Packet9JointStopGuards D u J → Packet9JointStopVacua D u J →
        Packet9JointStopTerminalVacuum D u J → Packet9StagedOrdinaryCap D u J H κ t →
        Packet9StagedRootEstimates D u J H r := by
  obtain ⟨ε, hε, hRegular⟩ := packet9StagedRegularRootBounds_of_ordinaryCap P
  obtain ⟨δ, hδ, hCluster⟩ := packet9StagedClusterBound_holds P
  obtain ⟨τ, hτ, hAction⟩ := stagedTerminalSeminorm_le_of_ordinaryCap P
  let f (n : ℕ) : ℝ := 2^(n+1) * (n : ℝ)^n
  let g (n : ℕ) : ℝ := (2 * 8^n * (n : ℝ)^n)
  have hf (n) : 0 ≤ f n := by unfold f; positivity
  have hg (n) : 0 ≤ g n := by unfold g; positivity
  refine ⟨min (min ε δ) (min τ (1/16384)), lt_min (lt_min hε hδ) (lt_min hτ (by norm_num)),
    fun n => f n + g n, fun n => add_nonneg (hf n) (hg n), ?_⟩
  intro i u m J H κ t D hD hH hH' hH'' hκ ht ht₀ hGuard hReg hVac hTerm hCap
  have ht₁ := ht₀.trans (min_le_left _ _)
  have ht₂ := ht₀.trans (min_le_right _ _)
  have hRegRoots := hRegular i u J H κ t hD hH hH' hκ ht (ht₁.trans (min_le_left _ _))
    hGuard hReg hVac hTerm hCap
  have hSize : Tendsto (fun L => packet9TorusSize D L 0) atTop atTop :=
    (tendsto_id.atTop_mul_const (div_pos D.shell.dStar.property (by positivity) :
      0 < infraredScale D.shell 0)).atTop_div_const
      (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  filter_upwards [hGuard, hReg, hVac, hTerm, hCap, hRegRoots, hSize.eventually_ge_atTop 16]
    with L hgL hrL hvL htL hcL hRootL hSizeL hL
  filter_upwards [hgL hL, hrL hL, hvL hL, htL hL, hcL hL, hRootL hL]
    with M hGuardM hr hv hterm hcap hRoot
  intro w j hj n hn y hy
  let F := packet9BareProfileFourier J (packet9InitialDensity D u)
  have hProd : 0 ≤ ∏ i, stagedSeminormOf w H j (y i) :=
    Finset.prod_nonneg fun _ _ => apply_nonneg _ _
  rcases hj.lt_or_eq with hj | rfl
  · exact (hRoot j hj n hn y hy).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hg n)) hProd)
  have hStop : 0 < jointStop w := by
    have hFloor : 2 ≤ ⌊packet9TorusSize w.D w.L 0 / 8⌋₊ :=
      (Nat.le_floor_iff (by positivity)).2 (by change 16 ≤ packet9TorusSize w.D w.L 0 at hSizeL; linarith)
    unfold jointStop
    exact (Nat.le_log2 (by omega)).mpr (by simpa using hFloor : 2^1 ≤ _)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hStop.ne'
  have hk' : k < jointStop w := by omega
  have hregular : Packet9TelescopeRegularity w u F (jointStop w) := ⟨hv, hr.1, hr.2, hterm⟩
  have hTame (a : ℕ) (ha : a ≤ jointStop w) :
      packet9PreparedShellCoordinates w u F a 0 ∈ PreparedTame w := by
    have hScalar : (fun z => packet9PreparedShellCoordinates w u F a z ∅) =ᶠ[𝓝 0] (fun _ => 0) :=
      packet9PreparedShellCoordinates_scalar_eventually_zero w u J a ha hregular
    intro S hS
    rcases hS with rfl | hOdd
    · exact hScalar.eq_of_nhds
    · exact packet9PreparedShellCoordinates_odd w u F a 0 S hOdd
  have hSize₈ : 8 ≤ packet9TorusSize w.D w.L 0 := (by norm_num : (8 : ℝ) ≤ 16).trans hSizeL
  obtain ⟨hz, hz'⟩ := hGuardM k hk'
  have hSide := staged_side_ge_one_before_stop w hD k hk'
  have hvac := stagedBaseVacuum_ne_zero w u F k hk' (hv (k + 1) hk')
  let X := packet9PreparedShellCoordinates w u F k 0
  have hXzero := hTame k hk'.le ∅ (Or.inl rfl)
  obtain ⟨ρ, hρ, hEnv⟩ := hCluster i u k L hL M F H κ t hz hz' hSide hH hκ ht
    (ht₁.trans (min_le_right _ _)) hvac (hcap k hk') hXzero (PreparedTame w) (fun _ h => h)
    0 (by intro S _; rfl)
  have hSum (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :
      Summable fun n => ‖stagedCumulantTest w u k S n (fun _ => X)‖ := by
    obtain ⟨a, ha, hPrice⟩ := hEnv S
    refine ha.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    simpa only [norm_zero, zero_smul, add_zero] using hPrice n 0 (by simpa using hρ)
  have hSmall := hAction i u k L hL M F hSize₈ hk.symm hz hSide H κ t hH hκ ht
    (ht₂.trans (min_le_left _ _)) (hTame k hk'.le) (hcap k hk') hSum
  have hSmall' : stagedSeminormOf w H (jointStop w)
      (packet9PreparedShellCoordinates w u F (jointStop w) 0) ≤ 1/8 := by
    have ht' := ht₂.trans (min_le_right _ _)
    exact hSmall.trans (by linarith)
  exact (stagedTerminalRoot_bound_of_smallSeminorm w hSize₈ u H hH'' _
    (hTame _ le_rfl) hSmall' n (by omega) y hy).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hf n)) hProd)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
