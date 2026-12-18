-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedChecklist
public import TiltedIsing.Impl.RG.FiniteWindowStagedInitialVacuum
import TiltedIsing.Impl.RG.FiniteWindowJointStopPhysicalVacua
import TiltedIsing.Impl.RG.FiniteWindowJointStopTerminalVacuum
import TiltedIsing.Impl.RG.FiniteWindowStagedVacuumCap
import all TiltedIsing.Impl.RG.FiniteWindowSourceBlocks
import TiltedIsing.Impl.Reference.C3FixedStopGaussian
import TiltedIsing.Impl.Reference.ContinuumSelectedParameters
import TiltedIsing.Impl.Reference.W4UniformChartBounds

/-! # The prepared vacua from the staged ordinary cap -/

public section

open Filter Metric TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference
open GMT20Parameters TwoBlock
open scoped ENNReal NNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open Packet7R1

/-- The slope bound in the staged step guards gives both nonvanishing
conditions of the physical pre-stop history. -/
theorem packet9JointStopGuards_of_stagedStepGuards
    (D : AdaptedInfraredCutoffData) (u : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hGuards : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
      StagedStepGuards ⟨D,L,hL,M⟩ u) :
    Packet9JointStopGuards D u J := by
  filter_upwards [hGuards] with L hgL hL
  filter_upwards [hgL hL] with M hg
  refine ⟨fun j hj => ?_, fun j hj n => ?_⟩
  · have hz := (hg j hj).1
    intro he
    rw [eq_neg_of_add_eq_zero_right he, norm_neg, norm_one] at hz
    norm_num at hz
  · exact packet7C3_ratioGuard _ _ j _ ((hg j hj).1.trans_lt (by norm_num)) _

/-- A common UV vacuum disc and the same ordinary cap used by the staged
derivative estimates suffice for all physical history vacua. -/
theorem packet9JointStopVacua_on_selected_of_physicalBall_and_ordinaryCap
    {Ws : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember Ws support s b)
    {R₀ : ℝ≥0} (hR₀ : 0 < R₀)
    (hBall : ∀ i : Ws.weights × DressedSourceParameter s.val b,
      let D := packet7C3SelectedChart P i
      ∀ {L : ℝ}, 0 < L → 1 ≤ (packet7InitialRadius D / 2) * L →
        Packet9UVPhysicalRescaledBallAt D L (Fin.elim0 : Fin 0 → ℤˣ)
          (Fin.elim0 : Fin 0 → ℤ × ℤ) R₀) :
    ∃ t₀ > (0 : ℝ), ∃ d > (0 : ℝ),
    ∀ (i : Ws.weights × DressedSourceParameter s.val b) (u : ℝ) {m : ℕ}
      (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (H κ t : ℝ),
      let D := packet7C3SelectedChart P i
      |u| < d → 20 * Real.sqrt stagedWordConst ≤ H → 0 ≤ κ → t ≤ t₀ →
      (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop, StagedStepGuards ⟨D,L,hL,M⟩ u) →
      Packet9StagedOrdinaryCap D u J H κ t →
      Packet9JointStopVacua D u J := by
  obtain ⟨t₀, ht₀, hLog⟩ := stagedVacuumLog_summable_of_ordinaryCap_of_fieldWeightFloor P
    (packet9StagedVacuumFieldWeightFloor_holds P)
  let R : ℝ≥0 := R₀ / 2
  have hR : 0 < R := div_pos hR₀ (by norm_num)
  have hRlt : R < R₀ := div_lt_self hR₀ (by norm_num)
  refine ⟨t₀, ht₀, (R : ℝ), by exact_mod_cast hR, ?_⟩
  intro i u m J H κ t D hu hH hκ ht hGuard hCap
  have hD : packet7InitialRadius D / 2 ≤ 1 :=
    (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2.2.trans (by norm_num)
  have hUV := packet9StageZero_vacuum_of_physicalRescaledBall D hRlt (hBall i)
  have huR : (u : ℂ) ∈ closedBall (0 : ℂ) R := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact hu.le
  filter_upwards [hUV, hGuard, hCap] with L hUVL hGL hCL hL
  filter_upwards [hUVL hL, hGL hL, hCL hL] with M hUVw hGw hCw
  let w : Window := ⟨D,L,hL,M⟩
  let F := packet9BareProfileFourier J (packet9InitialDensity D u)
  intro j
  induction j with
  | zero =>
    intro _
    change scalarPart (gmt20SignedUVWeight _ _ _ _ (u : ℂ) F L (M : ℤ) 0) ≠ 0
    rw [gmt20SignedUVWeight_zero]
    exact hUVw u huR
  | succ j ih =>
    intro hj
    have hj' : j < jointStop w := hj
    have hs := hLog i u j L hL M (hGw j hj').1 (staged_side_ge_one_before_stop w hD j hj')
      κ H hκ hH (packet9PreparedShellCoordinates w u F j 0)
      ((hCw j hj').trans (ENNReal.ofReal_le_ofReal ht))
    rw [preparedInput_regular w u F j 0 hj'] at hs
    exact packet9_vacuum_succ_of_vacuumLog w u F j (ih hj'.le) hs

/-- The selected finite-partition disc gives a common real coupling
threshold for the last vacuum, using the pre-stop guards and vacua. -/
theorem packet9JointStopTerminalVacuum_on_selected_of_guards_and_vacua
    {Ws : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember Ws support s b) :
    ∃ d > (0 : ℝ),
    ∀ (i : Ws.weights × DressedSourceParameter s.val b) (u : ℝ), |u| < d →
      ∀ {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)),
        let D := packet7C3SelectedChart P i
        Packet9JointStopGuards D u J → Packet9JointStopVacua D u J →
        Packet9JointStopTerminalVacuum D u J := by
  obtain ⟨r, hr, hPartition⟩ := packet9_selectedChart_finitePartition_eventually P
  refine ⟨r * s.val^2, mul_pos hr (pow_pos s.property 2), ?_⟩
  intro i u hu m J D hGuard hVac
  let Δ := (packet7C3Parameters D).discriminant
  have hΔ : 0 < Δ := (packet7C3Parameters D).discriminant_pos
  have hDisc : s.val^2 ≤ Δ := packet7W4_selectedChart_discriminant_ge P i
  have hCoupling : ‖(u : ℂ) / (Δ : ℂ)‖ ≤ r := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_of_nonneg hΔ.le]
    exact (div_le_iff₀ hΔ).mpr (hu.le.trans (mul_le_mul_of_nonneg_left hDisc hr.le))
  exact packet9JointStopTerminalVacuum_of_partition D u J (hPartition i u hCoupling) hVac hGuard

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
