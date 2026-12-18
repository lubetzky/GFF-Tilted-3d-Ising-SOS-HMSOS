-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartFibre
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartDiscSum
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRestartBudget
import Mathlib.Tactic

/-! # Absolute summation of the selected member's signed UV chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer Weak51 Filter
open scoped Classical ENNReal Topology

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- At the fixed restart degree, the selected member's full smooth BBF
bound gives absolute summation on the support-indexed source disc. -/
theorem physicalT3_uvSmoothChartRow_disc_of_restartWeight
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {support H lo extBound ρ : ℝ} (hSupport : 0 < support) (hH : 0 < H) (hlo : 0 < lo)
    (hExt : 0 < extBound) (hρ : 0 < ρ) :
    ∃ cap > 0, ∀ {s : {x : ℝ // 0 < x}} {b : ℝ}
      (P : VacuumPacketOneMember W support s b), s.val ≤ cap → P.C.externalMass ≤ extBound →
      ∃ κMax a δ : ℝ, 0 < κMax ∧ 0 < a ∧ a ≤ 1 ∧ 0 < δ ∧
      ∀ᶠ β : ℝ in atTop, let D := F.slice β
        ∀ hβ : β ∈ D.betaRange, ∃ N₀ : ℕ,
        ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
          {T : RGTorusShape} (hT : T ∈ D.tori), N₀ ≤ T.scale →
          rgTorusShapeNorm T ≤ H → lo ≤ (T.scale : ℝ) * (s.val / 2) →
        ∀ (G : CoefficientRgSampledPhysicalGrid T) (i : W.weights)
          (S : LastModeMovingCoordinates T G.twist) (hS : S.family = P.fast i)
          (r : ℝ), r ≠ 0 → G.twist 0 = 1 → ‖G.twist 1‖ = 1 → ‖G.twist 2‖ = 1 →
        ∀ (o : X[T] → HexCoord), (∀ q, (o q : X[T]) = q) →
        ∀ {κ : ℝ}, 0 ≤ κ → κ ≤ κMax →
        ∀ E : Finset CoefficientRgEdge,
          let z : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar := hS ▸ S.member
          let lift (e : E) := torusFirstStepModeCoordinates e.val.1
          let B := Real.exp (κ * Real.sqrt (s.val * planarTupleDiameter lift)) * (12 * δ / s.val^2)
          let row (j : PhysicalT3RootedSourceIndex E (fun _ w => PhysicalT3UVChartFibre T w)) :=
            physicalT3_uvSmoothChartRow D β ξ hT G S (P.O i z) (P.cut i) r o
              j.2.1 κ ρ s.val hρ s.property j.2.2
          PhysicalT3RootedSourceBudget (a / (2 * (E.card + 1))) B row := by
  obtain ⟨cap,hcap,h⟩ := physicalT3_uvSourcedSmoothChartSeries_mass_le_of_restartWeight
    F W hexistence hparity hSupport hH hlo hExt hρ
  refine ⟨cap,hcap,?_⟩
  intro s b P hs hmassCap
  obtain ⟨κMax,a,δ,hκMax,ha,ha₁,hδ,h⟩ := h P hs hmassCap
  refine ⟨κMax,a,δ,hκMax,ha,ha₁,hδ,?_⟩
  filter_upwards [h] with β h
  intro D hβ
  obtain ⟨N₀,h⟩ := h hβ
  refine ⟨N₀,?_⟩
  intro ξ hξ Q T hT hN hshape hsize G i S hS r hr hy₀ hy₁ hy₂ o ho κ hκ hκCap E z lift B row
  have hc : 0 < 2 * ((E.card : ℝ) + 1) := by positivity
  have hR : 0 ≤ a / (2 * ((E.card : ℝ) + 1)) := (div_pos ha hc).le
  have hRadius : (E.card : ℝ) * (a / (2 * ((E.card : ℝ) + 1))) * a⁻¹ ≤ 1/2 := by
    calc
      _ = (a * a⁻¹) * ((E.card : ℝ) / (2 * ((E.card : ℝ) + 1))) := by ring
      _ = _ := by rw [mul_inv_cancel₀ ha.ne', one_mul]
      _ ≤ 1/2 := (div_le_iff₀ hc).mpr (by linarith)
  have hMass₀ : 0 ≤ 12 * δ / s.val^2 := by positivity
  refine physicalT3_rootedSourceBudget_of_wordwise hR (mul_nonneg (Real.exp_pos _).le hMass₀)
    (inv_nonneg.mpr ha.le) hRadius row ?_
  intro m w U
  have hMass : (∑' j, ENNReal.ofReal (physicalT3_uvSmoothChartChargedMass D β ξ hT G S
        (P.O i z) (P.cut i) r o w κ ρ s.val a j)) ≤ ENNReal.ofReal (12 * δ / s.val^2) := by
    rw [ENNReal.ofReal_div_of_pos (pow_pos s.property 2),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 12), ENNReal.ofReal_ofNat, ENNReal.tsum_sigma']
    refine le_trans ?_ (h ξ hξ Q hT hN hshape hsize G i S hS r hr hy₀ hy₁ hy₂ o ho hκ hκCap w)
    apply ENNReal.tsum_le_tsum
    intro k
    rw [ENNReal.tsum_sigma', tsum_fintype]
    exact le_rfl
  refine (physicalT3_uvSmoothChartRow_wordwise_of_chargedMass D β ξ hT G S (P.O i z)
    (P.cut i) r o w κ ρ s.val a (12 * δ / s.val^2) hκ hρ s.property ha hMass₀ hMass U).trans ?_
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (inv_nonneg.mpr ha.le) _)
  apply mul_le_mul_of_nonneg_right _ hMass₀
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hκ
  apply Real.sqrt_le_sqrt
  exact mul_le_mul_of_nonneg_left (quotientTupleDiameter_le_lift Γ[T] lift) s.property.le

end TiltedIsing.Impl.RG.Packet3
