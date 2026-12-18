-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartExceptionalBudget
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRestartBudgetSize
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitExceptional
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartSourceSupport
import Mathlib.Tactic

/-! # Winding of exceptional smooth UV rows on a selected member -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer Weak51 Filter
open scoped Classical ENNReal Topology

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The exceptional smooth UV chart has a common winding rate at
the selected restart degree, with one bound per labelled source word. -/
theorem physicalT3_uvSmoothChart_exceptional_wordwise_of_restartWeight
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {support H lo extBound ρ : ℝ} (hSupport : 0 < support) (hH : 0 < H) (hlo : 0 < lo)
    (hExt : 0 < extBound) (hρ : 0 < ρ) :
    ∃ c > 0, ∃ cap > 0, ∀ {s : {x : ℝ // 0 < x}} {b : ℝ}
      (P : VacuumPacketOneMember W support s b), s.val ≤ cap → P.C.externalMass ≤ extBound →
      ∃ κMax a δ : ℝ, 0 < κMax ∧ 0 < a ∧ a ≤ 1 ∧ 0 < δ ∧
      ∀ᶠ β : ℝ in atTop, let D := F.slice β
        ∀ hβ : β ∈ D.betaRange, ∃ N₀ : ℕ,
        ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (_Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
          {T : RGTorusShape} (hT : T ∈ D.tori), N₀ ≤ T.scale →
          rgTorusShapeNorm T ≤ H → lo ≤ (T.scale : ℝ) * (s.val / 2) →
        ∀ (G : CoefficientRgSampledPhysicalGrid T) (i : W.weights)
          (S : LastModeMovingCoordinates T G.twist) (hS : S.family = P.fast i)
          (r : ℝ), r ≠ 0 → G.twist 0 = 1 → ‖G.twist 1‖ = 1 → ‖G.twist 2‖ = 1 →
        ∀ (o : X[T] → HexCoord), (∀ q, (o q : X[T]) = q) →
        ∀ {κ : ℝ}, 0 ≤ κ → κ ≤ κMax →
        ∀ {E : Finset CoefficientRgEdge} {m : ℕ} (w : Fin (m+1) → E),
          let z : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar := hS ▸ S.member
          let lift (e : E) := torusFirstStepModeCoordinates e.val.1
          let B := Real.exp (κ * Real.sqrt (s.val * planarTupleDiameter lift)) * (12 * δ / s.val^2)
          let row := physicalT3_uvSmoothChartRow D β ξ hT G S (P.O i z) (P.cut i) r o w κ ρ s.val hρ s.property
          ∀ U : Finset {j : PhysicalT3UVChartFibre T w // ¬ VacuumRegularInputs D j.2.2.1.val},
            (∑ j ∈ U, ‖row j.val‖) ≤ Real.exp (-c * Real.sqrt ((T.scale : ℝ) * s.val)) * (B * (a⁻¹)^(m+1)) := by
  obtain ⟨σ,hσ,cap,hcap,h⟩ := physicalT3_uvSourcedSmoothChartSeries_sizeMass_le_of_restartWeight
    F W hexistence hparity hSupport hH hlo hExt hρ
  obtain ⟨c,hc,hrate⟩ := vacuumTreeSplit_endpointSizeRate_common F hσ
  refine ⟨c,hc,min cap 1,lt_min hcap one_pos,?_⟩
  intro s b P hs hmassCap
  obtain ⟨κMax,a,δ,hκMax,ha,ha₁,hδ,h⟩ := h P (hs.trans (min_le_left _ _)) hmassCap
  refine ⟨κMax,a,δ,hκMax,ha,ha₁,hδ,?_⟩
  filter_upwards [h] with β h
  intro D hβ
  obtain ⟨N₀,h⟩ := h hβ
  refine ⟨N₀,?_⟩
  intro ξ hξ Q T hT hN hshape hsize G i S hS r hr hy₀ hy₁ hy₂ o ho κ hκ hκCap E m w z lift B row U
  have hTpos : 0 < (T.scale : ℝ) :=
    pos_of_mul_pos_left (hlo.trans_le hsize) (div_nonneg s.property.le (by norm_num))
  have hTone : (1 : ℝ) ≤ (T.scale : ℝ) := by exact_mod_cast (show 1 ≤ T.scale by exact_mod_cast hTpos)
  have hB₀ : 0 ≤ 12 * δ / s.val^2 := by positivity
  let mass := physicalT3_uvSmoothChartChargedMass D β ξ hT G S (P.O i z) (P.cut i) r o w κ ρ s.val a
  have hMass :
      (∑' j : PhysicalT3UVChartFibre T w, ENNReal.ofReal
        (Real.exp (σ * ∑ l, vacuumTorusInputSize (j.2.2.1.val l)) * mass j)) ≤
        ENNReal.ofReal (12 * δ / s.val^2) := by
    rw [ENNReal.ofReal_div_of_pos (pow_pos s.property 2),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 12), ENNReal.ofReal_ofNat, ENNReal.tsum_sigma']
    refine le_trans ?_ (h ξ hξ Q hT hN hshape hsize G i S hS r hr hy₀ hy₁ hy₂ o ho hκ hκCap w)
    apply ENNReal.tsum_le_tsum
    intro k
    rw [ENNReal.tsum_sigma', tsum_fintype]
    exact le_rfl
  have hrows := physicalT3_uvSmoothChart_exceptional_wordwise_of_sizeMass D β ξ hT G S (P.O i z)
    (P.cut i) r o w hκ hρ s.property ha hB₀ hσ.le hMass U
  refine hrows.trans (mul_le_mul (hrate β hβ T hTone s.val s.property.le (hs.trans (min_le_right _ _)))
    ?_ (by positivity) (Real.exp_nonneg _))
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ hB₀
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hκ
  apply Real.sqrt_le_sqrt
  exact mul_le_mul_of_nonneg_left (quotientTupleDiameter_le_lift Γ[T] lift) s.property.le

end TiltedIsing.Impl.RG.Packet3
