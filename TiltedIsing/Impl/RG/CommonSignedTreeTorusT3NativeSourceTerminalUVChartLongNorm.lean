-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartLongReserve
import Mathlib.Tactic

/-! # Norm of the long regular smooth rows on the common source support -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped ENNReal Classical

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The charged mass on the long regular histories controls the chart
norm sum on that exact fibre. The additional support factor belongs to
the whole source support and is independent of the labelled word. -/
theorem physicalT3_uvSmoothChart_longNorm_le_of_chargedMass
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : X[T] → HexCoord)
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E)
    {κ ρ s a B : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (ha : 0 < a) (hB : 0 ≤ B) :
    let I := {i : {i : PhysicalT3UVChartFibre T e // VacuumRegularInputs D i.2.2.1.val} //
      let b := physicalT3_uvSmoothChartRegularHistory D e i.val i.property
      vacuumTreeSystole T / 4 ≤ b.treeLength hT (b.shortestLift hT)}
    let src (e : E) := torusFirstStepModeQuotientEquiv T
      (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)).1.val.1
    let charge := Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] src))
    let mass := physicalT3_uvSmoothChartChargedMass D β ξ hT G S O cut r o e κ ρ s a
    let row := physicalT3_uvSmoothChartRow D β ξ hT G S O cut r o e κ ρ s hρ hs
    (∑' i : I, ENNReal.ofReal (mass i.val.val)) ≤ ENNReal.ofReal B →
    Summable (fun i : I => ‖row i.val.val‖) ∧
      (∑' i : I, ‖row i.val.val‖) ≤ charge * (a⁻¹)^(m+1) * B := by
  intro I src charge mass row hMass
  have hn (i : PhysicalT3UVChartFibre T e) : 0 ≤ mass i := by
    unfold mass physicalT3_uvSmoothChartChargedMass
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  let K := charge * (a⁻¹)^(m+1)
  have hK : 0 ≤ K := mul_nonneg (Real.exp_nonneg _) (pow_nonneg (inv_nonneg.mpr ha.le) _)
  have hrow (i : PhysicalT3UVChartFibre T e) : ‖row i‖ ≤ K * mass i := by
    unfold row physicalT3_uvSmoothChartRow
    dsimp only
    split
    · rename_i hd
      let h := i.2.2.2.assign (n := 1) (fun _ => 0)
      let hn' : i.2.2.2.degree - 2 + 2 = physicalT3OuterEmittedDegree h := Nat.sub_add_cancel hd
      have hh := physicalT3_uvAllocatedSmoothChart_norm_le_of_chargedWord D β ξ hT G S O cut r o
        e h i.2.1 hn' src κ ρ s a hκ hρ hs ha
      have hl (c j : Fin 2) : physicalT3UVSlotLabels c j =
          if c = 0 then jetWhiteLabel j else jetBlackLabel j := by
        by_cases hc : c = 0 <;> simp [physicalT3UVSlotLabels, hc]
      dsimp only at hh
      simp only [hl, Function.comp_apply] at hh
      exact hh
    · rw [norm_zero]
      exact mul_nonneg hK (hn i)
  have hfinite (U : Finset I) : ∑ i ∈ U, ‖row i.val.val‖ ≤ K * B := by
    have hSum : ∑ i ∈ U, mass i.val.val ≤ B := by
      apply (ENNReal.ofReal_le_ofReal_iff hB).mp
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i.val.val)]
      exact (ENNReal.sum_le_tsum U).trans hMass
    calc
      _ ≤ ∑ i ∈ U, K * mass i.val.val := Finset.sum_le_sum fun i _ => hrow i.val.val
      _ = _ * (∑ i ∈ U, mass i.val.val) := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hSum hK
  exact ⟨summable_of_sum_le (fun _ => norm_nonneg _) hfinite,
    Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) hfinite⟩

end TiltedIsing.Impl.RG.Packet3
