-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionMassAssemblyJointMember
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalMatrixBudget
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalNamedInput
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalSignedInput

/-! # The long principal input on the corrected S-8 joint member -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51 Filter PhysicalT3Successor
open scoped Classical ENNReal

local notation "Window" => ℕ × Finset HexVertex
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- Component 2 of the joint-member constructor uses the kept endpoint window and
the quarter-systole test of the signed principal row. -/
theorem uvSectionS8JointMember_longPrincipal_neg_eq_signedRow
    {F : RGAdmissible (ℝ × ℝ)} {W : CoefficientRgCompactLiquidWeightSet}
    {support b β : ℝ} {s : {x : ℝ // 0 < x}} {P : VacuumPacketOneMember W support s b}
    (d : UVSectionS8PhysicalDatum F P β) (t : Window) (k : ℕ)
    (j : FiniteVolumeJetIndex Γ[d.T]) :
    let V := uvFieldPlanarSectionSites d.sites t.1
    let hV : 0 ∈ V := by simp [V, uvFieldPlanarSectionSites]
    let matrix := (uvSectionS8PrincipalMatrixData d t).1
    let recv := uvFieldSectionImageReceiving d.G (physicalNativeShellChart (movingNativeChart (P.O d.i d.y)))
      V hV j.2.1 j.2.2 (uvSectionS8PrincipalMatrixData d t).2
    Neg.neg ((uvSectionS8JointMemberRowsOfDatum d (Classical.decPred _)).longPrincipal t (k+1) j) =
      uvFieldLongPrincipalRow F β d.ξ d.hT (P.cut d.i) d.G.twist matrix (k := k)
        (uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t)) j recv
        (uvSectionFieldLength F d.hT 0 (k := k)) := by
  rfl

/-- The gauged matrix order–degree budget gives the input bound on the joint-member
rows. The positive-order sign agrees with the signed component used by the mass assembler. -/
theorem physicalT3_uvSectionS8JointMemberLongPrincipal_of_gaugedOrderDegreeBudgets
    (F : Family) {W : CoefficientRgCompactLiquidWeightSet}
    {support b : ℝ} {s : {x : ℝ // 0 < x}} (P : VacuumPacketOneMember W support s b)
    {Nseed : ℕ} {H floorRate Cd cd Y planeExponent planeSpace planeDecay planeρ planeRadius
      planeAmplitude planeBudgetCap κ ρ rate budget a : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (ha : 0 ≤ a) (hCd : 0 ≤ Cd) (hBudget₀ : 0 ≤ budget)
    (hChartRate : κ * Real.sqrt (48 * H ^ 2) ≤ a / 2)
    (hRate : rate ≤ (a / 2) * Real.sqrt (1 / (24 * H)))
    (hBudget : ∀ᶠ β in atTop,
      ∀ d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y
        planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap,
      let D := d.toPhysicalDatum
      let V (t : Window) := uvFieldPlanarSectionSites D.sites t.1
      let hV (t : Window) : 0 ∈ V t := by simp [V, uvFieldPlanarSectionSites]
      let M t (k : ℕ) (j : FiniteVolumeJetIndex Γ[D.T]) := match k with
        | 0 => 0
        | k+1 => if Even (j.1+2) then
          uvFieldLongPrincipalImageMass (F.D.slice β) β D.ξ D.hT (P.cut D.i) D.G.twist
            (uvSectionS8PrincipalMatrixData D t).1 (k := k)
            (uvSectionEndpoints (F.D.slice β) D.T 0 (uvSectionS8WindowPatch t)) j (V t) (hV t)
            (uvSectionS8PrincipalGaugedMatrixReceiver D t)
            (uvSectionFieldLength (F.D.slice β) D.hT 0 (k := k))
          else 0
      (F.D.slice β).shapeConstant ≤ H ∧
      ∀ᶠ t in SProd.sprod (atTop : Filter ℕ) (atTop : Filter (Finset HexVertex)),
        ∃ B : ℕ → ℕ → ℝ≥0∞,
          (∀ k n, (∑ α : Fin (n+2) → JetLeg, ∑ q : Fin (n+1) → Pt ⧸ Γ[D.T],
            ENNReal.ofReal (finiteVolumeJetChartWeight Γ[D.T] 0 ρ (s.val / 2) ⟨n, α, q⟩ *
              M t k ⟨n, α, q⟩)) ≤ B k n) ∧
          (∑' k, ∑' n, B k n) ≤ ENNReal.ofReal (budget * coefficientRgMovingScale Cd cd β *
            Real.exp (-a * Real.sqrt ((s.val / 2) * (vacuumTreeSystole D.T / 4))))) :
    LongPrincipalInput P
      (Data := fun β => UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y
        planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap)
      (fun _ d => d.T)
      (fun _ d => uvSectionS8JointMemberRowsOfDatum d.toPhysicalDatum (Classical.decPred _))
      κ ρ Cd cd rate budget := by
  classical
  let Data β := UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y
    planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap
  let principal (β : ℝ) (d : Data β) (t : Window) (k : ℕ)
      (j : FiniteVolumeJetIndex Γ[d.T]) : ℂ :=
    let D := d.toPhysicalDatum
    let V := uvFieldPlanarSectionSites D.sites t.1
    uvFieldLongPrincipalRow (F.D.slice β) β D.ξ D.hT (P.cut D.i) D.G.twist
      (uvSectionS8PrincipalMatrixData D t).1 (k := k)
      (uvSectionEndpoints (F.D.slice β) D.T 0 (uvSectionS8WindowPatch t)) j
      (uvFieldSectionImageReceiving D.G (physicalNativeShellChart (movingNativeChart (P.O D.i D.y)))
        V (by simp [V, uvFieldPlanarSectionSites]) j.2.1 j.2.2 (uvSectionS8PrincipalMatrixData D t).2)
      (uvSectionFieldLength (F.D.slice β) D.hT 0 (k := k))
  apply longPrincipalInput_of_rowMass P _ _ κ ρ Cd cd rate budget principal
  · intro β d t k j _
    exact uvSectionS8JointMember_longPrincipal_neg_eq_signedRow d.toPhysicalDatum t k j
  · filter_upwards [hBudget] with β hβ
    intro d
    obtain ⟨hH, hB⟩ := hβ d
    let D := d.toPhysicalDatum
    have hδ : 0 ≤ coefficientRgMovingScale Cd cd β := by
      unfold coefficientRgMovingScale
      positivity
    have hu : (Real.sqrt P.C.scale : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 P.C.scale_pos).ne'
    exact physicalT3_uvLongPrincipalSignedInput_of_gaugedOrderDegreeBudgets
      (F.D.slice β) β D.ξ D.hT D.G (physicalNativeShellChart (movingNativeChart (P.O D.i D.y)))
      (P.cut D.i) hκ hρ (half_pos s.property) ha hH d.hTShape hChartRate hRate
      (mul_nonneg hBudget₀ hδ) uvSectionS8WindowPatch
      (fun t => uvFieldPlanarSectionSites D.sites t.1)
      (fun t => by simp [uvFieldPlanarSectionSites]) _ hu
      (fun t => (uvSectionS8PrincipalMatrixData D t).1)
      (fun t => (uvSectionS8PrincipalMatrixData D t).2) hB

end TiltedIsing.Impl.RG.Packet3
