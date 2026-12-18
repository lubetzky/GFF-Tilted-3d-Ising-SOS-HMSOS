-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRowsMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeTupleHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumOriginalOrder
import Mathlib.Tactic

/-! # The incident history fibres of the signed shell-zero chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical ENNReal

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" => Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- One connected order, source allocation and native labelled history.
The outgoing Fourier assignments are summed in the chart row. -/
abbrev PhysicalT3UVChartFibre (T : RGTorusShape) {E : Finset CoefficientRgEdge}
    {m : ℕ} (e : Fin (m+1) → E) :=
  Σ k : ℕ, Σ owner : Fin (m+1) → Fin (k+1),
    Σ q : {q : Fin (k+1) → TorusFirstTreesInput T J[T,E] // VacuumTorusAllocationIncident e owner q},
      UVNativeTupleHistory q.val

/-- Encode one incident history on the whole source support. The
vacuum history has zero chart row because it is stored in the scalar. -/
@[expose] noncomputable def physicalT3_uvSmoothChartRow
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : X[T] → HexCoord)
    {E : Finset CoefficientRgEdge} {m : ℕ} (w : Fin (m+1) → E)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (i : PhysicalT3UVChartFibre T w) : SourcedJetChart Γ[T] :=
  let h := i.2.2.2
  let src e := torusFirstStepModeQuotientEquiv T
    (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge (Subtype.val e))).1.val.1
  if hd : 2 ≤ h.degree then
    physicalT3_uvAllocatedSmoothChart F β ξ hT G S O cut r o w
      (h.assign (n := 1) (fun _ => 0)) i.2.1
      (show h.degree - 2 + 2 = h.degree from Nat.sub_add_cancel hd)
      (src ∘ (Fintype.equivFin E).symm) κ ρ s hρ hs
  else 0

/-- The charged smooth receiving mass on exactly the fibre used by the
selected-member shell-zero BBF budget. -/
@[expose] noncomputable def physicalT3_uvSmoothChartChargedMass
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : X[T] → HexCoord)
    {E : Finset CoefficientRgEdge} {m : ℕ} (w : Fin (m+1) → E)
    (κ ρ s a : ℝ) (i : PhysicalT3UVChartFibre T w) : ℝ :=
  let h := i.2.2.2
  let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
  let A := h.assign (n := 1) (fun _ => 0)
  let b := ((a^(m+1) : ℝ) : ℂ) * physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist C w A i.2.1
  let label := physicalT3OuterEmittingLabel A
  let recv j := physicalT3AssignedSiteReadout G (physicalT3UVSmoothOutgoingVector G S O cut r o (label j))
  let src j := torusFirstStepModeQuotientEquiv T
    (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge (w j).val)).1.val.1
  ∑ v : Fin h.degree → Fin 2, ∑ x : Fin h.degree → HexCoord ⧸ Γ[T],
    (ρ * Real.sqrt s)^h.degree / s^2 *
      (Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] (Sum.elim src x))) *
        ‖b * ∏ j, recv j (if (label j).2 = 0 then jetWhiteLabel (v j) else jetBlackLabel (v j)) (x j)‖)

/-- Convert the member's charged history bound to finite subsums of
signed rows, preserving the original source word and connected orders. -/
theorem physicalT3_uvSmoothChartRow_wordwise_of_chargedMass
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : X[T] → HexCoord)
    {E : Finset CoefficientRgEdge} {m : ℕ} (w : Fin (m+1) → E)
    (κ ρ s a B : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (ha : 0 < a) (hB : 0 ≤ B) :
    let src (e : E) := torusFirstStepModeQuotientEquiv T
      (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)).1.val.1
    let charge := Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] src))
    let mass := physicalT3_uvSmoothChartChargedMass F β ξ hT G S O cut r o w κ ρ s a
    (∑' i, ENNReal.ofReal (mass i)) ≤ ENNReal.ofReal B →
    ∀ U : Finset (PhysicalT3UVChartFibre T w),
      ∑ i ∈ U, ‖physicalT3_uvSmoothChartRow F β ξ hT G S O cut r o w κ ρ s hρ hs i‖ ≤
        (charge * B) * (a⁻¹)^(m+1) := by
  intro src charge mass hMass U
  have hn (i : PhysicalT3UVChartFibre T w) : 0 ≤ mass i := by
    unfold mass physicalT3_uvSmoothChartChargedMass
    apply Finset.sum_nonneg
    intro v _
    apply Finset.sum_nonneg
    intro x _
    positivity
  have hU : ∑ i ∈ U, mass i ≤ B := by
    apply (ENNReal.ofReal_le_ofReal_iff hB).mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i)]
    exact (ENNReal.sum_le_tsum U).trans hMass
  have hterm (i : PhysicalT3UVChartFibre T w) :
      ‖physicalT3_uvSmoothChartRow F β ξ hT G S O cut r o w κ ρ s hρ hs i‖ ≤
        (charge * (a⁻¹)^(m+1)) * mass i := by
    unfold physicalT3_uvSmoothChartRow
    dsimp only
    split
    · rename_i hd
      let h := i.2.2.2.assign (n := 1) (fun _ => 0)
      have hn' : i.2.2.2.degree - 2 + 2 = physicalT3OuterEmittedDegree h :=
        Nat.sub_add_cancel hd
      have h := physicalT3_uvAllocatedSmoothChart_norm_le_of_chargedWord F β ξ hT G S O cut r o
        w h i.2.1 hn' src κ ρ s a hκ hρ hs ha
      have hl (c j : Fin 2) : physicalT3UVSlotLabels c j =
          if c = 0 then jetWhiteLabel j else jetBlackLabel j := by
        by_cases hc : c = 0 <;> simp [physicalT3UVSlotLabels, hc]
      dsimp only at h
      simp only [hl, Function.comp_apply] at h
      exact h
    · rw [norm_zero]
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (inv_nonneg.mpr ha.le) _)) (hn i)
  calc
    _ ≤ ∑ i ∈ U, (charge * (a⁻¹)^(m+1)) * mass i := Finset.sum_le_sum fun i _ => hterm i
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      calc
        _ ≤ (charge * (a⁻¹)^(m+1)) * B :=
          mul_le_mul_of_nonneg_left hU
            (mul_nonneg (Real.exp_pos _).le (pow_nonneg (inv_nonneg.mpr ha.le) _))
        _ = _ := by ring

end TiltedIsing.Impl.RG.Packet3
