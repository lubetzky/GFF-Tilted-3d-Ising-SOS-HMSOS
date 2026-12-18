-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarSupportWeight
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarSeriesReadout
import Mathlib.Tactic

/-! # Size-weighted mass at the full source anchors -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- Drop the length reserve and express the size-weighted mass at the full source anchors. -/
theorem physicalFieldBarePlanarSmoothChart_sizeNorm_le_of_lengthMass
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) {E : Finset CoefficientRgEdge} {m : ℕ}
    (e : Fin (m+1) → E) {κ ρ s σ τ B : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hs : 0 < s) (hτ : 0 ≤ τ) :
    let I := Σ (k : ℕ) (owner : Fin (m+1) → Fin (k+1))
      (u : VacuumPlanarTuple T (Subtype.val ∘ e) owner), {h : UVPlaneFastTupleHistory u.val.1 // 2 ≤ h.degree}
    let src := (fun j : E => torusFirstStepModeQuotientEquiv T
      (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge j.val)).1.val.1) ∘ (Fintype.equivFin E).symm
    let lift (i : I) (j : Fin (m+1)) : Q[T] :=
      torusFirstStepModeCoordinates (vacuumLiftedSourceEdge T (Subtype.val ∘ e) i.2.2.1.val.2 j).1
    let chart (i : I) {l : ℕ} (anchors : Fin l → Q[T]) :=
      physicalFieldBarePlanarSmoothChart D β ξ w G S O (Subtype.val ∘ e) i.2.1 i.2.2.1
        i.2.2.2.val (Nat.sub_add_cancel i.2.2.2.property) anchors κ ρ s hρ hs
    let weight (i : I) := (∏ v, Real.exp (σ * (i.2.2.1.val.1 v).edges.card)) *
      Real.exp (τ * Real.sqrt (s*i.2.2.2.val.length))
    let mass (i : I) := weight i * ‖chart i (lift i)‖
    let size (i : I) := ∏ v, Real.exp (σ * (i.2.2.1.val.1 v).edges.card)
    let row (i : I) := size i * ‖chart i src‖
    Summable mass → (∑' i, mass i) ≤ B →
    Summable row ∧ (∑' i, row i) ≤
      Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] src)) * B := by
  intro I src lift chart weight mass size row hMass hB
  let K := Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] src))
  have hK : 0 ≤ K := Real.exp_nonneg _
  have hSize (i : I) : 0 ≤ size i := Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
  have hterm (i : I) : row i ≤ K * mass i := by
    have hsub : Set.range (lift i) ⊆ Set.range src := by
      rintro _ ⟨l,rfl⟩
      refine ⟨Fintype.equivFin E (e l), ?_⟩
      change torusFirstStepModeQuotientEquiv T
        (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge
          ((Fintype.equivFin E).symm (Fintype.equivFin E (e l))).val)).1.val.1 = lift i l
      rw [Equiv.symm_apply_apply]
      rw [show lift i l = (torusFirstStepModeCoordinates (e l).val.1 : Q[T]) from
        vacuumLiftedSourceEdge_modeAnchor_eq T (Subtype.val ∘ e) i.2.2.1.val.2 l]
      rfl
    have hChange : ‖chart i src‖ ≤ K * ‖chart i (lift i)‖ :=
      physicalFieldBarePlanarSmoothChart_norm_le_of_sourceSupport D β ξ w G S O
        (Subtype.val ∘ e) i.2.1 i.2.2.1 i.2.2.2.val (Nat.sub_add_cancel i.2.2.2.property)
        (lift i) src hsub hκ hρ hs
    have hLength : 1 ≤ Real.exp (τ * Real.sqrt (s*i.2.2.2.val.length)) :=
      Real.one_le_exp (mul_nonneg hτ (Real.sqrt_nonneg _))
    have hWeight : size i ≤ weight i := le_mul_of_one_le_right (hSize i) hLength
    calc
      row i ≤ size i * (K * ‖chart i (lift i)‖) :=
        mul_le_mul_of_nonneg_left hChange (hSize i)
      _ = K * (size i * ‖chart i (lift i)‖) := mul_left_comm _ _ _
      _ ≤ K * mass i := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hWeight (norm_nonneg _)) hK
  have hKMass := hMass.mul_left K
  have hRow := hKMass.of_nonneg_of_le (fun i => mul_nonneg (hSize i) (norm_nonneg _)) hterm
  refine ⟨hRow, (hRow.tsum_le_tsum hterm hKMass).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hB hK

end TiltedIsing.Impl.RG.Packet3
