-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlaneLongReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarSupportWeight
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarSeriesReadout
import Mathlib.Tactic

/-! # Absolute long mass of the original smooth planar UV rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- The size and selected-line cutoff that contains the transported
long regular lifts is paid from the original size and length mass.
Passing to the full source support costs one diameter factor. -/
theorem physicalFieldBarePlanarSmoothChart_longSizeNorm_le_of_lengthMass
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {T : RGTorusShape} (hT : T ∈ D.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) {E : Finset CoefficientRgEdge} {m : ℕ}
    (e : Fin (m+1) → E) {κ ρ s H σ τ B : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hs : 0 < s) (hs₁ : s ≤ 1) (hH : D.shapeConstant ≤ H) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) :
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
    let J := {i : I // (T.scale : ℝ) / (24*H) ≤
      2 * (∑ v, ((i.2.2.1.val.1 v).edges.card : ℝ)) + i.2.2.2.val.selectedLength}
    let rate := min (τ * Real.sqrt (1 / (48*H))) (σ / (96*H))
    Summable mass → (∑' i, mass i) ≤ B →
    Summable (fun j : J => ‖chart j.val src‖) ∧
      (∑' j : J, ‖chart j.val src‖) ≤
        Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] src)) *
        Real.exp (-rate * Real.sqrt ((T.scale : ℝ)*s)) * B := by
  intro I src lift chart weight mass J rate hMass hB
  let K := Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] src))
  let gain := Real.exp (-rate * Real.sqrt ((T.scale : ℝ)*s))
  have hK : 0 ≤ K := Real.exp_nonneg _
  have hGain : 0 ≤ gain := Real.exp_nonneg _
  have hterm (j : J) : ‖chart j.val src‖ ≤ (K * gain) * mass j.val := by
    let i := j.val
    have hWeight := physicalFieldRegularPlaneFast_longWeight_le_of_size_and_selectedLength
      hs.le hs₁ (D.shapeConstant_pos.trans_le hH) hσ hτ i.2.2.2.val j.property
    change Real.exp (rate * Real.sqrt ((T.scale : ℝ)*s)) ≤ weight i at hWeight
    have hPay : 1 ≤ gain * weight i := by
      calc
        1 = gain * Real.exp (rate * Real.sqrt ((T.scale : ℝ)*s)) := by
          dsimp only [gain]
          rw [← Real.exp_add]
          simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hWeight hGain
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
    calc
      _ ≤ K * ‖chart i (lift i)‖ := hChange
      _ ≤ K * ((gain * weight i) * ‖chart i (lift i)‖) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _) hPay) hK
      _ = _ := by dsimp only [mass]; ring
  have hm : ∀ i, 0 ≤ mass i := fun i =>
    mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _) (Real.exp_nonneg _)) (norm_nonneg _)
  have hbound (U : Finset J) : ∑ j ∈ U, ‖chart j.val src‖ ≤ (K * gain) * B := by
    have hU : ∑ j ∈ U, mass j.val ≤ B := by
      let f : J ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
      simpa only [Finset.sum_map, f, Function.Embedding.coeFn_mk] using (hMass.sum_le_tsum (U.map f) (fun i _ => hm i)).trans hB
    calc
      _ ≤ ∑ j ∈ U, (K * gain) * mass j.val := Finset.sum_le_sum fun j _ => hterm j
      _ = _ * (∑ j ∈ U, mass j.val) := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hU (mul_nonneg hK hGain)
  exact ⟨summable_of_sum_le (fun _ => norm_nonneg _) hbound,
    Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) hbound⟩

end TiltedIsing.Impl.RG.Packet3
