-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartExceptional

/-! # Exceptional rows in the size-reserved smooth UV budget -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical ENNReal

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- A size-reserved BBF budget gives the winding bound for the exceptional
part of each word in the signed smooth chart. -/
theorem physicalT3_uvSmoothChart_exceptional_wordwise_of_sizeMass
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : X[T] → HexCoord)
    {E : Finset CoefficientRgEdge} {m : ℕ} (w : Fin (m+1) → E)
    {κ ρ s a B σ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (ha : 0 < a)
    (hB : 0 ≤ B) (hσ : 0 ≤ σ) :
    let src (e : E) := torusFirstStepModeQuotientEquiv T
      (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)).1.val.1
    let charge := Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] src))
    let mass := physicalT3_uvSmoothChartChargedMass F β ξ hT G S O cut r o w κ ρ s a
    let size (i : PhysicalT3UVChartFibre T w) := ∑ j, vacuumTorusInputSize (i.2.2.1.val j)
    let g := min F.cstar (18 * F.shapeConstant)⁻¹
    let row := physicalT3_uvSmoothChartRow F β ξ hT G S O cut r o w κ ρ s hρ hs
    (∑' i, ENNReal.ofReal (Real.exp (σ * size i) * mass i)) ≤ ENNReal.ofReal B →
    ∀ U : Finset {i : PhysicalT3UVChartFibre T w // ¬ VacuumRegularInputs F i.2.2.1.val},
      (∑ i ∈ U, ‖row i.val‖) ≤
        Real.exp (-σ * g * (T.scale : ℝ)) * ((charge * B) * (a⁻¹)^(m+1)) := by
  intro src charge mass size g row hMass U
  let V := U.map ⟨Subtype.val, Subtype.val_injective⟩
  have hn (i : PhysicalT3UVChartFibre T w) : 0 ≤ mass i := by
    unfold mass physicalT3_uvSmoothChartChargedMass
    apply Finset.sum_nonneg
    intro v _
    apply Finset.sum_nonneg
    intro x _
    positivity
  have hV : ∑ i ∈ V, Real.exp (σ * size i) * mass i ≤ B := by
    apply (ENNReal.ofReal_le_ofReal_iff hB).mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (Real.exp_nonneg _) (hn i))]
    exact (ENNReal.sum_le_tsum V).trans hMass
  have hterm (i : PhysicalT3UVChartFibre T w) :
      ‖row i‖ ≤
        (charge * (a⁻¹)^(m+1)) * mass i := by
    unfold row physicalT3_uvSmoothChartRow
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
  have hBound : ∑ i ∈ U, Real.exp (σ * size i.val) * ‖row i.val‖ ≤
      (charge * B) * (a⁻¹)^(m+1) := by
    calc
      _ ≤ ∑ i ∈ U, (charge * (a⁻¹)^(m+1)) * (Real.exp (σ * size i.val) * mass i.val) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hterm i.val) (Real.exp_nonneg _)
      _ = (charge * (a⁻¹)^(m+1)) * ∑ i ∈ V, Real.exp (σ * size i) * mass i := by
        rw [Finset.mul_sum, Finset.sum_map] <;> rfl
      _ ≤ _ := by
        calc
          _ ≤ (charge * (a⁻¹)^(m+1)) * B :=
            mul_le_mul_of_nonneg_left hV (mul_nonneg (Real.exp_nonneg _) (by positivity))
          _ = _ := mul_right_comm _ _ _
  exact (physicalT3_uvSmoothChart_exceptional_mass_le_of_sizeReserve F β ξ hT G S O cut r o w
    κ ρ s hρ hs hσ U).trans (mul_le_mul_of_nonneg_left hBound (Real.exp_nonneg _))

end TiltedIsing.Impl.RG.Packet3
