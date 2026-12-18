-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartFibre
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitExceptional

/-! # The first exceptional endpoint in the smooth UV chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- Spend the size reserve on the unique first large endpoint in each
exceptional smooth chart row. The chart norm keeps the original source
positions, the receiving degree weight and the signed slot products. -/
theorem physicalT3_uvSmoothChart_exceptional_mass_le_of_sizeReserve
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : X[T] → HexCoord)
    {E : Finset CoefficientRgEdge} {m : ℕ} (w : Fin (m+1) → E)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) {σ : ℝ} (hσ : 0 ≤ σ)
    (U : Finset {i : PhysicalT3UVChartFibre T w // ¬ VacuumRegularInputs F i.2.2.1.val}) :
    let row := physicalT3_uvSmoothChartRow F β ξ hT G S O cut r o w κ ρ s hρ hs
    let size (i : PhysicalT3UVChartFibre T w) := ∑ j, vacuumTorusInputSize (i.2.2.1.val j)
    let g := min F.cstar (18 * F.shapeConstant)⁻¹
    (∑ i ∈ U, ‖row i.val‖) ≤
      Real.exp (-σ * g * (T.scale : ℝ)) * ∑ i ∈ U, Real.exp (σ * size i.val) * ‖row i.val‖ := by
  intro row size g
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ⟨i, hi⟩ _ => ?_
  obtain ⟨⟨v⟩, _⟩ := vacuumFirstExceptionalEndpoint_nonempty_unique F i.2.2.1.val hi
  obtain ⟨P, hP, hPsize⟩ := v.property.1
  have hlarge : g * (T.scale : ℝ) ≤ size i := by
    refine hPsize.trans ?_
    have h := Finset.single_le_sum
      (f := fun j => vacuumTorusInputSize (i.2.2.1.val j))
      (fun j _ => by cases i.2.2.1.val j <;> simp [vacuumTorusInputSize])
      (Finset.mem_univ v.val)
    rw [hP] at h
    exact h
  rw [← mul_assoc, ← Real.exp_add]
  apply le_mul_of_one_le_left (norm_nonneg _)
  exact Real.one_le_exp (by linarith [mul_le_mul_of_nonneg_left hlarge hσ])

end TiltedIsing.Impl.RG.Packet3
