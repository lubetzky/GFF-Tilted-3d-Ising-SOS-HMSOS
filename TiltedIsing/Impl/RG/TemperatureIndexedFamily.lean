-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DefsAdmissible

/-! # Uniform temperature-indexed admissible coefficients

Definition 4.3 [`def:rg-admissible`]. Shape and coefficient
bounds are uniform even when the collection of admitted tori varies
with temperature.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Filter Topology

/-- Admissible coefficient slices with common parameter range and
uniform bounds at the active temperature of each slice. -/
structure TemperatureIndexedFamily (Ξ : Type) [TopologicalSpace Ξ] where
  slice : ℝ → RGAdmissible Ξ
  parameterRange : Set Ξ
  parameterRange_eq : ∀ β, (slice β).parameterRange = parameterRange
  shapeConstant : ℝ
  shapeConstant_bound : ∀ β, β ∈ (slice β).betaRange → (slice β).shapeConstant ≤ shapeConstant
  cstar : ℝ
  cstar_pos : 0 < cstar
  cstar_bound : ∀ β, β ∈ (slice β).betaRange → cstar ≤ (slice β).cstar
  c₀ : ℝ
  c₀_pos : 0 < c₀
  c₀_bound : ∀ β, β ∈ (slice β).betaRange → c₀ ≤ (slice β).c₀
  C₀ : ℝ
  C₀_bound : ∀ β, β ∈ (slice β).betaRange → (slice β).C₀ ≤ C₀
  epsilon_tendsto_zero : Tendsto (fun β => (slice β).epsilon β) atTop (𝓝 0)
  fatRadius_tendsto_top : Tendsto (fun β => (slice β).fatRadius β) atTop atTop

/-- The constant-temperature-slice construction for a family whose
admitted tori are independent of temperature. -/
def TemperatureIndexedFamily.constant {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) :
    TemperatureIndexedFamily Ξ where
  slice := fun _ => D
  parameterRange := D.parameterRange
  parameterRange_eq := fun _ => rfl
  shapeConstant := D.shapeConstant
  shapeConstant_bound := fun _ _ => le_rfl
  cstar := D.cstar
  cstar_pos := D.cstar_pos
  cstar_bound := fun _ _ => le_rfl
  c₀ := D.c₀
  c₀_pos := D.c₀_pos
  c₀_bound := fun _ _ => le_rfl
  C₀ := D.C₀
  C₀_bound := fun _ _ => le_rfl
  epsilon_tendsto_zero := D.epsilon_tendsto_zero
  fatRadius_tendsto_top := D.fatRadius_tendsto_top

end TiltedIsing.Impl.RG
