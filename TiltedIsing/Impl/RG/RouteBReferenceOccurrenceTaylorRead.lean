-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceGeneratedOccurrenceWords
public import TiltedIsing.Impl.RG.RouteBReferenceOrdinaryTaylorFibre
import TiltedIsing.Impl.RG.FiniteWindowTwoRunOccurrenceSums

/-! # Taylor-subtracted Fourier read of the generated ordinary coefficient -/

public section

open MeasureTheory Set
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- For the actual ordinary occurrence rows, the degree-summed spatial
budget pays the Fourier and Taylor reads on each fixed outgoing word.
The occurrence index retains the ordered signed rows, including the
unary carry. -/
theorem packet9RouteB_generatedOrdinaryFibre_hasSum_remainder
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (U : SelectedPlaneWords)
    (κ a : ℝ) (hκ : 0 < κ) (ha : 0 < a)
    (v : ∀ q : SectorWord 0, VM q.1 0)
    (q : SectorWord 0) (hq : 0 < q.1) (μ : Slots q.1 0 → ReferenceSamplingPlane) :
    let I := (Fin 0 → Fin 3) × Packet9RouteBPositiveOccurrence 0
    let p (x : I) : SectorWord 0 := ⟨x.2.1.val,x.2.2.1,x.1⟩
    let row (x : I) := selectedPlaneOccurrenceRow x.2.2.2 D g j U x.1 (.inl ⟨0,x.2.1.property⟩)
    let R := ((2 : ℝ)^j)⁻¹
    let d := selectedPlaneDirections ∘ q.2.1
    let coeff (x : p ⁻¹' {q}) : VM q.1 0 :=
      cast (congrArg (fun y : SectorWord 0 => VM y.1 0) x.property) (row x.val)
    let read (A : VM q.1 0) :=
      receiverLeaf D A d μ - receiverLocal D d A μ
    nativeJetPlaneFamilyMass (fun x => (p x).1) κ a R R
      (fun x => selectedPlaneDirections ∘ (p x).2.1) row < ⊤ →
    (∀ E, MeasurableSet E → HasSum (fun x => coeff x E) (v q E)) →
    HasSum (fun x => read (coeff x)) (read (v q)) := by
  intro I p row R d coeff read hMass hSet
  have hR : 0 < R := by dsimp [R]; positivity
  let weight (q : SectorWord 0) := ENNReal.ofReal
    (a^q.1*(Real.sqrt R)^q.1*R^ordinaryJetOrder (selectedPlaneDirections ∘ q.2.1)/R^2)
  let cost (x : I) := weight (p x) *
    ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(row x).variation
  have hfin : (∑' x, cost x) < ⊤ := hMass
  let spatial (x : p ⁻¹' {q}) := ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(coeff x).variation
  have hRow (x : p ⁻¹' {q}) : weight q * spatial x = cost x.val := by
    obtain ⟨x,hx⟩ := x
    change p x = q at hx
    subst q
    rfl
  have hSum : weight q * (∑' x, spatial x) < ⊤ := by
    rw [← ENNReal.tsum_mul_left]
    simp_rw [hRow]
    exact (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective cost).trans_lt hfin
  have hWeight : 0 < weight q := ENNReal.ofReal_pos.mpr (by positivity)
  have hSpatial := ENNReal.lt_top_of_mul_ne_top_right hSum.ne hWeight.ne'
  exact packet9RouteB_ordinaryRemainder_hasSum_of_setwise hq (packet7C3Parameters D)
    (packet7C3PositionScale_pos D) R κ hR hκ d coeff (v q) hSpatial hSet μ

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
