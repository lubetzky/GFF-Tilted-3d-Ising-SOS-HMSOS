-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryWindowCoupling

/-! # Exact common translations of the SOS diagonal Gibbs atoms

The common translation acts before a Palm section or a chart is chosen.
Its permutation preserves the actual complete-history weights.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Tetris
open scoped Classical ENNReal
noncomputable section

/-- Physical common translation of an unconditioned complete atom modulo
the common diagonal lift. -/
def physicalSosDiagonalTranslate {n a b : ℕ+} (v : Cube) :
    PhysicalSosDiagonalOrbit n a b → PhysicalSosDiagonalOrbit n a b :=
  Quotient.map (physicalSosHeightAction v) (by
    rintro S T ⟨k,rfl⟩
    exact ⟨k, by rw [physicalSosHeightAction_comp, physicalSosHeightAction_comp, add_comm]⟩)

/-- The common translation permutes the exact complete diagonal atoms. -/
def physicalSosDiagonalTranslateEquiv {n a b : ℕ+} (v : Cube) :
    PhysicalSosDiagonalOrbit n a b ≃ PhysicalSosDiagonalOrbit n a b where
  toFun := physicalSosDiagonalTranslate v
  invFun := physicalSosDiagonalTranslate (-v)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h S =>
      change Quotient.mk _ (physicalSosHeightAction (-v) (physicalSosHeightAction v S)) =
        Quotient.mk _ S
      rw [physicalSosHeightAction_comp, neg_add_cancel, physicalSosHeightAction_zero]
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h S =>
      change Quotient.mk _ (physicalSosHeightAction v (physicalSosHeightAction (-v) S)) =
        Quotient.mk _ S
      rw [physicalSosHeightAction_comp, add_neg_cancel, physicalSosHeightAction_zero]

/-- The diagonal Gibbs weight is invariant under every common translation. -/
theorem physicalSosDiagonalTranslate_weight {n a b : ℕ+} (β : ℝ) (v : Cube)
    (q : PhysicalSosDiagonalOrbit n a b) :
    physicalSosDiagonalWeight β (physicalSosDiagonalTranslate v q) = physicalSosDiagonalWeight β q := by
  induction q using Quotient.inductionOn with
  | h S => exact physicalSosHeightWeight_action β v S

/-- Reindex the actual Gibbs sum through a common translation when a
measurable readout intertwines the complete atom action. -/
theorem sosPhysicalDiagonalMeasure_map_of_atom_translation
    {n a b : ℕ+} {D E : Type*} [MeasurableSpace D] [MeasurableSpace E]
    (β : ℝ) (v : Cube)
    (observe : PhysicalSosDiagonalOrbit n a b → D)
    (observe' : PhysicalSosDiagonalOrbit n a b → E)
    (τ : PhysicalPalmDiagonalData D → PhysicalPalmDiagonalData E) (hτ : Measurable τ)
    (h : ∀ q, τ (sosPhysicalDiagonalObservation observe q) =
      sosPhysicalDiagonalObservation observe' (physicalSosDiagonalTranslate v q)) :
    (sosPhysicalDiagonalMeasure β observe).map τ = sosPhysicalDiagonalMeasure β observe' := by
  unfold sosPhysicalDiagonalMeasure
  rw [Measure.map_smul _ hτ.aemeasurable, Measure.map_sum hτ.aemeasurable]
  simp only [Measure.map_smul _ hτ.aemeasurable, Measure.map_dirac' hτ, h]
  apply congrArg (fun μ : Measure (PhysicalPalmDiagonalData E) =>
    (ENNReal.ofReal (physicalSosDiagonalPartition β n a b))⁻¹ • μ)
  let e := physicalSosDiagonalTranslateEquiv (n := n) (a := a) (b := b) v
  let G (q : PhysicalSosDiagonalOrbit n a b) :=
    ENNReal.ofReal (physicalSosDiagonalWeight β q) • Measure.dirac (sosPhysicalDiagonalObservation observe' q)
  calc
    _ = Measure.sum (G ∘ e) := by
      apply congrArg Measure.sum
      funext q
      change ENNReal.ofReal (physicalSosDiagonalWeight β q) •
        Measure.dirac (sosPhysicalDiagonalObservation observe' (physicalSosDiagonalTranslate v q)) =
        ENNReal.ofReal (physicalSosDiagonalWeight β (physicalSosDiagonalTranslate v q)) •
          Measure.dirac (sosPhysicalDiagonalObservation observe' (physicalSosDiagonalTranslate v q))
      rw [physicalSosDiagonalTranslate_weight]
    _ = _ := Measure.sum_comp_equiv e G

/-- Reindex the actual Gibbs sum through a common translation when a
measurable readout intertwines the complete atom action. -/
theorem sosPhysicalDiagonalMeasure_stationary_of_equivariant
    {n a b : ℕ+} {D : Type*} [MeasurableSpace D] (β : ℝ) (v : Cube)
    (observe : PhysicalSosDiagonalOrbit n a b → D)
    (τ : PhysicalPalmDiagonalData D → PhysicalPalmDiagonalData D) (hτ : Measurable τ)
    (h : ∀ q, τ (sosPhysicalDiagonalObservation observe q) =
      sosPhysicalDiagonalObservation observe (physicalSosDiagonalTranslate v q)) :
    (sosPhysicalDiagonalMeasure β observe).map τ = sosPhysicalDiagonalMeasure β observe :=
  sosPhysicalDiagonalMeasure_map_of_atom_translation β v observe observe τ hτ h

end
end TiltedIsing.Impl.Transfer
end
