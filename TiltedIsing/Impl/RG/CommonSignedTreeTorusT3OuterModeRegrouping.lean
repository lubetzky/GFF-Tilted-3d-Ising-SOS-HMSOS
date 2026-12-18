-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterAllocatedSiteMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterSiteEmission
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Collecting native UV mode assignments before exterior evaluation -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51

local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

/-- The ordered coefficient of one mode vector in the zero-jet quotient
site basis. The label test retains both colour and flavour. -/
@[expose] noncomputable def physicalT3AssignedSiteReadout {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (v : GeneratorSpace G.modes)
    (α : Fin 4) (x : Q[T]) : ℂ :=
  ∑ j : Fin (2 * G.modes), if physicalT3AssignedSlotLabel G j = α then
    v j * physicalT3AssignedSlotSiteCoefficient G j x else 0

/-- At a fixed allocated UV history and receiving word, the sum over the
complete native Fourier assignment fibre factorizes slotwise. The tuple,
balanced choice, selected lines and grouped residual determinant are
fixed, and the receiving coordinates are tested before exterior
collection. -/
theorem physicalT3_outerAllocated_sum_modes_eq_orderedSiteReadout
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (G : CoefficientRgSampledPhysicalGrid T)
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (w : Fin m → E)
    (L : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ]
      GeneratorSpace G.modes)
    (h : PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) k G.modes)
    (owner : Fin m → Fin k) (α : Fin (physicalT3OuterEmittedDegree h) → Fin 4)
    (x : Fin (physicalT3OuterEmittedDegree h) → Q[T]) :
    let history (u : Fin (physicalT3OuterEmittedDegree h) → Fin (2 * G.modes)) :
        PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) k G.modes :=
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, u⟩
    (∑ u, if ∀ i, physicalT3AssignedSlotLabel G (u i) = α i then
      physicalT3OuterAllocatedAmplitude D β ξ hT cut y C w L (history u) owner *
        ∏ i, physicalT3AssignedSlotSiteCoefficient G (u i) (x i)
      else 0) =
      physicalT3OuterAllocatedBBFFactor D β ξ hT cut y C w h owner *
        ∏ i, physicalT3AssignedSiteReadout G
          (L (physicalTorusOuterWordVector (physicalT3OuterEmittingLabel h i))) (α i) (x i) := by
  intro history
  simp only [physicalT3AssignedSiteReadout, Fintype.prod_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  let emit i := L (physicalTorusOuterWordVector (physicalT3OuterEmittingLabel h i))
  have he :
      physicalT3OuterAllocatedAmplitude D β ξ hT cut y C w L (history u) owner =
        physicalT3OuterAllocatedBBFFactor D β ξ hT cut y C w h owner *
          ∏ i, emit i (u i) := by
    unfold physicalT3OuterAllocatedAmplitude physicalT3OuterAllocatedBBFFactor
    dsimp only [history, emit, physicalT3OuterEmittingLabel, Function.comp_apply]
    unfold outerBBFProduct
    ac_rfl
  by_cases hu : ∀ i, physicalT3AssignedSlotLabel G (u i) = α i
  · rw [ite_eq_left hu]
    simp only [hu, ite_true, he, ← Finset.prod_mul_distrib, mul_assoc, emit]
  · rw [ite_eq_right hu]
    obtain ⟨i, hi⟩ := not_forall.mp hu
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), mul_zero]

end TiltedIsing.Impl.RG.Packet3

