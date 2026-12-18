-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceConservedCutExterior
import TiltedIsing.Impl.Reference.PlaneHistoryIntegrable
import TiltedIsing.Impl.Reference.PlaneMassMoments
import TiltedIsing.Impl.Reference.PositionPlaneSubsetMass
import TiltedIsing.Impl.Reference.PlaneRelabel

/-! # Finite incoming mass and the signed fixed-cut exterior read -/

public section

open MeasureTheory
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Grassmann

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- Finite incoming spatial mass supplies the history and moment guards
for every ordered occurrence of an ordinary cut and for the cut itself. -/
theorem packet9RouteB_ordinaryOccurrence_remainder_eq_cut_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
      (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {r : ℕ} (p : Fin (r+1) → SelectedScalarInputWord)
        (K : NativePositionRetainedSubset (fun i => (p i).1.val) (fun i => Prod.fst ∘ (p i).2))
        (U : SelectedPlaneWords) (α : Fin K.degree → Bool × Bool)
        (μ : Slots K.degree 0 → Plane), (∑ a, μ a) = 0 →
      let dirs (i : Fin (r+1)) := selectedPlaneDirections ∘ (p i).2
      let V (i : Fin (r+1)) := U (p i).1.val 0 (p i).2 Fin.elim0
      let pin : Slots K.degree 0 := .inl ⟨0,K.degree_pos⟩
      let β (l : Fin K.degree) : SelectedPlaneLeg :=
        let a := K.pick (.inr (.inr l)); (p a.1).2 a.2
      let d (π : Equiv.Perm (Fin K.degree)) := finiteWindowRetainedShape
        (fun i => (p i).1.property.1) (fun i => (p i).1.property.2) (fun i => (p i).2) K
        (finiteWindowAllocationSlots (Fin.elim0 : Fin 0 → Fin (r+1)))
        (finiteWindowAllocationSlots_strictMono _) π
      let A := K.coefficient (nativePositionShellGeometryP D g j) 0 dirs (noSource r) V
        (fun _ => 1) ((r+1 : ℕ) : ℂ)⁻¹
      let read (γ : ReceiverLegs K.degree) (V : VM K.degree 0) (q : Slots K.degree 0 → Plane) :=
        receiverLeaf D V (selectedPlaneDirections ∘ γ) q -
          receiverLocal D (selectedPlaneDirections ∘ γ) V q
      (∀ k, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(V k).variation) < ⊤) →
      (∑ π : Equiv.Perm (Fin K.degree), receiverAlt α μ
        (fun γ q => if γ = β ∘ π then read γ (selectedPlaneOccurrenceRow (d π) D g j U Fin.elim0 pin) q else 0)) =
        receiverAlt α μ (fun γ q => if γ = β then read β A q else 0) := by
  obtain ⟨_,κI,_,hκI,hInt⟩ := selectedPositionPlaneHistory_integrable P
  obtain ⟨_,κM,_,hκM,hMass⟩ := selectedPositionPlaneRetainedSubset_weightedMass_of_inputMass P
  refine ⟨min κI κM,lt_min hκI hκM,?_⟩
  intro i g j κ hκ hc D R hz r p K U α μ hμ dirs V pin β d A read hV
  let f (k : Fin (r+1)) := (p k).1.val
  let hSlots (k : Fin (r+1)) : Nonempty (Fin (f k) ⊕ Fin 0) :=
    ⟨.inl ⟨0,(p k).1.property.2⟩⟩
  have hFin (k) : IsFiniteMeasure (V k).variation := by
    let := hSlots k
    exact ⟨variation_univ_lt_top_of_scaledSteinerMass κ R hκ (V k) (hV k)⟩
  let : ∀ k, IsFiniteMeasure (V k).variation := hFin
  have hDirs k l : (dirs k l).length ≤ 2 := selectedPlaneDirections_length_le_two _
  apply packet9RouteB_ordinaryOccurrence_remainder_eq_cut D g j hz p K U κ hκ α μ hμ hFin
  · intro H
    simpa only [one_mul] using
      hInt i g j hz κ hκ (hc.trans (min_le_left ..)) K.occurrences K.pick (funext K.pick_black_vertex).symm (funext K.pick_white_vertex).symm
        H 0 _ _ dirs hDirs hSlots (noSource r) pin V 1 hV
  · intro π H
    let G := selectedPlaneOccurrenceFamily (d π)
    have hb : G.blackVertex = fun k => ((d π).pick (.inl k)).1 := by
      funext k
      change Fin K.pairs at k
      rw [show G = relabelledFamily K.occurrences (finiteWindowRetainedCutPerms K).1
        (finiteWindowRetainedCutPerms K).2 π from finiteWindowRetainedShape_family_eq ..]
      exact (relabelledFamily_blackVertex K.occurrences _ _ π k).trans
        (K.pick_black_vertex _).symm
    have hw : G.whiteVertex = fun k => ((d π).pick (.inr (.inl k))).1 := by
      funext k
      change Fin K.pairs at k
      rw [show G = relabelledFamily K.occurrences (finiteWindowRetainedCutPerms K).1
        (finiteWindowRetainedCutPerms K).2 π from finiteWindowRetainedShape_family_eq ..]
      exact (relabelledFamily_whiteVertex K.occurrences _ _ π k).trans
        (K.pick_white_vertex _).symm
    have h := hInt i g j hz κ hκ (hc.trans (min_le_left ..))
      (r := r) (q := K.pairs) (t := K.degree) (m := 0) (f := f) (src := fun _ => 0)
      G (d π).pick hb hw H 0 (selectedPlaneBlackColour (d π)) (selectedPlaneWhiteColour (d π))
      dirs hDirs hSlots (noSource r) pin V 1 hV
    simp only [one_mul] at h
    exact h
  · refine (hMass i g j hz κ hκ (hc.trans (min_le_right ..)) K 0 dirs hDirs hSlots
      (noSource r) V (fun _ => 1) ((r+1 : ℕ) : ℂ)⁻¹ hV).2.trans_lt ?_
    exact ENNReal.mul_lt_top (ENNReal.prod_lt_top fun k _ => hV k)
      (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
        (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
