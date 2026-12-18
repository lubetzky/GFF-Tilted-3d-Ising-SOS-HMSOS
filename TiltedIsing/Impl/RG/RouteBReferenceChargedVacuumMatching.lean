-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceMatchedChildCoordinates
public import TiltedIsing.Impl.RG.RouteBReferencePlaneStateNeutral
import all TiltedIsing.Impl.RG.RouteBReferencePlaneSeedNeutral
import all TiltedIsing.Impl.RG.RouteBReferenceVacuumJetLabels

/-! # Removing a charged child from the matched plane sum -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- On the matched vacuum cut, a nonzero sampled child charge forces
the corresponding plane term to vanish whenever the incoming plane
word has neutral support. -/
theorem vacuumMatchedPlaneTerm_eq_zero_of_chargedChild
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    {m : ℕ} (s : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (b w σ : Equiv.Perm (Fin s.q)) (ω : Fin s.q → Fin 2)
    (root : Fin (s.r+1)) (U : SelectedPlaneWords) (col : Fin m → Fin 3)
    (κ : Fin 0 ⊕ Fin m → ReferenceSamplingPlane) (δ : Fin s.q ⊕ (Fin s.q ⊕ Fin 0) → JetMultiIndex)
    (v : Fin (s.r+1)) :
    let A := relabelledFamily (selectedPlaneOccurrenceFamily s) b w (Equiv.refl _)
    let pick := relabelPick s.pick b w (Equiv.refl _)
    let χ i := decide (packet7C3Chirality (referenceLatticeOrientedFlavor D (ω (σ.symm i))) = 1)
    let ψ i := decide (packet7C3Chirality (referenceLatticeOrientedFlavor D (ω i)) = 1)
    let β := routedSlotLabels σ ω (Fin.elim0 : Fin 0 → Fin 4) ∘ (A.words v).get
    let leg (i : Fin (s.r+1)) (k : Fin (s.fields i)) := vacuumMatchingLegs D σ ω δ (pick.symm ⟨i,k⟩)
    let W (i : Fin (s.r+1)) :=
      U (s.fields i) (s.sources i) (leg i) (fun l => col (s.sourceSlots.symm ⟨i,l⟩))
    (∑ k, referenceFlavorCharge (β k)) ≠ 0 →
    (¬ PlaneFlavourNeutral D (Prod.fst ∘ leg v) → W v = 0) →
    planeRoutedReadoutTerm D g j A pick root χ ψ
      (fun i k => selectedPlaneDirections (leg i k)) s.sourceSlots W κ σ = 0 := by
  classical
  intro A pick χ ψ β leg W hCharged hU
  have hColour (a : JetLeg) :
      planeColourCharge D (routeBVacuumJetLegEquiv D a).1 = -referenceFlavorCharge a.1 := by
    have h : (routeBVacuumJetLegEquiv D a).1 = ((planeColourOfLabel D a.1).1, !(planeColourOfLabel D a.1).2) := by
      change ((planeColourOfLabel D a.1).1, Equiv.swap true false (planeColourOfLabel D a.1).2) = _
      rcases planeColourOfLabel D a.1 with ⟨c,d⟩
      cases d <;> simp
    rw [h, planeColourCharge_flip]
    unfold planeColourCharge
    rw [labelOfColour_planeColourOfLabel]
  obtain ⟨hf, hField⟩ := vacuumMatchedChildFieldCoordinates D s b w σ ω δ (fun _ => 0) (fun _ => 0) v
  have hβ : ¬ PlaneFlavourNeutral D (Prod.fst ∘ leg v) := by
    intro h
    apply hCharged
    have hLeg (k : Fin (s.fields v)) : planeColourCharge D (leg v k).1 =
        -referenceFlavorCharge (β (Fin.cast hf k)) := by
      exact (congrArg (fun a : SelectedPlaneLeg => planeColourCharge D a.1) (hField k).1).trans (hColour _)
    change (∑ k, planeColourCharge D (leg v k).1) = 0 at h
    simp_rw [hLeg, Finset.sum_neg_distrib, neg_eq_zero] at h
    exact (Equiv.sum_comp (finCongr hf) (fun k => referenceFlavorCharge (β k))).symm.trans h
  have hW := hU hβ
  unfold planeRoutedReadoutTerm
  split
  · rename_i hc
    split
    · let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
      have hz (x : {l : Fin s.q // l ∉ Set.range G.parentLine} → ReferenceSamplingPlane) :
          (∏ i, planeLeafReadout (packet7C3Parameters D) (planeHalf_pos D) (W i)
            (planeLegMomentum pick s.sourceSlots σ
              (G.routeMomenta (retainedCharge (retainedVertex pick s.sourceSlots) κ) x) κ i)) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ v)
        rw [hW, planeLeafReadout, VectorMeasure.integral_zero_vectorMeasure]
      dsimp only [G] at hz
      simp only [hz, mul_zero, integral_zero]
    · rfl
  · rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
