-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceActualVacuumLoop
public import TiltedIsing.Impl.RG.RouteBReferenceMatchedVacuumLoop
public import TiltedIsing.Impl.RG.RouteBReferenceIncomingChildMass

/-! # The routed comparison on a connected vacuum matching -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- The signed lattice placement sum on a connected matching is the
jet-summed plane readout at the common cut. The hypotheses are the
literal incoming Fourier identities and the masses of the incoming
words, plane leaves and sampled lines. -/
theorem vacuumRoutedMatching_eq_planeJetSum_of_incoming
    (D₀ : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (hz : ‖nativeStepRatio (physicalNativeShellChart D₀) g j‖ ≤ 1 / 2)
    {m : ℕ} (shape : SelectedPlaneShape (m := m+1) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (b w σ : Equiv.Perm (Fin shape.q)) (ω : Fin shape.q → Fin 2)
    (col : Fin (m+1) → Fin 3) (U : SourceWord → Raw) (B : SelectedPlaneWords)
    (η : Fin (m+1) → ReferenceSamplingPlane) (hη : ∑ l, η l = 0) :
    let D := physicalNativeShellChart D₀
    let z := nativeStepRatio D g
    let A := relabelledFamily (selectedPlaneOccurrenceFamily shape) b w (Equiv.refl _)
    let pick := relabelPick shape.pick b w (Equiv.refl _)
    let owner (l : Fin (m+1)) := (shape.sourceSlots l).1
    let root := owner 0
    let f v := (A.words v).length
    let hf (v : Fin (shape.r+1)) : 2 ≤ f v := by
      obtain ⟨h, _⟩ := vacuumMatchedChildFieldCoordinates D shape b w σ ω
        (fun _ => JetMultiIndex.zero) (fun _ => 0) η v
      change 2 ≤ (A.words v).length
      rw [← h]
      obtain ⟨a, ha⟩ := shape.fields_even v
      have hp := shape.fields_positive v
      omega
    let pivot (v : Fin (shape.r+1)) : Fin (f v) := ⟨0, by have := hf v; omega⟩
    let slots v := item5AllocationSlotsEquiv owner v
    let n v := (item5AllocationSlots owner v).length
    let labels v := routedSlotLabels σ ω (Fin.elim0 : Fin 0 → Fin 4) ∘ (A.words v).get
    let momenta t v := routedSlotMomenta σ t (Fin.elim0 : Fin 0 → ℝ × ℝ) ∘ (A.words v).get
    let ξ v (l : Fin (n v)) := referenceWickAngularMomentum (η ((slots v) l).val)
    let charge t v := (∑ i, infraredPhysicalMomenta D.shell.p (labels v) (momenta t v) i) + ∑ l, ξ v l
    let β (v : Fin (shape.r+1)) (δ : Fin (f v) → JetMultiIndex) (i : Fin (f v)) :=
      routeBVacuumJetLegEquiv D (labels v i, δ i)
    let leaf t v :=
      ((f v).factorial : ℂ) / ((n v).factorial : ℂ) * (packet7C3SeedPhysicalFactor D (f v) : ℂ) *
        ∑ δ : Fin (f v) → JetMultiIndex,
          PlaneContract.receiverLeaf D (B (f v) (n v) (β v δ) (fun l => col ((slots v) l).val))
            (selectedPlaneDirections ∘ β v δ)
            (Sum.elim (fun l => referenceWickCenterMomentum (jetLabelSign (labels v l) • momenta t v l))
              (fun l => η ((slots v) l).val))
    let Child v := Item5ChildAllocation (L := JetLeg) A pivot owner v
    let K v (y : Child v) := U ((item5AllocationSlots owner v).map y.2) (f v)
      (fun l => (y.1.val l).1) (fun l => (y.1.val l).2)
    let X v := {y : Child v // (∀ l, (y.1.val l).1.1 = labels v l) ∧
      ∀ l, (y.2 l).2 = col l.val}
    let pairing := sourceRGShellPairing D (criticalComplexShells D z true j)
    (∀ v, Summable (fun y => ‖K v y‖)) →
    (∀ a b : JetLeg, Summable (fun x : Pt => ‖pairing.value (a,x) (b,0)‖)) →
    (∀ v, ∑ l, referenceFlavorCharge (labels v l) = 0) →
    (∀ t v, (∀ l, momentumNorm (D.A (momenta t v l)) < 2 * infraredScale D.shell j) →
      InfraredReciprocalMomentum (charge t v) →
      let e := nativeUVC3LatticeSlots (f v) (n v) (hf v)
      HasSum (fun y : (Fin (f v) → JetMultiIndex) × RGAnchoredPositionTuple (f v + n v - 1) =>
        let x := y.2.val ∘ e.symm
        let u := fun l => (selectedPatchFourierCoord (x (.inr l)), col ((slots v) l).val)
        U (List.ofFn u) (f v) (fun l => (labels v l, y.1 l)) (x ∘ Sum.inl) *
          (jetSymbolPhase (labels v) (momenta t v) (x ∘ Sum.inl) *
            jetWordMultiplier (labels v) y.1 (momenta t v)) *
          ∏ l, o4WardSamplingPhase (ξ v l) (rgIntegerDisplacement (x (.inr l))))
        (if charge t v = 0 then leaf t v else 0)) →
    let Xplane (v : Fin (shape.r+1)) (δ : Fin (shape.fields v) → JetMultiIndex) (k : Fin (shape.fields v)) :=
      ((vacuumMatchingLegs D σ ω (fun _ => JetMultiIndex.zero) (pick.symm ⟨v,k⟩)).1, δ k)
    let W (v : Fin (shape.r+1)) (δ : Fin (shape.fields v) → JetMultiIndex) :=
      B (shape.fields v) (shape.sources v) (Xplane v δ) (fun l => col (shape.sourceSlots.symm ⟨v,l⟩))
    let κ := Sum.elim (Fin.elim0 : Fin 0 → ReferenceSamplingPlane) η
    let χ i := decide (packet7C3Chirality (referenceLatticeOrientedFlavor D (ω (σ.symm i))) = 1)
    let ψ i := decide (packet7C3Chirality (referenceLatticeOrientedFlavor D (ω i)) = 1)
    (∀ v δ, IsFiniteMeasure (W v δ).variation) →
    ∀ hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤,
    let P := packet7InitialRadius D / 2
    let normalization := (((shape.r+1).factorial : ℂ)⁻¹ * ∏ v, ((shape.sources v).factorial : ℂ)) *
      jetKernelOneStepDatumNormalization (packet9RouteBVacuumDatum shape).family
    normalization * (∑' y : ((v : Fin (shape.r+1)) → X v) × {x : Fin (shape.r+1) → Pt // x (owner 0) = 0},
      let child v := (y.1 v).val
      let place (l : Fin (shape.q+shape.q+0)) :=
        let a := (child (A.owner l)).1.val (A.wordSlot l)
        (a.1,a.2 + y.2.val (A.owner l))
      let e := ((item5PinnedBranchEquiv A pivot owner 0).symm (child,y.2)).2.val
      ((∏ v, K v (child v)) * gaussianMomentCoefficient (jetKernelOneStepCovariance pairing.value place) σ) *
        ∏ l, Complex.exp (referenceLatticeFourierPairing (η l)
          ((finTwoArrowEquiv ℤ).symm (selectedPatchFourierCoord (e l).1)))) =
      (P : ℂ)^2 * selectedPlaneOccurrenceFactor shape *
        ∑ δ : (v : Fin (shape.r+1)) → Fin (shape.fields v) → JetMultiIndex,
          planeRoutedReadoutTerm D g j A pick root χ ψ
            (fun v k => selectedPlaneDirections (Xplane v (δ v) k)) shape.sourceSlots
            (fun v => W v (δ v)) κ σ := by
  intro D z A pick owner root f hf pivot slots n labels momenta ξ charge β leaf Child K X Gpair
    hK hLine hNeutral hIncoming Xplane W κ χ ψ hFin hc P normalization
  let degree v := f v - 2
  have hDegree (v : Fin (shape.r+1)) : (A.words v).length = degree v + 2 := by
    change f v = (f v - 2) + 2
    exact (Nat.sub_add_cancel (hf v)).symm
  have hz' : ‖z j‖ < 1 := hz.trans_lt (by norm_num)
  have hLattice := actualLoop_of_incoming D z j hz' A owner degree hDegree
    σ ω hc col U B η hη hK hLine hNeutral hIncoming
  have hPlane := vacuumMatchedLoop_eq_planeJetSum D₀ g j hz shape b w σ ω B col η hFin hc
  exact (congrArg (normalization * ·) hLattice).trans hPlane

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
