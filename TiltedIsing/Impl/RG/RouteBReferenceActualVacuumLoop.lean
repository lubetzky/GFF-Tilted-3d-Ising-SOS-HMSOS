-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceVacuumRoutedCharge
public import TiltedIsing.Impl.RG.RouteBReferenceRoutedIncomingBand
public import TiltedIsing.Impl.RG.RouteBReferenceScalarAllocationIntegral
public import TiltedIsing.Impl.RG.RouteBReferenceVacuumJetLabels
public import TiltedIsing.Impl.RG.SelectedReceiverAction
public import TiltedIsing.Impl.Reference.C3QuarticSeedPhysicalUnits

/-! # The signed rooted vacuum matching with its actual incoming Fourier leaves -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- On a connected neutral vacuum matching, insert the literal incoming
Fourier identities into the lattice loop. The order of the source slots
at a child comes from its allocated subword. -/
theorem actualLoop_of_incoming
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) (hz : ‖z j‖ < 1)
    {r q m : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q+q+0))
    (owner : Fin (m+1) → Fin r) (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2)
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (col : Fin (m+1) → Fin 3) (U : SourceWord → Raw) (B : SelectedPlaneWords)
    (η : Fin (m+1) → ReferenceSamplingPlane) (hη : ∑ l, η l = 0) :
    let f v := (A.words v).length
    let hf (v : Fin r) : 2 ≤ f v := by dsimp [f]; rw [hd]; omega
    let pivot (v : Fin r) : Fin (f v) := ⟨0, by have := hf v; omega⟩
    let s v := item5AllocationSlotsEquiv owner v
    let n v := (item5AllocationSlots owner v).length
    let labels v := routedSlotLabels σ w (Fin.elim0 : Fin 0 → Fin 4) ∘ (A.words v).get
    let momenta t v := routedSlotMomenta σ t (Fin.elim0 : Fin 0 → ℝ × ℝ) ∘ (A.words v).get
    let ξ v (l : Fin (n v)) := referenceWickAngularMomentum (η ((s v) l).val)
    let charge t v := (∑ i, infraredPhysicalMomenta D.shell.p (labels v) (momenta t v) i) + ∑ l, ξ v l
    let β (v : Fin r) (δ : Fin (f v) → JetMultiIndex) (i : Fin (f v)) :=
      routeBVacuumJetLegEquiv D (labels v i, δ i)
    let leaf t v :=
      ((f v).factorial : ℂ) / ((n v).factorial : ℂ) * (packet7C3SeedPhysicalFactor D (f v) : ℂ) *
        ∑ δ : Fin (f v) → JetMultiIndex,
          PlaneContract.receiverLeaf D (B (f v) (n v) (β v δ) (fun l => col ((s v) l).val))
            (selectedPlaneDirections ∘ β v δ)
            (Sum.elim (fun l => referenceWickCenterMomentum (jetLabelSign (labels v l) • momenta t v l))
              (fun l => η ((s v) l).val))
    let Child v := Item5ChildAllocation (L := JetLeg) A pivot owner v
    let K v (y : Child v) := U ((item5AllocationSlots owner v).map y.2) (f v)
      (fun l => (y.1.val l).1) (fun l => (y.1.val l).2)
    let X v := {y : Child v // (∀ l, (y.1.val l).1.1 = labels v l) ∧
      ∀ l, (y.2 l).2 = col l.val}
    let g := sourceRGShellPairing D (criticalComplexShells D z true j)
    (∀ v, Summable (fun y => ‖K v y‖)) →
    (∀ a b : JetLeg, Summable (fun x : Pt => ‖g.value (a,x) (b,0)‖)) →
    (∀ v, ∑ l, referenceFlavorCharge (labels v l) = 0) →
    (∀ t v, (∀ l, momentumNorm (D.A (momenta t v l)) < 2 * infraredScale D.shell j) →
      InfraredReciprocalMomentum (charge t v) →
      let e := nativeUVC3LatticeSlots (f v) (n v) (hf v)
      HasSum (fun y : (Fin (f v) → JetMultiIndex) × RGAnchoredPositionTuple (f v + n v - 1) =>
        let x := y.2.val ∘ e.symm
        let u := fun l => (selectedPatchFourierCoord (x (.inr l)), col ((s v) l).val)
        U (List.ofFn u) (f v) (fun l => (labels v l, y.1 l)) (x ∘ Sum.inl) *
          (jetSymbolPhase (labels v) (momenta t v) (x ∘ Sum.inl) *
            jetWordMultiplier (labels v) y.1 (momenta t v)) *
          ∏ l, o4WardSamplingPhase (ξ v l) (rgIntegerDisplacement (x (.inr l))))
        (if charge t v = 0 then leaf t v else 0)) →
    let G := diracWickConnectedIncidence (owner 0) A.blackVertex A.whiteVertex σ hc
    (∑' y : ((v : Fin r) → X v) × {x : Fin r → Pt // x (owner 0) = 0},
      let child v := (y.1 v).val
      let place (l : Fin (q+q+0)) :=
        let a := (child (A.owner l)).1.val (A.wordSlot l)
        (a.1,a.2 + y.2.val (A.owner l))
      let e := ((item5PinnedBranchEquiv A pivot owner 0).symm (child,y.2)).2.val
      ((∏ v, K v (child v)) * gaussianMomentCoefficient (jetKernelOneStepCovariance g.value place) σ) *
        ∏ l, Complex.exp (referenceLatticeFourierPairing (η l)
          ((finTwoArrowEquiv ℤ).symm (selectedPatchFourierCoord (e l).1)))) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∫ k : {l : Fin q // l ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
          let t := referenceWickAngularMomentum ∘ G.routeMomenta
            (fun v => ∑ l, if owner l = v then η l else 0) k
          (∏ l, criticalComplexShells D z true j (w l) (t l)) * ∏ v, leaf t v := by
  classical
  intro f hf pivot s n labels momenta ξ charge β leaf Child K X g hK hLine hNeutral hIncoming G
  let angle := referenceWickAngularMomentum ∘ η
  let value := routeBMatchingIncomingSymbol A σ w Fin.elim0 Fin.elim0 X (fun v y => K v y.val)
    (fun _ y l => (y.val.1.val l).2) (fun _ y l => (y.val.1.val l).1.2)
    owner angle (fun l y => (finTwoArrowEquiv ℤ).symm (anchor (y.val.2 ⟨l,rfl⟩)))
  have hCharge (t) (v : Fin r) : charge t v =
      (∑ i, infraredPhysicalMomenta D.shell.p (labels v) (momenta t v) i) +
        ∑ l, if owner l = v then angle l else 0 := by
    have hs : (∑ l, angle ((s v) l).val) = ∑ l, if owner l = v then angle l else 0 := by
      rw [(s v).sum_comp (fun l => angle l.val)]
      rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    exact congrArg ((∑ i, infraredPhysicalMomenta D.shell.p (labels v) (momenta t v) i) + ·) hs
  have hRead (t) (v : Fin r)
      (ht : (∏ l, criticalComplexShells D z true j (w l) (t l)) ≠ 0)
      (hRecip : InfraredReciprocalMomentum (charge t v)) :
      value t v = (if charge t v = 0 then leaf t v else 0) := by
    have hBand := packet9RouteB_routedWord_incomingBand D z j σ w t
      (Fin.elim0 : Fin 0 → ℝ × ℝ) (fun l => l.elim0) ht
    have hMom (l : Fin (f v)) := hBand ((A.words v).get l)
    exact packet9RouteB_routedChildSymbol_eq_of_allocatedIncoming A pivot owner σ w Fin.elim0
      Fin.elim0 angle col U t v (hf v) rfl _
      (hIncoming t v hMom hRecip)
  have hExact (t) (v : Fin r) (ht : ∀ l, criticalComplexShells D z true j (w l) (t l) ≠ 0)
      (hRecip : InfraredReciprocalMomentum
        ((∑ i, infraredPhysicalMomenta D.shell.p (labels v) (momenta t v) i) +
          ∑ l, if owner l = v then angle l else 0)) (hValue : value t v ≠ 0) :
      (∑ i, infraredPhysicalMomenta D.shell.p (labels v) (momenta t v) i) +
        (∑ l, if owner l = v then angle l else 0) = 0 := by
    rw [← hCharge] at hRecip ⊢
    by_contra h
    exact hValue ((hRead t v (Finset.prod_ne_zero_iff.mpr (fun l _ => ht l)) hRecip).trans (if_neg h))
  refine (packet9RouteB_scalarAllocationMatching_eq_integral_of_incomingSupport
    D z j hz A pivot owner σ w hc d hd col U η hη hK hLine hNeutral hExact).trans ?_
  congr 1
  apply integral_congr_ae
  filter_upwards with k
  let t := referenceWickAngularMomentum ∘ G.routeMomenta
    (fun v => ∑ l, if owner l = v then η l else 0) k
  change (∏ l, criticalComplexShells D z true j (w l) (t l)) * ∏ v, value t v =
    (∏ l, criticalComplexShells D z true j (w l) (t l)) * ∏ v, leaf t v
  by_cases ht : (∏ l, criticalComplexShells D z true j (w l) (t l)) = 0
  · rw [ht, zero_mul, zero_mul]
  · congr 1
    apply Finset.prod_congr rfl
    intro v _
    have h0 : charge t v = 0 :=
      vacuumRoutedLocalCharge_eq_zero A (owner 0) owner σ w hc D.shell.p η hη hNeutral k v
    have hRecip : InfraredReciprocalMomentum (charge t v) := by
      rw [h0]
      exact ⟨0, 0, by ext <;> simp⟩
    rw [hRead t v ht hRecip, if_pos h0]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
