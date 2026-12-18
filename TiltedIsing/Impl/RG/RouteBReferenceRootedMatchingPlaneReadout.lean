-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRootedChildMatchingSum
public import TiltedIsing.Impl.RG.RouteBReferenceRoutedVacuumComparison
public import TiltedIsing.Impl.RG.RouteBReferenceChargedVacuumMatching

/-! # Common-cut Fourier comparison on the rooted source-colour fibre -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

variable (D₀ : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
  (hz : ‖nativeStepRatio (physicalNativeShellChart D₀) g j‖ ≤ 1 / 2)
  {m : ℕ} (s : SelectedPlaneShape (m := m+1) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
  (b w σ : Equiv.Perm (Fin s.q)) (col : Fin (m+1) → Fin 3)
  (U : SourceWord → Raw) (B : SelectedPlaneWords)
  (η : Fin (m+1) → ReferenceSamplingPlane) (hη : ∑ l, η l = 0)

local notation "D" => physicalNativeShellChart D₀
local notation "G" => sourceRGShellPairing D (criticalComplexShells D (nativeStepRatio D g) true j)
local notation "A" => relabelledFamily (selectedPlaneOccurrenceFamily s) b w (Equiv.refl (Fin 0))
local notation "cutOwner" => (fun l : Fin (m+1) => Sigma.fst (s.sourceSlots l))
local notation "pick" => relabelPick s.pick b w (Equiv.refl (Fin 0))

include hz hη

/-- Sum the rooted spectral placement on a connected matching over all
its line flavours. Neutral children use the incoming identities, and
a charged child forces both matched terms to vanish. -/
theorem vacuumRootedMatching_fourier_eq_plane_of_incoming
    (sourceBand : ℝ) (hBand : ∀ l, ‖referenceWickAngularMomentum (η l)‖ ≤ sourceBand)
    (hFields : ∀ v, 2 ≤ ((A).words v).length)
    (hLine : ∀ a b : JetLeg, Summable (fun x : Pt => ‖(G).value (a,x) (b,0)‖))
    (hRaw : ∀ e f (a : Fin f → JetLeg) x, (∑ l, referenceFlavorCharge (a l).1) ≠ 0 → U e f a x = 0)
    (hPlane : ∀ v (β : Fin (s.fields v) → SelectedPlaneLeg) c,
    ¬ PlaneFlavourNeutral D (Prod.fst ∘ β) → B (s.fields v) (s.sources v) β c = 0)
    (hFin : ∀ v (β : Fin (s.fields v) → SelectedPlaneLeg) c,
    IsFiniteMeasure (B (s.fields v) (s.sources v) β c).variation)
    (hIncoming : ∀ f n (hf : 2 ≤ f), Even f → n ≤ m+1 →
    ∀ (α : Fin f → Fin 4) (p : Fin f → ℝ × ℝ) (ζ : Fin n → ReferenceSamplingPlane)
      (c₀ : Fin n → Fin 3),
    (∑ l, referenceFlavorCharge (α l)) = 0 →
    (∀ l, momentumNorm ((D).A (p l)) < 2 * infraredScale (D).shell j) →
    (∀ l, ‖referenceWickAngularMomentum (ζ l)‖ ≤ sourceBand) →
    let ξ (l : Fin n) := referenceWickAngularMomentum (ζ l)
    let charge := (∑ l, infraredPhysicalMomenta (D).shell.p α p l) + ∑ l, ξ l
    InfraredReciprocalMomentum charge →
    let e := nativeUVC3LatticeSlots f n hf
    HasSum (fun y : (Fin f → JetMultiIndex) × RGAnchoredPositionTuple (f + n - 1) =>
      let x : Fin f ⊕ Fin n → Pt := y.2.val ∘ e.symm
      let u (l : Fin n) : CoefficientRgEdge := (selectedPatchFourierCoord (x (.inr l)), c₀ l)
      U (List.ofFn u) f (fun l => (α l, y.1 l)) (x ∘ Sum.inl) *
        (jetSymbolPhase α p (x ∘ Sum.inl) * jetWordMultiplier α y.1 p) *
        ∏ l, o4WardSamplingPhase (ξ l) (rgIntegerDisplacement (x (.inr l))))
      (if charge = 0 then
        ((f.factorial : ℂ) / (n.factorial : ℂ)) * (packet7C3SeedPhysicalFactor D f : ℂ) *
          ∑ δ : Fin f → JetMultiIndex,
            let β l := routeBVacuumJetLegEquiv D (α l, δ l)
            receiverLeaf D (B f n β c₀) (selectedPlaneDirections ∘ β)
              (Sum.elim (fun l => referenceWickCenterMomentum (jetLabelSign (α l) • p l)) ζ)
        else 0))
    (hc : (diracWickContractionGraph (A).blackVertex (A).whiteVertex σ).reachableSetoid = ⊤) :
    let pivot (v : Fin (s.r+1)) : Fin ((A).words v).length := ⟨0, by have := hFields v; omega⟩
    let Child v := Item5ChildAllocation (L := JetLeg) A pivot cutOwner v
    let child (v : Fin (s.r+1)) (y : Child v) :=
      U ((item5AllocationSlots cutOwner v).map y.2) ((A).words v).length
        (fun l => (y.1.val l).1) (fun l => (y.1.val l).2)
    (∀ v, Summable (fun y => ‖child v y‖)) →
    let I := ((v : Fin (s.r+1)) → Child v) × {x : Fin (s.r+1) → Pt // x (cutOwner 0) = 0}
    let z (y : I) (l : Fin (s.q+s.q+0)) :=
      let a := (y.1 ((A).owner l)).1.val ((A).wordSlot l)
      (a.1,a.2 + y.2.val ((A).owner l))
    let e (y : I) := ((item5PinnedBranchEquiv A pivot cutOwner 0).symm y).2.val
    let phase (y : I) := ∏ l, Complex.exp (referenceLatticeFourierPairing (η l)
      ((finTwoArrowEquiv ℤ).symm (selectedPatchFourierCoord (e y l).1)))
    let K (y : I) := (∏ v, child v (y.1 v)) * gaussianMomentCoefficient (jetKernelOneStepCovariance (G).value (z y)) σ
    let N := (((s.r+1).factorial : ℂ)⁻¹ * ∏ v, ((s.sources v).factorial : ℂ)) *
      jetKernelOneStepDatumNormalization (packet9RouteBVacuumDatum s).family
    let κ := Sum.elim (Fin.elim0 : Fin 0 → ReferenceSamplingPlane) η
    N * (∑' y : {y : I // (fun l => (item5BranchSourceOffsets y.1 l).2) = col}, K y.val * phase y.val) =
      ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 * selectedPlaneOccurrenceFactor s *
        ∑ ω : Fin s.q → Fin 2, ∑ δ : (v : Fin (s.r+1)) → Fin (s.fields v) → JetMultiIndex,
          let leg (v : Fin (s.r+1)) (l : Fin (s.fields v)) :=
            ((vacuumMatchingLegs D σ ω (fun _ => JetMultiIndex.zero) ((pick).symm ⟨v,l⟩)).1, δ v l)
          let χ i := decide (packet7C3Chirality (referenceLatticeOrientedFlavor D (ω (σ.symm i))) = 1)
          let ψ i := decide (packet7C3Chirality (referenceLatticeOrientedFlavor D (ω i)) = 1)
          planeRoutedReadoutTerm D g j A pick (cutOwner 0) χ ψ
            (fun v l => selectedPlaneDirections (leg v l)) s.sourceSlots
            (fun v => B (s.fields v) (s.sources v) (leg v) (fun l => col (s.sourceSlots.symm ⟨v,l⟩))) κ σ := by
  classical
  intro pivot Child child hChild I z e phase K N κ
  let C (y : I) := (fun l => (item5BranchSourceOffsets y.1 l).2) = col
  let test (y : I) := (∏ v, child v (y.1 v)) * phase y
  let row (y : I) := test y * gaussianMomentCoefficient (jetKernelOneStepCovariance (G).value (z y)) σ
  have hRow (y : I) : K y * phase y = row y := by
    unfold K row test
    ring
  have hPhase (y : I) : ‖phase y‖ = 1 := by simp [phase]
  have hMass : Summable (fun y : I => ‖K y‖) :=
    packet9RouteB_relativeMatching_summable_of_childMass G U A pivot cutOwner σ hc hLine hChild
  have hTest : Summable fun y : {y // C y} => ‖row y.val‖ := by
    have h : Summable (fun y : {y // C y} => ‖K y.val‖) :=
      hMass.comp_injective Subtype.val_injective
    exact h.congr fun y => by
      change ‖K y.val‖ = ‖row y.val‖
      calc
        _ = ‖K y.val‖ * ‖phase y.val‖ := by rw [hPhase, mul_one]
        _ = ‖K y.val * phase y.val‖ := (norm_mul _ _).symm
        _ = _ := congrArg norm (hRow y.val)
  simp_rw [hRow]
  rw [vacuumRootedChildMatching_tsum_eq_flavours D (criticalComplexShells D (nativeStepRatio D g) true j)
    A pivot cutOwner σ col test hTest, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  let label v := routedSlotLabels σ ω (Fin.elim0 : Fin 0 → Fin 4) ∘ ((A).words v).get
  by_cases hNeutral : ∀ v, ∑ l, referenceFlavorCharge (label v l) = 0
  · have hEven (v : Fin (s.r+1)) : Even ((A).words v).length := by
      obtain ⟨hf, _⟩ := vacuumMatchedChildFieldCoordinates D s b w σ ω (fun _ => JetMultiIndex.zero)
        (fun _ => 0) η v
      exact hf ▸ s.fields_even v
    have hOrder (v : Fin (s.r+1)) : (item5AllocationSlots cutOwner v).length ≤ m+1 := by
      let slots := item5AllocationSlotsEquiv cutOwner v
      simpa only [Fintype.card_fin] using
        Fintype.card_le_of_injective (Subtype.val ∘ slots) (Subtype.val_injective.comp slots.injective)
    have hMassAt (piv : ∀ v, Fin ((A).words v).length)
        (hp : ∀ v, (piv v).val = 0) (v : Fin (s.r+1)) :
        Summable (fun y : Item5ChildAllocation (L := JetLeg) A piv cutOwner v =>
          ‖U ((item5AllocationSlots cutOwner v).map y.2) ((A).words v).length
            (fun l => (y.1.val l).1) (fun l => (y.1.val l).2)‖) := by
      have he : piv = pivot := funext fun v => Fin.ext (hp v)
      subst piv
      exact hChild v
    have hLoop := vacuumRoutedMatching_eq_planeJetSum_of_incoming D₀ g j hz s b w σ ω col U B η hη
    dsimp only at hLoop
    have hChildLoop := hLoop (fun v => by
      apply hMassAt
      intro u
      rfl)
    have hLineLoop := hChildLoop (fun a b => by
      change Summable (fun t : Pt => ‖(G).value (a,t) (b,0)‖)
      exact hLine a b)
    have hNeutralLoop := hLineLoop (fun v => by
      change ∑ l, referenceFlavorCharge (label v l) = 0
      exact hNeutral v)
    have hRead := hNeutralLoop (fun t v hp hRecip => by
      let slots := item5AllocationSlotsEquiv cutOwner v
      exact hIncoming _ _ (hFields v) (hEven v) (hOrder v) (label v) _
        (fun l => η (slots l).val) (fun l => col (slots l).val) (hNeutral v) hp (fun l => hBand (slots l).val) hRecip)
    have h := hRead (fun v δ => hFin v _ _) hc
    let X (v : Fin (s.r+1)) := {y : Child v //
      (∀ l, (y.1.val l).1.1 = label v l) ∧ (∀ l, (y.2 l).2 = col l.val)}
    let P := ((v : Fin (s.r+1)) → X v) × {x : Fin (s.r+1) → Pt // x (cutOwner 0) = 0}
    let forget (y : P) : I := (fun v => (y.1 v).val, y.2)
    have hSum : (∑' y : P, row (forget y)) = ∑' y : P, K (forget y) * phase (forget y) :=
      tsum_congr fun y => (hRow (forget y)).symm
    exact (congrArg (N * ·) hSum).trans h
  · obtain ⟨v,hv⟩ := not_forall.mp hNeutral
    have hLeft : (∑' y : ((i : Fin (s.r+1)) → {u : Child i //
        (∀ l, (u.1.val l).1.1 = label i l) ∧ (∀ l, (u.2 l).2 = col l.val)}) ×
          {x : Fin (s.r+1) → Pt // x (cutOwner 0) = 0}, row (fun i => (y.1 i).val,y.2)) = 0 := by
      refine (tsum_congr (fun y => ?_)).trans tsum_zero
      have hChildZero : child v (y.1 v).val = 0 := by
        apply hRaw
        simpa only [(y.1 v).property.1] using hv
      have hProd : (∏ i, child i (y.1 i).val) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ _) hChildZero
      simp only [row, test, hProd, zero_mul]
    calc
      _ = N * 0 := congrArg (N * ·) hLeft
      _ = 0 := mul_zero _
      _ = _ := ?_
    symm
    apply mul_eq_zero.mpr
    right
    apply Finset.sum_eq_zero
    intro δ _
    let jets := (fun u : Σ i, Fin (s.fields i) => δ u.1 u.2) ∘ pick
    have hLeg (i : Fin (s.r+1)) (l : Fin (s.fields i)) :
        vacuumMatchingLegs D σ ω jets ((pick).symm ⟨i,l⟩) =
          ((vacuumMatchingLegs D σ ω (fun _ => JetMultiIndex.zero) ((pick).symm ⟨i,l⟩)).1, δ i l) := by
      have hGet := (pick).apply_symm_apply ⟨i,l⟩
      rcases hSlot : (pick).symm ⟨i,l⟩ with t | t | t
      · simp only [hSlot, vacuumMatchingLegs, jets, Function.comp_apply] at hGet ⊢
        exact congrArg (fun u : Σ i, Fin (s.fields i) => (_, δ u.1 u.2)) hGet
      · simp only [hSlot, vacuumMatchingLegs, jets, Function.comp_apply] at hGet ⊢
        exact congrArg (fun u : Σ i, Fin (s.fields i) => (_, δ u.1 u.2)) hGet
      · exact t.elim0
    simpa only [hLeg] using vacuumMatchedPlaneTerm_eq_zero_of_chargedChild D g j s b w σ ω (cutOwner 0)
      B col κ jets v hv (fun hn => hPlane v _ _ hn)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
