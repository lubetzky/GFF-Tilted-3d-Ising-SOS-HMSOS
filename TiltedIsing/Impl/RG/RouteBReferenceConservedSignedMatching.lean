-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceConservedReceiverMatching
public import TiltedIsing.Impl.RG.RouteBReferenceSortedMatchingWords
public import TiltedIsing.Impl.RG.RouteBReferenceRetainedSampledLoop
import TiltedIsing.Impl.RG.RouteBReferenceContractedSumRegroup
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead

/-! # The signed receiver term at a sorted retained cut -/

public section

open Classical
open scoped BigOperators
open MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

open Classical in
/-- The normalized lattice loop after selecting an ordered incoming word at each child. -/
@[expose] noncomputable def routeB_orderedLatticeMatchingRead
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {r m : ℕ} {src : Fin (r+1) → ℕ}
    (L : JetKernelOneStepColorDatum (r+1))
    (legs : ∀ v, Fin (L.degree v+2) → SelectedPlaneLeg)
    (order : ∀ v, Equiv.Perm (Fin (L.degree v+2))) (keep : Fin m ≃ Σ v, Fin (src v))
    (τ : Equiv.Perm (Fin L.pairs)) (ω : Fin L.pairs → Fin 2)
    (α : Fin L.external → Fin 4) (u : Fin L.external → ℝ × ℝ)
    (η : Fin m → ℝ × ℝ) (U : SelectedPlaneWords) (col : Fin m → Fin 3)
    (h : (diracWickContractionGraph L.family.blackVertex L.family.whiteVertex τ).reachableSetoid = ⊤) :
    ℂ :=
  let G := diracWickConnectedIncidence 0 L.family.blackVertex L.family.whiteVertex τ h
  let extra (v : Fin (r+1)) :=
    referenceWickCenterMomentum (∑ l, if (keep l).1 = v then η l else 0)
  let a := L.family.wickCenterCharges τ D.shell.p ω α u + extra
  ∫ k : {i : Fin L.pairs // i ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
    let mm := G.routeMomenta a k
    (∏ i, criticalComplexShells D (nativeStepRatio D g) true j (ω i)
      (referenceWickAngularMomentum (mm i))) * ∏ v,
      let i (l : Fin (L.degree v+2)) :=
        L.family.routedSlotsEquiv L.degree L.length ⟨v,order v l⟩
      let lab := routedSlotLabels τ ω α ∘ i
      let mom := routedSlotMomenta τ (referenceWickAngularMomentum ∘ mm) u ∘ i
      receiverLeaf D (U (L.degree v+2) (src v) (legs v) (fun l => col (keep.symm ⟨v,l⟩)))
        (selectedPlaneDirections ∘ legs v)
        (Sum.elim (fun l => referenceWickCenterMomentum (jetLabelSign (lab l) • mom l))
          (fun l => referenceWickCenterMomentum (η (keep.symm ⟨v,l⟩))))

private theorem receiverLeaf_eq_planeLeafSymbolTerm
    (D : AdaptedInfraredCutoffData) {r : ℕ} {fields sources : Fin (r+1) → ℕ}
    (v : Fin (r+1)) (M : VM (fields v) (sources v))
    (dirs : Fin (fields v) → List (Fin 2)) (μ : Slots (fields v) (sources v) → Plane) :
    @planeLeafSymbolTerm r fields sources (packet7C3Parameters D) _
      (planeHalf_pos D) v M dirs μ = receiverLeaf D M dirs μ := rfl

private theorem loopProductMeasure_eq (ι : Type) (a b : Fintype ι) :
    @Measure.pi ι (fun _ => ReferenceSamplingPlane) a _ (fun _ => volume) =
      @Measure.pi ι (fun _ => ReferenceSamplingPlane) b _ (fun _ => volume) :=
  congrArg (fun I => @Measure.pi ι (fun _ => ReferenceSamplingPlane) I _ (fun _ => volume))
    (Subsingleton.elim a b)

/-- Two enumerations of the same finite index type define the same loop integral. -/
theorem routeB_loopIntegral_eq_of_same_integrand {ι : Type} {a b : Fintype ι}
    {F G : (ι → ReferenceSamplingPlane) → ℂ} (h : F = G) :
    (∫ k, F k ∂(@Measure.pi ι (fun _ => ReferenceSamplingPlane) a _ (fun _ => volume))) =
      ∫ k, G k ∂(@Measure.pi ι (fun _ => ReferenceSamplingPlane) b _ (fun _ => volume)) := by
  rw [h, loopProductMeasure_eq ι a b]

/-- After the local receiver expansion, the actual lattice datum and its sorted plane cut
have the same signed term for each connected matching and compatible neutral child word. -/
theorem routeB_sortedRetainedReceiverMatching_eq
    (D₀ : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (physicalNativeShellChart D₀) g j‖ ≤ 1/2)
    {r m : ℕ} {d src : Fin (r+1) → ℕ}
    (legs : ∀ v, Fin (d v+2) → SelectedPlaneLeg)
    (K : NativePositionRetainedSubset (fun v => d v+2) (fun v l => (legs v l).1))
    (π : ∀ v, Equiv.Perm (Fin (d v+2))) (he : ∀ v, Even (d v+2))
    (keep : Fin m ≃ Σ v, Fin (src v)) (hkeep : ∀ v, StrictMono (fun k => keep.symm ⟨v,k⟩))
    (α : Fin K.degree → Fin 4) (u : Fin K.degree → ℝ × ℝ)
    (η : Fin m → ℝ × ℝ) (col : Fin m → Fin 3) (U : SelectedPlaneWords)
    (κ : Fin K.degree ⊕ Fin m → ReferenceSamplingPlane)
    (hκRead : κ = Sum.elim
      (fun l => referenceWickCenterMomentum (jetLabelSign (α l) • u l))
      (fun l => referenceWickCenterMomentum (η l)))
    (hκ : ∑ l, κ l = 0) (hN : ∀ v, PlaneFlavourNeutral (physicalNativeShellChart D₀) (Prod.fst ∘ legs v))
    (L : JetKernelOneStepColorDatum (r+1)) (hL : L = planeLatticeDatum K π he) :
    let D := physicalNativeShellChart D₀
    ∃ b₀ w₀ : Equiv.Perm (Fin K.pairs), ∃ t₀ : Equiv.Perm (Fin K.degree),
      ∀ p : Equiv.Perm (Fin K.degree),
        let s := finiteWindowRetainedShape he (fun v => Nat.zero_lt_succ (d v+1)) legs K keep hkeep p
        let A := selectedPlaneOccurrenceFamily s
        let b := (finiteWindowRetainedCutPerms K).1⁻¹ * b₀
        let w := (finiteWindowRetainedCutPerms K).2⁻¹ * w₀
        let t := p⁻¹ * t₀
        let E := finCongr ((congrArg JetKernelOneStepColorDatum.pairs hL).trans (planeLatticeDatum_pairs K π he))
        let e := finCongr ((congrArg JetKernelOneStepColorDatum.external hL).trans (planeLatticeDatum_external K π he))
        let datum := planeLatticeDatum K π he
        HEq (permuteWords datum.family (planeWordPerm K π he))
          (exchangedFamily (relabelledFamily A b w t)) ∧
        (∀ v (l : Fin (d v+2)),
          Fin.cast (congrArg₂ (fun q f : ℕ => q+q+f)
            (planeLatticeDatum_pairs K π he) (planeLatticeDatum_external K π he))
            ((datum.family.words v).get (Fin.cast (datum.length v).symm l)) =
            slotEnum K.pairs K.degree ((exchangedPick (relabelPick s.pick b w t)).symm ⟨v,π v l⟩)) ∧
        ∀ (σ : Equiv.Perm (Fin K.pairs)) (ω : Fin K.pairs → Fin 2),
          (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤ →
          (∀ v, (Prod.fst ∘ legs v) = fun l => (routeBRetainedMatchingLegs D σ ω
            (planeColourOfLabel D ∘ α) (fun _ => JetMultiIndex.zero) (s.pick.symm ⟨v,l⟩)).1) →
          let τ := E.symm.permCongr (((wickRelabel b w).symm σ)⁻¹)
          let ω' := (ω ∘ (σ.trans b.symm).symm) ∘ E
          let α' := (α ∘ t) ∘ e
          let u' := (u ∘ t) ∘ e
          ∃ h : (diracWickContractionGraph L.family.blackVertex L.family.whiteVertex τ).reachableSetoid = ⊤,
            let C := ((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ r *
              (((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^ K.pairs)
            A.wickSign * ((∏ l, planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D)
              (κ (.inl l)) (selectedPlaneDirections (legs (s.pick (.inr (.inr l))).1 (s.pick (.inr (.inr l))).2))) *
              @planeRoutedReadoutTerm r K.pairs K.degree m (fun v => d v+2) src D g j A s.pick 0
                (selectedPlaneBlackColour s) (selectedPlaneWhiteColour s)
                (fun v l => selectedPlaneDirections (legs v l)) keep
                (fun v => U (d v+2) (src v) (legs v) (fun l => col (keep.symm ⟨v,l⟩))) κ σ) =
            (L.family.wickSign * (((∏ v, (π v).sign : ℤˣ) : ℤ) : ℂ) *
              (τ.sign : ℂ) * ((e.symm.permCongr t).sign : ℂ)) * C *
            routeB_orderedLatticeMatchingRead D g j L
              (fun v l => legs v (Fin.cast (congrArg (· + 2)
                (congrFun (congrArg JetKernelOneStepColorDatum.degree hL) v)) l))
              (fun v => (finCongr (congrArg (· + 2)
                (congrFun (congrArg JetKernelOneStepColorDatum.degree hL) v))).symm.permCongr (π v).symm)
              keep τ ω' α' u' η U col h := by
  subst κ
  subst L
  intro D
  let L := planeLatticeDatum K π he
  let κ : Fin K.degree ⊕ Fin m → ReferenceSamplingPlane := Sum.elim
    (fun l => referenceWickCenterMomentum (jetLabelSign (α l) • u l))
    (fun l => referenceWickCenterMomentum (η l))
  have hSorted := routeB_retainedMatching_sortedWords legs K π he keep hkeep
  rcases hSorted with ⟨b₀,w₀,t₀,hSorted⟩
  refine ⟨b₀,w₀,t₀,?_⟩
  intro p s A b w t E e datum
  obtain ⟨hA,hSlot,hSign⟩ := hSorted p
  refine ⟨hA, hSlot, ?_⟩
  intro σ ω hc hMatch τ ω' α' u'
  have hSign' := hSign σ
  dsimp only at hSign'
  have hwords (v : Fin (r+1)) :
      A.words v = List.ofFn (fun l => slotEnum K.pairs K.degree (s.pick.symm ⟨v,l⟩)) := by
    rw [show A = relabelledFamily K.occurrences (finiteWindowRetainedCutPerms K).1
        (finiteWindowRetainedCutPerms K).2 p from
      finiteWindowRetainedShape_family_eq he (fun v => Nat.zero_lt_succ (d v+1)) legs K keep hkeep p]
    exact relabelledFamily_words _ _ K.occurrences_words _ _ _ v
  let line (ω : Fin 2) (p : ReferenceSamplingPlane) :=
    criticalComplexShells D (nativeStepRatio D g) true j ω (referenceWickAngularMomentum p)
  obtain ⟨h,_,hLoop⟩ := routeB_orderedRetainedReceiverLoop_eq D
    (planeLatticeDatum_pairs K π he) (planeLatticeDatum_external K π he)
    L.family A s.pick hwords (planeWordPerm K π he) L.length keep b w σ t hA hc
    ω α u η line U legs col hN hMatch
  refine ⟨h,?_⟩
  intro C
  let V (v : Fin (r+1)) := U (d v+2) (src v) (legs v) (fun l => col (keep.symm ⟨v,l⟩))
  obtain ⟨h₂,hPlane⟩ := @retainedMatching_planeLeaves_eq_sampledLoop D₀ g j hz
    r K.pairs K.degree m (fun v => d v+2) src A s.pick 0 0
    keep b w σ t ω hc κ hκ V (fun v => complexMeasure_isFiniteMeasure_variation (V v))
    (fun v l => selectedPlaneDirections (legs v l))
  have hBlack (i : Fin K.pairs) :
      selectedPlaneBlackColour s i =
        decide (packet7C3Chirality (referenceLatticeOrientedFlavor D (ω (σ.symm i))) = 1) := by
    let x := s.pick (.inl i)
    have hx := congrFun (hMatch x.1) x.2
    change (legs x.1 x.2).1 = _ at hx
    rw [show s.pick.symm ⟨x.1,x.2⟩ = .inl i from s.pick.symm_apply_apply _] at hx
    exact congrArg Prod.fst hx
  have hWhite (i : Fin K.pairs) :
      selectedPlaneWhiteColour s i =
        decide (packet7C3Chirality (referenceLatticeOrientedFlavor D (ω i)) = 1) := by
    let x := s.pick (.inr (.inl i))
    have hx := congrFun (hMatch x.1) x.2
    change (legs x.1 x.2).1 = _ at hx
    rw [show s.pick.symm ⟨x.1,x.2⟩ = .inr (.inl i) from s.pick.symm_apply_apply _] at hx
    exact congrArg Prod.fst hx
  have hCard : Fintype.card {v : Fin (r+1) // v ≠ 0} = r := by
    simp [Fintype.card_subtype_compl]
  dsimp only at hLoop
  dsimp only at hPlane
  rw [hCard] at hPlane
  simp only [receiverLeaf_eq_planeLeafSymbolTerm] at hPlane
  let order (v : Fin (r+1)) := wordPosPerm (planeWordPerm K π he) d L.length v
  have hOrder : (fun v => (π v).symm) = order :=
    funext fun v => (wordPosPerm_planeWordPerm K π he v).symm
  let signed : ℂ := L.family.wickSign * (((∏ v, (π v).sign : ℤˣ) : ℤ) : ℂ) *
    (τ.sign : ℂ) * ((e.symm.permCongr t).sign : ℂ)
  have hSign'' : signed * (-1) ^ K.pairs = A.wickSign * (σ.sign : ℂ) := by
    unfold signed τ
    rw [Equiv.Perm.sign_permCongr]
    exact hSign'
  let A' := exchangedFamily (relabelledFamily A b w t)
  let τ' := ((wickRelabel b w).symm σ)⁻¹
  let H := diracWickConnectedIncidence 0 A'.blackVertex A'.whiteVertex τ' h₂
  let planeLoop : ℂ :=
    ∫ k : {i : Fin K.pairs // i ∉ Set.range H.parentLine} → ReferenceSamplingPlane,
      let mm := H.routeMomenta (retainedCharge (retainedVertex s.pick keep) κ) k
      (∏ i, line (ω ((σ.trans b.symm).symm i)) (mm i)) * ∏ v,
        receiverLeaf D (V v) (selectedPlaneDirections ∘ legs v)
          (planeLegMomentum (exchangedPick (relabelPick s.pick b w t)) keep τ' mm
            (κ ∘ Equiv.sumCongr t (Equiv.refl (Fin m))) v)
  refine routeB_signedContraction_eq K.pairs A.wickSign (σ.sign : ℂ) signed C
    planeLoop _ _ hSign'' ?_ ?_
  · rw [funext hBlack, funext hWhite]
    refine hPlane.trans ?_
    let base : ℂ := (((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ r
    let scale : ℂ := (((packet7C3Parameters D).sqrtDisc : ℂ) /
      ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^ K.pairs
    have hFactor : base * (scale * (-1) ^ K.pairs) = C * (-1) ^ K.pairs :=
      (mul_assoc base scale ((-1 : ℂ) ^ K.pairs)).symm
    rw [← hFactor]
    apply congrArg (fun x : ℂ => (σ.sign : ℂ) * (base * (scale * (-1) ^ K.pairs)) * x)
    unfold planeLoop
    simp only [volume_pi]
    apply routeB_loopIntegral_eq_of_same_integrand
    funext k
    congr 1
  · symm
    change routeB_orderedLatticeMatchingRead D g j L legs (fun v => (π v).symm)
      keep τ ω' α' u' η U col h = _
    rw [hOrder]
    change routeB_orderedLatticeMatchingRead D g j L legs order keep τ ω' α' u' η U col h = planeLoop
    unfold routeB_orderedLatticeMatchingRead
    dsimp only [order, planeLoop]
    refine Eq.trans ?_ (hLoop.trans ?_)
    all_goals
      simp only [volume_pi]
      apply routeB_loopIntegral_eq_of_same_integrand
      funext k
      apply congrArg₂ (· * ·)
      · rfl
      · rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
