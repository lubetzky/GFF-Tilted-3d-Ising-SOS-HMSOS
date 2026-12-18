-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceFieldMatchingFlavours
public import TiltedIsing.Impl.RG.RouteBReferenceFieldMatchingRootedSeries
public import TiltedIsing.Impl.RG.RouteBReferenceOrderedFieldPlacement

/-! # Reindexing the ordered lattice matching into its rooted flavour fibres -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Reference.Packet7R1

private noncomputable def orderedMatchingFlavourEquiv
    {X : Type*} {q f m : ℕ} (σ : Equiv.Perm (Fin q))
    (α : Fin f → Fin 4) (col : Fin m → Fin 3)
    (first : Fin (q+q+f))
    (E : X ≃ {w : (Fin (q+q+f) → JetLeg × Pt) × (Fin m → CoefficientRgEdge) //
      (w.1 first).2 = 0 ∧ (∀ i, (w.1 (Fin.natAdd (q+q) i)).1.1 = α i) ∧
        (∀ l, (w.2 l).2 = col l)})
    (ω : Fin q → Fin 2) :
    let labels := routedSlotLabels σ ω α
    {x // ∀ l, ((E x).val.1 l).1.1 = labels l} ≃
      {w : {w : Fin (q+q+f) → JetLeg × Pt // (w first).2 = 0} × (Fin m → CoefficientRgEdge) //
        (∀ l, (w.1.val l).1.1 = labels l) ∧ (∀ l, (w.2 l).2 = col l)} := by
  intro labels
  let pack : {w : {w : (Fin (q+q+f) → JetLeg × Pt) × (Fin m → CoefficientRgEdge) //
        (w.1 first).2 = 0 ∧ (∀ i, (w.1 (Fin.natAdd (q+q) i)).1.1 = α i) ∧
          (∀ l, (w.2 l).2 = col l)} // ∀ l, (w.val.1 l).1.1 = labels l} ≃
      {w : {w : Fin (q+q+f) → JetLeg × Pt // (w first).2 = 0} × (Fin m → CoefficientRgEdge) //
        (∀ l, (w.1.val l).1.1 = labels l) ∧ (∀ l, (w.2 l).2 = col l)} :=
    { toFun := fun w => ⟨(⟨w.val.val.1,w.val.property.1⟩,w.val.val.2),
        w.property,w.val.property.2.2⟩
      invFun := fun w => ⟨⟨(w.val.1.val,w.val.2),w.val.1.property,
        (fun i => by simpa only [labels, routedSlotLabels, Fin.append_right, Function.comp_apply]
          using w.property.1 (Fin.natAdd (q+q) i)),w.property.2⟩,w.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Equiv.subtypeEquiv E (fun _ => Iff.rfl)).trans pack

private theorem matching_tsum_eq_flavours
    (D : AdaptedInfraredCutoffData) (K : Fin 2 → ℝ × ℝ → ℂ)
    {U : SourceWord → Raw}
    {X : Type*} {r q f m : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q+q+f))
    (mask : (v : Fin r) → (Fin (A.words v).length → JetLeg) → Prop)
    (owner : Fin m → Fin r) (σ : Equiv.Perm (Fin q))
    (α : Fin f → Fin 4) (u : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (col : Fin m → Fin 3) (first : Fin (q+q+f))
    (E : X ≃ {w : (Fin (q+q+f) → JetLeg × Pt) × (Fin m → CoefficientRgEdge) //
      (w.1 first).2 = 0 ∧ (∀ i, (w.1 (Fin.natAdd (q+q) i)).1.1 = α i) ∧
        (∀ l, (w.2 l).2 = col l)}) :
    let G := sourceRGShellPairing D K
    let row (x : X) :=
      routeBFieldMatchingTestedRow G U A mask owner σ α u η (E x).val.1 (E x).val.2
    Summable (fun x => ‖row x‖) →
    (∑' x, row x) = ∑ ω : Fin q → Fin 2,
      ∑' x : {x // ∀ l, ((E x).val.1 l).1.1 = routedSlotLabels σ ω α l}, row x.val := by
  classical
  intro G row hSum
  let z := fun x => (E x).val.1
  let test := fun x =>
    let src := (E x).val.2
    let ret (i : Fin f) := Fin.natAdd (q+q) i
    jetKernelOneStepInputProduct A
      (sourceRGRawMaskedInput A mask
        (fun v => U (subword (List.ofFn src) (owner ∘ Fin.cast List.length_ofFn) v))) (z x) *
      ((jetSymbolPhase α u (Prod.snd ∘ z x ∘ ret) *
        jetWordMultiplier α (fun i => (z x (ret i)).1.2) u) *
        ∏ i, o4WardSamplingPhase (η i) (rgIntegerDisplacement (anchor (src i))))
  have hRow (x) : row x = test x *
      gaussianMomentCoefficient (jetKernelOneStepCovariance G.value (z x ∘ Fin.castAdd f)) σ := by
    unfold row test routeBFieldMatchingTestedRow
    exact mul_right_comm _ _ _
  have hFlavours := routeB_fieldMatching_tsum_eq_flavours_of_summable D K σ α z
    (fun x i => (E x).property.2.1 i) test
    (hSum.congr fun x => congrArg norm (hRow x))
  refine (tsum_congr hRow).trans (hFlavours.trans ?_)
  apply Finset.sum_congr rfl
  intro ω _
  exact tsum_congr fun x => (hRow x.val).symm

private theorem matchingFlavour_tsum_eq_rooted
    (D : AdaptedInfraredCutoffData) (K : Fin 2 → ℝ × ℝ → ℂ)
    {U : SourceWord → Raw} (hU : PhysicalT2SourceCovariant D.shell.p U)
    {X : Type*} {r q f m : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q+q+f))
    (root : Fin r) (pivot : (v : Fin r) → Fin (A.words v).length)
    (mask : (v : Fin r) → (Fin (A.words v).length → JetLeg) → Prop)
    (owner : Fin m → Fin r) (σ : Equiv.Perm (Fin q))
    (α : Fin f → Fin 4) (u : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (col : Fin m → Fin 3) (first : Fin (q+q+f))
    (E : X ≃ {w : (Fin (q+q+f) → JetLeg × Pt) × (Fin m → CoefficientRgEdge) //
      (w.1 first).2 = 0 ∧ (∀ i, (w.1 (Fin.natAdd (q+q) i)).1.1 = α i) ∧
        (∀ l, (w.2 l).2 = col l)})
    (ω : Fin q → Fin 2)
    (hRec : InfraredReciprocalMomentum
      ((∑ l, infraredPhysicalMomenta D.shell.p α u l) + ∑ l, η l)) :
    let G := sourceRGShellPairing D K
    let row (x : X) :=
      routeBFieldMatchingTestedRow G U A mask owner σ α u η (E x).val.1 (E x).val.2
    let B := routeBFieldMatchingLabelledPlacementEquiv A root pivot owner
      (routedSlotLabels σ ω α) col
    Summable (fun x => ‖row x‖) →
    (∑' x : {x // ∀ l, ((E x).val.1 l).1.1 = routedSlotLabels σ ω α l}, row x.val) =
      ∑' y, ∑' x,
      let w := B.symm (y,x)
      routeBFieldMatchingTestedRow G U A mask owner σ α u η w.val.1.val w.val.2 := by
  intro G row B hSum
  let labels := routedSlotLabels σ ω α
  let T := {w : {w : Fin (q+q+f) → JetLeg × Pt // (w first).2 = 0} × (Fin m → CoefficientRgEdge) //
        (∀ l, (w.1.val l).1.1 = labels l) ∧ (∀ l, (w.2 l).2 = col l)}
  let F := orderedMatchingFlavourEquiv σ α col first E ω
  let value (w : T) := routeBFieldMatchingTestedRow G U A mask owner σ α u η
    w.val.1.val w.val.2
  have hValue (x : {x // ∀ l, ((E x).val.1 l).1.1 = labels l}) : value (F x) = row x.val := rfl
  have hNorm : Summable (fun w : T => ‖value w‖) :=
    F.summable_iff.mp ((hSum.comp_injective Subtype.val_injective).congr
      (fun x => congrArg norm (hValue x).symm))
  refine (tsum_congr (fun x => (hValue x).symm)).trans ((F.tsum_eq value).trans ?_)
  exact routeB_fieldMatching_tsum_eq_rooted_of_reciprocal G hU A root pivot mask owner σ
    α u η ω col first hRec hNorm.of_norm

private theorem matching_tsum_eq_rootedFlavours
    (D : AdaptedInfraredCutoffData) (K : Fin 2 → ℝ × ℝ → ℂ)
    {U : SourceWord → Raw} (hU : PhysicalT2SourceCovariant D.shell.p U)
    {X : Type*} {r q f m : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q+q+f))
    (root : Fin r) (pivot : (v : Fin r) → Fin (A.words v).length)
    (mask : (v : Fin r) → (Fin (A.words v).length → JetLeg) → Prop)
    (owner : Fin m → Fin r) (σ : Equiv.Perm (Fin q))
    (α : Fin f → Fin 4) (u : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (col : Fin m → Fin 3) (first : Fin (q+q+f))
    (E : X ≃ {w : (Fin (q+q+f) → JetLeg × Pt) × (Fin m → CoefficientRgEdge) //
      (w.1 first).2 = 0 ∧ (∀ i, (w.1 (Fin.natAdd (q+q) i)).1.1 = α i) ∧
        (∀ l, (w.2 l).2 = col l)})
    (hRec : InfraredReciprocalMomentum
      ((∑ l, infraredPhysicalMomenta D.shell.p α u l) + ∑ l, η l)) :
    let G := sourceRGShellPairing D K
    let row (x : X) :=
      routeBFieldMatchingTestedRow G U A mask owner σ α u η (E x).val.1 (E x).val.2
    let B (ω : Fin q → Fin 2) := routeBFieldMatchingLabelledPlacementEquiv A root pivot owner
      (routedSlotLabels σ ω α) col
    Summable (fun x => ‖row x‖) →
    (∑' x, row x) = ∑ ω : Fin q → Fin 2, ∑' y, ∑' x,
      let w := (B ω).symm (y,x)
      routeBFieldMatchingTestedRow G U A mask owner σ α u η w.val.1.val w.val.2 := by
  classical
  intro G row B hSum
  refine (matching_tsum_eq_flavours D K (U := U) A mask owner σ α u η col first E hSum).trans ?_
  apply Finset.sum_congr rfl
  intro ω _
  exact matchingFlavour_tsum_eq_rooted D K hU A root pivot mask owner σ α u η col first E ω hRec hSum

/-- At a reciprocal total transfer, split the original ordered matching
series by fast-line flavour and move its pin to the chosen child pivot.
All source slots and the given retained permutation are preserved. -/
theorem routeB_orderedMatching_tsum_eq_rootedFlavours
    (D : AdaptedInfraredCutoffData) (K : Fin 2 → ℝ × ℝ → ℂ)
    {U : SourceWord → Raw} (hU : PhysicalT2SourceCovariant D.shell.p U)
    {r q f m : ℕ} (hf : 2 ≤ f) (A : GaussianOccurrenceFamily (Fin r) (q+q+f))
    (root : Fin r) (pivot : (v : Fin r) → Fin (A.words v).length)
    (mask : (v : Fin r) → (Fin (A.words v).length → JetLeg) → Prop)
    (owner : Fin m → Fin r) (σ : Equiv.Perm (Fin q))
    (α : Fin f → Fin 4) (u : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (col : Fin m → Fin 3) (π : Equiv.Perm (Fin f))
    (hRec : InfraredReciprocalMomentum
      ((∑ l, infraredPhysicalMomenta D.shell.p (α ∘ π) (u ∘ π) l) + ∑ l, η l)) :
    let G := sourceRGShellPairing D K
    let E := routeBOrderedFieldOccurrenceEquiv (q := q) hf α col π
    let row (x : ((Fin f → JetMultiIndex) × RGAnchoredPositionTuple (f+m-1)) ×
        (Fin (q+q) → JetLeg × Pt)) :=
      routeBFieldMatchingTestedRow G U A mask owner σ (α ∘ π) (u ∘ π) η (E x).val.1 (E x).val.2
    let B (ω : Fin q → Fin 2) := routeBFieldMatchingLabelledPlacementEquiv A root pivot owner
      (routedSlotLabels σ ω (α ∘ π)) col
    Summable (fun x => ‖row x‖) →
    (∑' x, row x) = ∑ ω : Fin q → Fin 2, ∑' y, ∑' x,
      let w := (B ω).symm (y,x)
      routeBFieldMatchingTestedRow G U A mask owner σ (α ∘ π) (u ∘ π) η w.val.1.val w.val.2 :=
  matching_tsum_eq_rootedFlavours D K hU A root pivot mask owner σ (α ∘ π) (u ∘ π) η col
    (Fin.natAdd (q+q) (π.symm ⟨0, by omega⟩)) (routeBOrderedFieldOccurrenceEquiv hf α col π) hRec

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
