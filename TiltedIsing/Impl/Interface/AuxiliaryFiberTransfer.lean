-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.Perturbation
public import TiltedIsing.Impl.Interface.PhaseTreeQuotient
public import TiltedIsing.Impl.Lozenge.TorusSectorIndex
public import TiltedIsing.Impl.Tetris.QuotientActivity
public import TiltedIsing.Impl.Tetris.QuotientOneStepNode

/-!
# Auxiliary sorting fibers on the matching-period quotient

For an active direction, this module identifies the quotient of the matching-period lattice
with a finite transverse quotient and reads the reference height from its actual sorting
columns. The resulting one-step fibers are the generic quotient fibers used by the three fiber
estimates (the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open Filter Topology
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris

/-- The projection of the auxiliary period group to the plane transverse to direction `i`.
The group is the matching-dependent `Γ_M` from §3.3.5 [`sec:interface-perturbations`]. -/
noncomputable def auxiliarySectorProjection (S : InterfaceMatchingSector) (i : Fin 3) :
    S.periodLattice →+ HexCoord :=
  (sectorProjection i).comp S.periodLattice.subtype

/-- The sector's periodic matching is the canonical lift used by the sector-index proofs. -/
theorem InterfaceMatchingSector.planeMatching_eq_positiveLift (S : InterfaceMatchingSector) :
    S.planeMatching = S.matching.lift_of_injective
      (quotientNeighbor_injective_positive S.n S.Θ₁ S.Θ₂) := by
  apply Subtype.ext
  funext v
  rfl

/-- The sector period subgroup agrees with the lattice in the sector-index theorem. -/
theorem InterfaceMatchingSector.periodLattice_eq_positiveLift (S : InterfaceMatchingSector) :
    S.periodLattice = matchingPeriodLattice
      (S.matching.lift_of_injective (quotientNeighbor_injective_positive S.n S.Θ₁ S.Θ₂)) := by
  simp [InterfaceMatchingSector.periodLattice,
    InterfaceMatchingSector.planeMatching_eq_positiveLift]

/-- The range of the transverse projection is the auxiliary transverse period lattice. -/
theorem auxiliarySectorProjection_range (S : InterfaceMatchingSector) (i : Fin 3) :
    (auxiliarySectorProjection S i).range =
      matchingProjectedLattice S.n S.Θ₁ S.Θ₂ S.planeMatching i := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t.1, t.2, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, rfl⟩

theorem auxiliarySectorProjection_injective (S : InterfaceMatchingSector)
    (i : Fin 3) (hi : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching i) :
    Function.Injective (auxiliarySectorProjection S i) := by
  intro p q hpq
  have hp : p.val ∈ matchingPeriodLattice
      (S.matching.lift_of_injective (quotientNeighbor_injective_positive S.n S.Θ₁ S.Θ₂)) := by
    simpa only [InterfaceMatchingSector.periodLattice_eq_positiveLift] using p.property
  have hq : q.val ∈ matchingPeriodLattice
      (S.matching.lift_of_injective (quotientNeighbor_injective_positive S.n S.Θ₁ S.Θ₂)) := by
    simpa only [InterfaceMatchingSector.periodLattice_eq_positiveLift] using q.property
  apply Subtype.ext
  apply matchingPeriodLattice_projection_injective_of_count_pos
    S.n S.Θ₁ S.Θ₂ S.matching i hi hp hq
  exact hpq

/-- In an active sector, projected matching periods and matching periods are additively
equivalent. The inverse selects the unique lift in `Γ_M` (the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]).
-/
noncomputable def auxiliarySectorPeriodEquiv (S : InterfaceMatchingSector) (i : Fin 3)
    (hi : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching i) :
    S.periodLattice ≃+ (auxiliarySectorProjection S i).range :=
  AddMonoidHom.ofInjective (f := auxiliarySectorProjection S i)
    (auxiliarySectorProjection_injective S i hi)

/-- The finite transverse quotient for direction `i` in the actual matching-period lattice
`Γ_M`. Its height offset is the `i`th coordinate of the unique matching period above each
transverse period (the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). -/
noncomputable def auxiliarySectorQuotient (S : InterfaceMatchingSector) (i : Fin 3)
    (hi : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching i) : FiniteTransverseQuotient where
  periods := (auxiliarySectorProjection S i).range
  finiteIndex := by
    rw [AddSubgroup.finiteIndex_iff, auxiliarySectorProjection_range]
    have hidx := matchingProjectedLattice_index S.n S.Θ₁ S.Θ₂ S.matching i hi
    rw [InterfaceMatchingSector.planeMatching_eq_positiveLift S]
    rw [hidx]
    exact Nat.ne_of_gt hi
  heightOffset :=
    { toFun := fun p => cubeCoord ((auxiliarySectorPeriodEquiv S i hi).symm p).val i
      map_zero' := by fin_cases i <;> simp [cubeCoord]
      map_add' := by
        intro p q
        fin_cases i <;> simp [cubeCoord] }

/-- A base point for an `i`-sorting fiber, with the two transverse coordinates in the order
used by `sectorProjection`. -/
def auxiliarySectorFiberBase (i : Fin 3) (x : HexCoord) : Cube :=
  match i with
  | 0 => (0, x.1, x.2)
  | 1 => (x.2, 0, x.1)
  | 2 => (x.1, x.2, 0)

/-- The reference charge on each auxiliary sorting fiber, read directly from the matching
surface (the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). -/
noncomputable def auxiliarySectorReferenceHeight (S : InterfaceMatchingSector) (i : Fin 3)
    (_hi : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching i) : HexCoord → ℤ :=
  fun x => charge (fiber i (matchingSurface S.planeMatching)
    (auxiliarySectorFiberBase i x))

private theorem auxiliarySectorFiberBase_shift (i : Fin 3) (x : HexCoord) (v : Cube)
    (σ : Cube → Bool) :
    fiber i σ (auxiliarySectorFiberBase i (x + sectorProjection i v)) =
      fiber i σ (auxiliarySectorFiberBase i x + v) := by
  funext z
  fin_cases i <;> simp [fiber, auxiliarySectorFiberBase, sectorProjection,
    setCubeCoord]

/-- The auxiliary reference height has exactly the prescribed offset on each period of the
matching-period quotient (the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). -/
theorem auxiliarySectorReferenceHeight_periodic (S : InterfaceMatchingSector) (i : Fin 3)
    (hi : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching i)
    (x : HexCoord) (p : (auxiliarySectorQuotient S i hi).periods) :
    auxiliarySectorReferenceHeight S i hi (x + p.1) =
      auxiliarySectorReferenceHeight S i hi x +
        (auxiliarySectorQuotient S i hi).heightOffset p := by
  let t := (auxiliarySectorPeriodEquiv S i hi).symm p
  have hproj : sectorProjection i t.val = p.1 := by
    change ((auxiliarySectorProjection S i) t) = p.1
    exact congrArg Subtype.val ((auxiliarySectorPeriodEquiv S i hi).apply_symm_apply p)
  have hbase : fiber i (matchingSurface S.planeMatching)
      (auxiliarySectorFiberBase i (x + p.1)) =
        fiber i (matchingSurface S.planeMatching) (auxiliarySectorFiberBase i x + t.val) := by
    have hbase' := auxiliarySectorFiberBase_shift i x t.val
      (matchingSurface S.planeMatching)
    simpa [hproj] using hbase'
  have hperiod : Function.Periodic (matchingSurface S.planeMatching) t.val := by
    have hmem : t.val ∈ (matchingPeriodHom S.planeMatching).range := by
      rw [← InterfaceMatchingSector.periodLattice_eq_periodHom_range S]
      exact t.property
    obtain ⟨u, hu⟩ := hmem
    intro c
    rw [← hu]
    exact matchingSurface_periodic S.planeMatching u c
  have hends : HasFiberEnds i (matchingSurface S.planeMatching) := by
    rw [InterfaceMatchingSector.planeMatching_eq_positiveLift S]
    exact
      matchingSurface_hasFiberEnds_of_count_pos S.n S.Θ₁ S.Θ₂ S.matching i hi
  have hcharge := fiberCharge_period i (matchingSurface S.planeMatching) hends t.val
    hperiod (auxiliarySectorFiberBase i x)
  change charge (fiber i (matchingSurface S.planeMatching)
      (auxiliarySectorFiberBase i (x + p.1))) = _
  rw [hbase, hcharge]
  rfl

/-- An auxiliary finite modification on the matching-period cylinder: a `Γ_M`-periodic state
with the reference column charges and the first-exit/no-bubble end condition. Its disagreement
support has finitely many classes because the transverse quotient is finite
(the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). -/
abbrev AuxiliaryFiniteModification (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) := QuotientOneStepFiber Q h

/-- The quotient tree, face-component and two-color conclusions proved for every auxiliary
cover with the two diagonal ends (the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). -/
abbrev AuxiliaryQuotientPhaseTreeConclusion {L : AddSubgroup HexCoord}
    {M : PeriodicHoneycombMatching L} (C : AuxiliaryCoverConfig M) : Prop :=
  (auxiliaryQuotientPhaseGraph C).IsTree ∧
  Finite (AuxiliaryQuotientSpinComponents C) ∧
  (∀ b b' : Bond,
    C.spin b.1 ≠ C.spin (b.1 + TiltedIsing.unitVec b.2) →
    C.spin b'.1 ≠ C.spin (b'.1 + TiltedIsing.unitVec b'.2) →
    PlaneSamePlaquetteComponent C.spin b b') ∧
  (∀ b b' : Bond,
    C.spin b.1 ≠ C.spin (b.1 + TiltedIsing.unitVec b.2) →
    C.spin b'.1 ≠ C.spin (b'.1 + TiltedIsing.unitVec b'.2) →
    AuxiliaryQuotientSamePlaquetteComponent C
      (auxiliaryQuotientFaceOfBond b) (auxiliaryQuotientFaceOfBond b')) ∧
  (∀ b : Bond,
    C.spin b.1 ≠ C.spin (b.1 + TiltedIsing.unitVec b.2) →
    (auxiliaryQuotientComponentColor C
        (Quotient.mk _ (QuotientAddGroup.mk b.1)) = true ∧
      auxiliaryQuotientComponentColor C
        (Quotient.mk _ (QuotientAddGroup.mk (b.1 + TiltedIsing.unitVec b.2))) = false) ∨
    (auxiliaryQuotientComponentColor C
        (Quotient.mk _ (QuotientAddGroup.mk b.1)) = false ∧
      auxiliaryQuotientComponentColor C
        (Quotient.mk _ (QuotientAddGroup.mk (b.1 + TiltedIsing.unitVec b.2))) = true))

/-- The reference height, quotient carrier and generic one-step fiber together encode the
auxiliary finite modifications. Their configurations are periodic under `Γ_M`, have the
prescribed column charges, and carry the local inclusion condition as the exact lifted support
identity. This is the carrier transfer asserted in the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]. -/
theorem interfacePerturbedAuxiliaryFiberHypothesesTransfer (S : InterfaceMatchingSector)
    (_hN3 : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2) :
    ∀ (i : Fin 3) (hactive : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching i),
      let Q := auxiliarySectorQuotient S i hactive
      let h : QuotientPeriodicHeight Q :=
        ⟨auxiliarySectorReferenceHeight S i hactive,
          auxiliarySectorReferenceHeight_periodic S i hactive⟩
      ∀ q : AuxiliaryFiniteModification Q h,
        IsQuotientModification Q q.1 h
          (quotientFiberDefectSupportFinset Q h q : Set (TransverseQuotientSites Q)) := by
  intro i hactive
  dsimp
  intro q
  refine ⟨q.2.1, q.2.2.1, q.2.2.2, ?_⟩
  exact quotientFiberDefectSupport_lift _ _ q

/-- The one-step count, activity and budget conclusions on one fixed active auxiliary quotient
fiber (the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). -/
abbrev AuxiliaryFiberOneStepEstimatesAt (βₐ C βₚ : ℝ)
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q) : Prop :=
  (∀ (D : Finset (TransverseQuotientSites Q)) (E : ℕ),
    ∀ s : QuotientDefectPreimages Q h (D : Set (TransverseQuotientSites Q)) E,
      (quotientAffectedVertices Q D).card ≤ 4 * D.card ∧
      2 * D.card ≤ E ∧
      (∑ v ∈ quotientAffectedVertices Q D, quotientLocalDotCount s.1.1 Q v) ≤ 12 * E ∧
      (∑ v ∈ quotientAffectedVertices Q D, quotientLocalArrowCount s.1.1 Q v) ≤
        2 * quotientReferenceArrowCount Q h D + 2 * E) ∧
  (∀ (D : Finset (TransverseQuotientSites Q)) (E : ℕ), 2 * D.card ≤ E →
    Nat.card (QuotientDefectPreimages Q h (D : Set (TransverseQuotientSites Q)) E) ≤
      2 ^ (53 * E) * Nat.choose
        (2 * quotientReferenceArrowCount Q h D + 16 * E) (16 * E)) ∧
  (∀ (W : Finset (TransverseQuotientSites Q)) (m : ℕ),
    (quotientAllowedDefectSupports Q W m).ncard ≤ W.card * 64 ^ m) ∧
  (∀ (β : ℝ) (D : Finset (TransverseQuotientSites Q)), βₐ ≤ β →
    quotientDefectActivity β Q h (D : Set (TransverseQuotientSites Q)) ≤
      ENNReal.ofReal
        (2 * Real.exp (2 * Real.exp (-β / 64) *
          (quotientReferenceArrowCount Q h D : ℝ) - β * (D.card : ℝ)))) ∧
  (∀ (β : ℝ) (W : Finset (QuotientReferencePlaquette Q h)), βₚ ≤ β →
    quotientReferenceBudgetSum β Q h W ≤
      ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * (W.card : ℝ))))

/-- Applying the quotient one-step theorem to the matching-period transverse carrier
gives its enumeration and a priori bounds on every active auxiliary sorting fiber. All constants
remain uniform over matching sectors (the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). -/
theorem interfacePerturbedAuxiliaryActiveFiberEstimates :
    ∃ βₐ C βₚ : ℝ, 0 < C ∧
      ∀ (S : InterfaceMatchingSector),
        0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2 →
        ∀ (i : Fin 3) (hactive :
          0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching i),
          let Q := auxiliarySectorQuotient S i hactive
          let h : QuotientPeriodicHeight Q :=
            ⟨auxiliarySectorReferenceHeight S i hactive,
              auxiliarySectorReferenceHeight_periodic S i hactive⟩
          HasFiberEnds i (matchingSurface S.planeMatching) ∧
          (∀ q : AuxiliaryFiniteModification Q h,
            IsQuotientModification Q q.1 h
              (quotientFiberDefectSupportFinset Q h q :
                Set (TransverseQuotientSites Q))) ∧
          AuxiliaryFiberOneStepEstimatesAt βₐ C βₚ Q h ∧
          (∀ C : AuxiliaryCoverConfig S.planeMatching,
            AuxiliaryQuotientPhaseTreeConclusion C) := by
  let hest := quotientOneStep_node.2.1
  rcases hest with ⟨hlocal, henumeration, hsupports, hactivity, hbudget⟩
  rcases hactivity with ⟨βₐ, hactivity⟩
  rcases hbudget with ⟨C, βₚ, hC, hbudget⟩
  refine ⟨βₐ, C, βₚ, hC, ?_⟩
  intro S hN3 i hactive
  let Q := auxiliarySectorQuotient S i hactive
  let h : QuotientPeriodicHeight Q :=
    ⟨auxiliarySectorReferenceHeight S i hactive,
      auxiliarySectorReferenceHeight_periodic S i hactive⟩
  have hends : HasFiberEnds i (matchingSurface S.planeMatching) := by
    rw [InterfaceMatchingSector.planeMatching_eq_positiveLift S]
    exact matchingSurface_hasFiberEnds_of_count_pos S.n S.Θ₁ S.Θ₂ S.matching i hactive
  have htransfer :=
    interfacePerturbedAuxiliaryFiberHypothesesTransfer S hN3 i hactive
  refine ⟨hends, htransfer, ?_, ?_⟩
  · change AuxiliaryFiberOneStepEstimatesAt βₐ C βₚ Q h
    exact ⟨hlocal Q h, henumeration Q h, hsupports Q,
      (fun β D hβ => hactivity β Q h D hβ),
      (fun β W hβ => hbudget β Q h W hβ)⟩
  · intro C
    exact interfacePerturbedAuxiliaryQuotientPhaseTreeTransfer C

end TiltedIsing.Impl.Interface

end

/-!
## Statements

### Auxiliary fiber-hypothesis transfer

```lean
theorem interfacePerturbedAuxiliaryFiberHypothesesTransfer (S : InterfaceMatchingSector)
    (_hN3 : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2) :
    ∀ (i : Fin 3) (hactive : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching i),
      let Q := auxiliarySectorQuotient S i hactive
      let h : QuotientPeriodicHeight Q :=
        ⟨auxiliarySectorReferenceHeight S i hactive,
          auxiliarySectorReferenceHeight_periodic S i hactive⟩
      ∀ q : AuxiliaryFiniteModification Q h,
        IsQuotientModification Q q.1 h
          (quotientFiberDefectSupportFinset Q h q : Set (TransverseQuotientSites Q))
```

* The matching sector and its matching-period lattice are fixed by `S`; `_hN3` is the source's
  condition that the three-step auxiliary histories are used.
* Each active sorting direction and its charge condition occur in `i` and the following
  positive-count premise.
* `Q` is the quotient of the projection of `Γ_M`; its finite index is the `matchingProjectedLattice_index` identity.
* `h` is the reference charge read on the actual matching-surface columns; its period offset
  comes from the unique matching-period lift.
* An auxiliary finite modification is represented by `q` in the actual generic quotient
  one-step fiber. The conclusion states its `Γ_M` periodicity, no-bubble property, column
  charges, and exact lifted-support/local-inclusion condition as `IsQuotientModification`.

### Active-fiber estimates

```lean
theorem interfacePerturbedAuxiliaryActiveFiberEstimates :
    ∃ βₐ C βₚ : ℝ, 0 < C ∧
      ∀ (S : InterfaceMatchingSector),
        0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2 →
        ∀ (i : Fin 3) (hactive :
          0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching i),
          let Q := auxiliarySectorQuotient S i hactive
          let h : QuotientPeriodicHeight Q :=
            ⟨auxiliarySectorReferenceHeight S i hactive,
              auxiliarySectorReferenceHeight_periodic S i hactive⟩
          HasFiberEnds i (matchingSurface S.planeMatching) ∧
          (∀ q : AuxiliaryFiniteModification Q h,
            IsQuotientModification Q q.1 h
              (quotientFiberDefectSupportFinset Q h q :
                Set (TransverseQuotientSites Q))) ∧
          AuxiliaryFiberOneStepEstimatesAt βₐ C βₚ Q h ∧
          (∀ C : AuxiliaryCoverConfig S.planeMatching,
            AuxiliaryQuotientPhaseTreeConclusion C)
```

* The source condition `N₃(M)>0` is the first positive-count hypothesis; `i` and `hactive`
  quantify every active inverse-sorting direction.
* `Q` is the projection quotient of the matching period lattice `Γ_M`; `h` is the charge on
  the actual matching-surface fibers with its period offset.
* `HasFiberEnds` records the active reference graph on the sorting fibers. The next clause is
  the transfer to `Γ_M` periodicity, exact column charges, no-bubble end tests and lifted local
  inclusion. `AuxiliaryFiberOneStepEstimatesAt` states the local incidence count, preimage
  enumeration, rooted support count, actual activity bound and reference budget.
* The thresholds and coefficient are quantified before the matching sector and direction;
  they come unchanged from `quotientOneStep_node` and are absolute.
* The source's first-exit phase-tree conclusion is separately supplied by the `interfacePerturbedAuxiliaryQuotientPhaseTreeTransfer` for each cover with its two diagonal
  ends (the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]).
-/
