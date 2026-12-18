-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPlanarKernelStatement
public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferDiagonalStatement
public import TiltedIsing.Impl.Transfer.PhysicalHmsosQuotientFibers
public import TiltedIsing.Impl.Transfer.PhysicalReconstructionConditioning

/-! # Statement of the common decorated diagonal limit

§6.3.1 [`sec:hmsos-reconstruction`]. Local observations use the common
countable carrier, including complete period-labelled wrapping data.
The observation system and its exact encoding properties are conclusions
of the statement, never hypotheses replacing a missing dependency.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Hmsos
open TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

instance : Countable HmsosCommonMarkedList := hmsosCommonMarkedList_countable
instance : TopologicalSpace HmsosCommonMarkedList := ⊥
instance : DiscreteTopology HmsosCommonMarkedList := ⟨rfl⟩
instance : MeasurableSpace HmsosCommonMarkedList := borel _
instance : BorelSpace HmsosCommonMarkedList := ⟨rfl⟩

/-- Complete finite-list values are discrete cylinder data, as required
at §6.3.1 [`sec:hmsos-reconstruction`]; the proof of Lemma 6.15 [`lem:physical-reconstruction`]. In Mathlib this is the bottom
topology; the top topology would forget every defect-list observation. -/
theorem hmsosCommonMarkedList_singleton_isClopen (L : HmsosCommonMarkedList) :
    IsClopen ({L} : Set HmsosCommonMarkedList) := isClopen_discrete _

/-- All finite-window complete marked observations of one configuration. -/
abbrev HmsosCommonDecoration := Finset HexVertex → HmsosCommonMarkedList

/-- One reference configuration together with its complete local lists. -/
abbrev HmsosCommonDiagonalData := PhysicalPalmDiagonalData HmsosCommonDecoration

/-- Decode the periodic branch without losing its period labels. -/
def hmsosPeriodicCommonListDecode (c : HmsosPeriodicCommonList) :
    Σ n : ℕ+, Σ Θ₁ : ℕ+, Σ Θ₂ : ℕ+, HmsosLocalDefectList n Θ₁ Θ₂ :=
  Quotient.lift hmsosDecodePeriodicList (fun _ _ h => h) c

/-- An entire connected planar lift of a selected periodic defect support,
with its constraint neighbourhood embedded and its full footprint meeting
the prescribed planar window. No sorting-height cutoff is imposed. -/
def HmsosEmbeddedSupport {n Θ₁ Θ₂ : ℕ+}
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂) (A : Finset HexVertex)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (E : Finset Square) : Prop :=
  E.Nonempty ∧ SqStarConnected (E : Set Square) ∧
    Set.InjOn (fun x : Square =>
      (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂)) (nbhd2 (E : Set Square)) ∧
    E.image (fun x => (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂)) = D ∧
    ∃ v ∈ A, ∃ t ∈ footprintStackPattern ψ.sortSpin E, v = t.1 ∨ v = t.2

/-- A sheet selects the unique complete lift at each observed component.
If a component wraps, or two of its period translates meet the window,
this predicate fails and the period-labelled branch must be retained. -/
def HmsosObservationSheet {n Θ₁ Θ₂ : ℕ+}
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (A : Finset HexVertex) (S : Finset Square) : Prop :=
  ∀ d ∈ hmsosDefectListRepresentative ψ
      (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) σ,
    let E := S.filter fun x => QuotientAddGroup.mk x ∈ d.support
    HmsosEmbeddedSupport ψ A d.support E ∧
      ∀ E' : Finset Square, HmsosEmbeddedSupport ψ A d.support E' → E' = E

/-- Exact finite-volume interpretation of a common marked list. The
planar branch is the full sheet pullback of the actual list. The
periodic branch is used precisely when no unique embedded observation
sheet exists, and decodes to the full original period-labelled list. -/
def HmsosCommonObservationFaithful {n Θ₁ Θ₂ : ℕ+}
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (A : Finset HexVertex) : HmsosCommonMarkedList → Prop
  | .inl L => ∃ S : Finset Square, HmsosObservationSheet ψ σ A S ∧
      L = Quotient.mk _ (hmsosEmbeddedPeriodicList ψ σ
        (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) S)
  | .inr L => (¬ ∃ S : Finset Square, HmsosObservationSheet ψ σ A S) ∧
      hmsosPeriodicCommonListDecode L =
        ⟨n, Θ₁, Θ₂, hmsosDefectList ψ
          (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) σ⟩

/-- The actual reference of the chosen common-lift orbit representative. -/
def hmsosOrbitReference {n Θ₁ Θ₂ : ℕ+} (q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂) :
    PeriodicFootprintReference n Θ₁ Θ₂ := physicalHmsosReferenceOfHeight q.out

/-- The actual quotient fiber state of a complete physical diagonal orbit,
using its chosen common lift. The quotient removes the common-lift
ambiguity in the resulting marked list. -/
def hmsosOrbitFiberState {n Θ₁ Θ₂ : ℕ+} (q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂) :
    QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂)
      (hmsosOrbitReference q).quotientHeight :=
  (physicalHmsosReferenceFiber_toQuotient (hmsosOrbitReference q)
    ⟨q.out, rfl⟩).val

/-- A source-faithful complete observation system on every finite-volume
physical orbit. This is a property of total maps, with no missing-data
branch and no omission of large or noncontractible defects. -/
def HmsosCommonObservationSystemFaithful
    (observe : ∀ n Θ₁ Θ₂ : ℕ+, PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration) :
    Prop :=
  ∀ n Θ₁ Θ₂ : ℕ+, ∀ q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂, ∀ A : Finset HexVertex,
    @HmsosCommonObservationFaithful n Θ₁ Θ₂ (@hmsosOrbitReference n Θ₁ Θ₂ q)
      (@hmsosOrbitFiberState n Θ₁ Θ₂ q) A (observe n Θ₁ Θ₂ q A)

/-- The inverse triangle relabeling to `hmsosSortHex`. -/
def hmsosUnsortHex (v : HexVertex) : HexVertex :=
  ((v.1.2 - v.1.1 - if v.2 then 1 else 0, -v.1.1 - 1), v.2)

/-- A common decorated sample is the actual finite-defect observation of
a planar reference and a possibly infinite compatible defect family. -/
def HmsosValidPlanarDiagonalData (ω : HmsosCommonDiagonalData) : Prop :=
  ∃ (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ),
    ω.1 = (fun e => decide ((hmsosUnsortHex e.1, hmsosUnsortHex e.2) ∈ φ.tiling)) ∧
      ∀ A, ω.2 A = hmsosCommonPlanarObservation φ σ A

/-- Spatial translation in the sorting coordinates of finite marks. -/
def hmsosPlanarMarkSpatialShift (p : HexCoord) (d : HmsosPlanarDefectMark) :
    HmsosPlanarDefectMark :=
  (d.1.image (fun x => x - p), d.2.image (fun c => c - (p.1, p.2, 0)))

/-- Geometric translation relation on common planar classes. The
existential representative removes only a common diagonal lift, not the
relative positions of distinct marks. -/
def HmsosCommonListSpatialShift (p : HexCoord) (L M : HmsosCommonMarkedList) : Prop :=
  ∃ F : Finset HmsosPlanarDefectMark,
    L = .inl (Quotient.mk _ F) ∧
      M = .inl (Quotient.mk _ (F.image (hmsosPlanarMarkSpatialShift p)))

/-- Translation of the entire reference/list configuration. Original
diagonal translation z corresponds to sorting-plane translation
`(z₂−z₁,−z₁)` under the proved plaquette permutation. -/
def HmsosCommonDiagonalShift (z : HexCoord) (ω η : HmsosCommonDiagonalData) : Prop :=
  (∀ e, η.1 e = ω.1 (translateHex z e.1, translateHex z e.2)) ∧
    ∀ A, HmsosCommonListSpatialShift (z.2 - z.1, -z.1)
      (ω.2 (A.image (translateHex (z.2 - z.1, -z.1)))) (η.2 A)

/-- Stationarity and mixing of the decorated window laws. The
translation maps are supplied with their geometric a.e. identification;
they cannot be arbitrary measure-preserving maps on the carrier. -/
def HmsosStationaryMixingDiagonalLaw (Q : ProbabilityMeasure HmsosCommonDiagonalData) : Prop :=
  (∀ᵐ ω ∂(Q : Measure HmsosCommonDiagonalData), ∀ A, ∃ L, ω.2 A = .inl L) ∧
  ∃ shift : HexCoord → HmsosCommonDiagonalData → HmsosCommonDiagonalData,
    (∀ z, ∀ᵐ ω ∂(Q : Measure _), HmsosCommonDiagonalShift z ω (shift z ω)) ∧
    (∀ z, MeasurePreserving (shift z) (Q : Measure _) (Q : Measure _)) ∧
    ∀ E F : Set HmsosCommonDiagonalData, MeasurableSet E → MeasurableSet F →
      Tendsto (fun z : HexCoord => (Q : Measure _).real (E ∩ shift z ⁻¹' F)) cofinite
        (𝓝 ((Q : Measure _).real E * (Q : Measure _).real F))

/-- Complete decorated local convergence, including horizontal-face
conditioning, for every admissible approximating winding sequence. -/
def HmsosCommonDiagonalConverges (β θ₁ θ₂ : ℝ)
    (observe : ∀ n Θ₁ Θ₂ : ℕ+, PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
    (Q : ProbabilityMeasure HmsosCommonDiagonalData) : Prop :=
  0 < (Q : Measure _).real (physicalPalmCylinder HmsosCommonDecoration) ∧
  ∀ hβ : 0 < β, ∀ n Θ₁ Θ₂ : ℕ → ℕ+, HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂ →
    Tendsto (fun k => physicalPalmDiagonalLaw β hβ (observe (n k) (Θ₁ k) (Θ₂ k)))
      atTop (𝓝 Q) ∧
    Tendsto (fun k => conditionProbabilityMeasure
      (physicalPalmDiagonalLaw β hβ (observe (n k) (Θ₁ k) (Θ₂ k)))
      (physicalPalmCylinder HmsosCommonDecoration)) atTop
      (𝓝 (conditionProbabilityMeasure Q (physicalPalmCylinder HmsosCommonDecoration)))

/-- Statement: `cor:history-joint-diagonal#joint-diagonal-limit`,
§6.3.1 [`sec:hmsos-reconstruction`]. Total faithful finite-volume maps
and the unique stationary mixing planar law are conclusions. The same
law works for every approximating winding sequence, and conditioning
on the actual positive-probability horizontal-face event converges.
Displacement tightness and moments are the separate limiting-moments
statement, not substitutes for this joint law.
-/
def HmsosJointDiagonalLimitStatement : Prop :=
  ∀ θ₁ θ₂ : ℝ, 0 < θ₁ → 0 < θ₂ →
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∃ observe : ∀ n Θ₁ Θ₂ : ℕ+,
          PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration,
        HmsosCommonObservationSystemFaithful observe ∧
        ∃! Q : ProbabilityMeasure HmsosCommonDiagonalData,
          HmsosStationaryMixingDiagonalLaw Q ∧
            HmsosCommonDiagonalConverges β θ₁ θ₂ observe Q

end
end TiltedIsing.Impl.Transfer
end

/-!
## Statement — HmsosJointDiagonalLimitStatement

The complete-list
carrier has the discrete topology `⊥`, with `DiscreteTopology` proved
above. The topology `⊤` is indiscrete in Mathlib and
does not express convergence of exact complete-list cylinders.

Lean statement, verbatim:

```lean
def HmsosJointDiagonalLimitStatement: Prop :=
 ∀ θ₁ θ₂ : ℝ, 0 < θ₁ → 0 < θ₂ →
 ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
 ∃ observe: ∀ n Θ₁ Θ₂ : ℕ+,
 PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration,
 HmsosCommonObservationSystemFaithful observe ∧
 ∃! Q: ProbabilityMeasure HmsosCommonDiagonalData,
 HmsosStationaryMixingDiagonalLaw Q ∧
 HmsosCommonDiagonalConverges β θ₁ θ₂ observe Q
```

* §6.3.1 [`sec:hmsos-reconstruction`], every positive limiting physical slope and large β: the outer slope quantifiers, their positivity, one existential positive threshold, and every β beyond it.
* §6.3.1 [`sec:hmsos-reconstruction`], the common countable observation objects: `HmsosCommonMarkedList` has a planar common-lift quotient and a full period-labelled branch. `observe` is a total map on every actual complete diagonal orbit and every finite triangle window.
* Fidelity of the source objects is a conclusion: `HmsosCommonObservationSystemFaithful observe`. The embedded branch is the complete sheet pullback with a unique anchored component lift. The other branch decodes to the exact full list with all periods; it is required when no unique embedded sheet exists. No truncated or finite-volume moment hypothesis is added.
* §6.3.1 [`sec:hmsos-reconstruction`], existence and uniqueness of the stationary mixing joint planar limit: `∃! Q` and `HmsosStationaryMixingDiagonalLaw Q`. Every window has a planar list almost surely. The geometric shift transports the reference and every complete list. The proper lift and realization of compatible marks belong to the physical decoding step (the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]).
* Independence of approximating windings: the same Q and observation system precede all sequences in `HmsosCommonDiagonalConverges`; `HmsosWindingsConverge` is the exact volume/slopes regime.
* Actual complete-fiber laws, not auxiliary arbitrary approximants: the sequence is `physicalPalmDiagonalLaw β hβ (observe ...)` with its actual Boltzmann weights.
* §6.3.1 [`sec:hmsos-reconstruction`], horizontal-face conditioning: positive mass of `physicalPalmCylinder`, and convergence of the actual normalized restrictions to the restriction of Q.
* The representation and translation maps are bound total functions with explicit correctness conclusions, not premise parameters or undefined placeholders. Their existence is part of the conclusion of this exact statement.
-/

/-!
## Stationary mixing clause

```lean
def HmsosStationaryMixingDiagonalLaw (Q : ProbabilityMeasure HmsosCommonDiagonalData) : Prop :=
  (∀ᵐ ω ∂(Q : Measure HmsosCommonDiagonalData), ∀ A, ∃ L, ω.2 A = .inl L) ∧
  ∃ shift : HexCoord → HmsosCommonDiagonalData → HmsosCommonDiagonalData,
    (∀ z, ∀ᵐ ω ∂(Q : Measure _), HmsosCommonDiagonalShift z ω (shift z ω)) ∧
    (∀ z, MeasurePreserving (shift z) (Q : Measure _) (Q : Measure _)) ∧
    ∀ E F : Set HmsosCommonDiagonalData, MeasurableSet E → MeasurableSet F →
      Tendsto (fun z : HexCoord => (Q : Measure _).real (E ∩ shift z ⁻¹' F)) cofinite
        (𝓝 ((Q : Measure _).real E * (Q : Measure _).real F))
```

* §6.3.1 [`sec:hmsos-reconstruction`]: `shift` retains geometric translation, measure
  preservation and mixing of the reference and local lists.
* Planar support is the explicit window-branch predicate. The proper
  reference lift and compatibility of representatives are handled
  in the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`].
-/
