-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedCompleteLaw
public import TiltedIsing.Impl.Interface.ImageWeight
public import TiltedIsing.Impl.Sos.ConditionalLocalityImageReference
public import TiltedIsing.Impl.Sos.ConditionalLocalityWitnessAlternative
public import TiltedIsing.Impl.Sos.ConditionalLocalityBallGeometry

/-! # Statement: conditional locality of the perturbed interface histories

Proposition 6.21 [`prop:interface-perturbed-conditional-locality`], with
`eq:interface-perturbed-conditional-locality` (Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]) and
eq. (6.29) [`eq:sos-annealed-locality`] (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]), and the witness tail
eq. (6.15) [`eq:history-witness-tail`]. The six-class witness family `W_n^U` and the geometric enlargement of low-cost components by their witnesses are produced
on the RG side; they are parameters here (`Wfam`, `enlarge`), with exactly the roles described in
the statements. The two laws are normalized measures `Z^{-1} • Σ weight • dirac`, so
finiteness of the normalizer is part of the conclusion and not a premise.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Transfer
open scoped Classical ENNReal
noncomputable section

/-- The oriented faces of the tilted torus. -/
abbrev InterfaceFaceOf (n Θ₁ Θ₂ : ℕ+) := QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)

/-- The monotone periodic reference surface of a physical torus tiling (the volume-selected
image reference of the physical rooting). -/
abbrev interfaceReferenceSurface {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    PeriodicTorusSurface n Θ₁ Θ₂ := sosPhysicalImageReference M

/-- The isolated base components (atoms) over the reference of a physical tiling. -/
abbrev InterfaceAtomOf {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :=
  @InterfaceProposedGroupHistory n Θ₁ Θ₂ (interfaceReferenceSurface M)
    (sosPhysicalImageReference_monotone M)

/-- Complete histories over the reference of a physical tiling. -/
abbrev InterfaceHistoryOf {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :=
  CompleteInterfaceHistory n Θ₁ Θ₂ (interfaceReferenceSurface M)
    (sosPhysicalImageReference_monotone M)

/-- An observation: the visible complete geometric groups, each a finite family of finite families
of atoms (a group is a family of expanded components, each a family of base atoms). -/
abbrev InterfaceObservationOf {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :=
  Finset (Finset (Finset (InterfaceAtomOf M)))

/-! Discrete (power-set) measurable structures on the countable carriers of the interface laws: the instances are `scoped`, so that they are active only after
`open scoped TiltedIsing.Impl.Interface.InterfaceDiscreteMeasurable`. -/

namespace InterfaceDiscreteMeasurable

scoped instance {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    MeasurableSpace (InterfaceObservationOf M) := ⊤

scoped instance {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    MeasurableSpace (InterfaceHistoryOf M) := ⊤

scoped instance {n Θ₁ Θ₂ : ℕ+} : MeasurableSpace (RootingVolumeTorusTiling n Θ₁ Θ₂) := ⊤

end InterfaceDiscreteMeasurable

open scoped InterfaceDiscreteMeasurable

/-- The geometric enlargement of the source (low-cost components enlarged by their six-class
witness), for a reference of a physical tiling at inverse temperature `β`. It is produced by the
RG-side witness construction and is a parameter of the statement. -/
abbrev InterfaceEnlargement :=
  ∀ (_β : ℝ) {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂),
    Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂)

/-- The witness family `W_n^U` as sets of edges of the diagonal torus (same carrier as
`sosMarkedInput_sixClassFamily_node`). It is produced by the proof of Theorem 4.7 [`thm:history-rg-input`]. -/
abbrev InterfaceWitnessFamily :=
  ∀ (_β : ℝ) (n Θ₁ Θ₂ : ℕ+), Set (Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))))

/-- `B_x^U(s)`: the tiling contains a member of the witness family through `x` with at least `s`
lozenges (in the form of `sosReferenceWitnessEvent`). -/
def interfaceWitnessEvent (Wfam : InterfaceWitnessFamily) (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
    (edges : Set (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) : Prop :=
  ∃ W ∈ Wfam β n Θ₁ Θ₂, (∃ e ∈ W, x ∈ e) ∧ s ≤ W.card ∧ (W : Set _) ⊆ edges

/-- The indicator of a proposition. -/
def interfaceIndicator (p : Prop) : ℝ := if p then 1 else 0

/-- The reference error term `Σ_{x∈A} 1_{B_x^U(⌈c R r⌉)}` of Proposition 6.21 [`prop:interface-perturbed-conditional-locality`], on the tiling `M`. -/
def interfaceLocalityReferenceError (Wfam : InterfaceWitnessFamily) (cw β : ℝ)
    {n Θ₁ Θ₂ : ℕ+} (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) (r : ℝ)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) : ℝ :=
  ∑ x ∈ A, interfaceIndicator
    (interfaceWitnessEvent Wfam β n Θ₁ Θ₂ x ⌈cw * historyRadius β * r⌉₊
      (sosPhysicalReferenceEdgeSet (interfaceReferenceSurface M)))

/-- The perturbed image weight of a physical tiling (eq. (4.5) [`eq:interface-image-weight`]). -/
def interfaceImageMass {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂) : ℝ≥0∞ :=
  interfaceImageWeight U β hn M.1 M.2

/-- The image law `ν^U_{β,Γ}` on physical tilings, as a normalized measure. -/
def interfaceImageMeasure {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) : Measure (RootingVolumeTorusTiling n Θ₁ Θ₂) :=
  (∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂, interfaceImageMass U β hn M)⁻¹ •
    Measure.sum fun M => interfaceImageMass U β hn M • Measure.dirac M

/-- The probability of `B_x^U(s)` under the image law. -/
def interfaceInteractingWitnessProbability {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (Wfam : InterfaceWitnessFamily) (β : ℝ) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ) : ℝ :=
  (interfaceImageMeasure U β hn
    {M | interfaceWitnessEvent Wfam β n Θ₁ Θ₂ x s
      (sosPhysicalReferenceEdgeSet (interfaceReferenceSurface M))}).toReal

/-- eq. (6.15) [`eq:history-witness-tail`]: uniformly over large tori
in a compact slope range, `ν^U_{β,Γ}(B_x^U(s)) ≤ C e^{-c max(s,B)}`. Output of the RG side, not
proved here. -/
def InterfaceInteractingWitnessTailStatement (Wfam : InterfaceWitnessFamily) : Prop :=
  ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
    ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧
      ∀ β : ℝ, β₀ ≤ β → ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n : ℕ) →
      ((Θ₁ : ℝ) / (n : ℝ), (Θ₂ : ℝ) / (n : ℝ)) ∈ K →
      ∀ (hn : 3 ≤ (n : ℕ)) (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ), 1 ≤ s →
        interfaceInteractingWitnessProbability U Wfam β hn x s ≤
          C * Real.exp (-c * max (s : ℝ) (historyBudget β))

section Laws

variable {n Θ₁ Θ₂ : ℕ+}

/-- The window law of the complete geometric groups visible from an observation set: the
restricted kernel `K^U_{A,r}` of `eq:interface-perturbed-restricted-kernel` (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]) as a
normalized measure on observations. The window is `W`, the retained labels are `keep`. -/
def interfaceWindowMeasure {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M.1) → Prop)
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (W : Finset (InterfaceFaceOf n Θ₁ Θ₂)) (visible : Finset (InterfaceFaceOf n Θ₁ Θ₂) → Prop) :
    Measure (InterfaceObservationOf M) :=
  (∑' S : InterfacePerturbedWindowHistories (φ := interfaceReferenceSurface M)
      (hφ := sosPhysicalImageReference_monotone M) enl W,
      interfacePerturbedWindowWeight U β hn M.1 M.2 keep enl W S)⁻¹ •
    Measure.sum fun S => interfacePerturbedWindowWeight U β hn M.1 M.2 keep enl W S •
      Measure.dirac (interfacePerturbedWindowObservation enl visible S)

/-- The restricted kernel `K^U_{A,r}(φ_M)`: window `W = B(o, r)` of the diagonal tiling, contact
labels retained exactly when their closure lies in the window (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
def interfaceRestrictedMeasure {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (o : FlatDiagonalTorus n Θ₁ Θ₂) (r : ℝ)
    (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :
    Measure (InterfaceObservationOf M) :=
  interfaceWindowMeasure U β hn M
    (interfacePerturbedRetainClosedContactInWindow U hn M.1 M.2
      (interfaceReferenceSurface M) (sosTriangleBall n Θ₁ Θ₂ o r))
    enl (interfacePerturbedWindowFaces (interfaceReferenceSurface M) (sosTriangleBall n Θ₁ Θ₂ o r))
    (interfacePerturbedWindowVisible A)

/-- The complete conditional history law over all complete histories (every label retained), as a
normalized measure on histories. Weights `exp(-β E(X) + U(I_X) - U(φ))`. -/
def interfaceCompleteHistoryMeasure {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂) : Measure (InterfaceHistoryOf M) :=
  (∑' X : InterfaceHistoryOf M,
      interfacePerturbedCompleteHistoryWeight U β hn M.1 M.2 (fun _ => True) X)⁻¹ •
    Measure.sum fun X => interfacePerturbedCompleteHistoryWeight U β hn M.1 M.2 (fun _ => True) X •
      Measure.dirac X

/-- The law of the complete geometric groups visible from `A` under the complete conditional
history law, `L(R_A | φ)` of Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]. -/
def interfaceCompleteMeasure {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :
    Measure (InterfaceObservationOf M) :=
  (∑' X : InterfaceHistoryOf M,
      interfacePerturbedCompleteHistoryWeight U β hn M.1 M.2 (fun _ => True) X)⁻¹ •
    Measure.sum fun X => interfacePerturbedCompleteHistoryWeight U β hn M.1 M.2 (fun _ => True) X •
      Measure.dirac (interfacePerturbedCompleteObservation enl (interfacePerturbedWindowVisible A) X)

/-- Event total variation as a supremum over events, in `[0, ∞]`. -/
def interfaceEventTV {O : Type*} [MeasurableSpace O] (μ ν : Measure O) : ℝ≥0∞ :=
  ⨆ E : Set O, ENNReal.ofReal |μ.real E - ν.real E|

/-- Covariance of two bounded observables of the groups seen from `A` and `A'` under the complete
conditional history law. -/
def interfaceCompleteCovariance {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (A A' : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (F G : InterfaceObservationOf M → ℝ) : ℝ :=
  let π := interfaceCompleteHistoryMeasure U β hn M
  let f (X : InterfaceHistoryOf M) :=
    F (interfacePerturbedCompleteObservation enl (interfacePerturbedWindowVisible A) X)
  let g (X : InterfaceHistoryOf M) :=
    G (interfacePerturbedCompleteObservation enl (interfacePerturbedWindowVisible A') X)
  (∫ X, f X * g X ∂π) - (∫ X, f X ∂π) * (∫ X, g X ∂π)

/-- Mean of a real function of the tiling under the image law. -/
def interfaceImageExpectationENN {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    (hn : 3 ≤ (n : ℕ)) (f : RootingVolumeTorusTiling n Θ₁ Θ₂ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ M, f M ∂(interfaceImageMeasure U β hn)

end Laws

/-- Proposition 6.21 [`prop:interface-perturbed-conditional-locality`].

For every admissible perturbation `U` and compact positive slope range `K`: constants
`C, c, cw, c_*, β₀ > 0`; for `β ≥ β₀` a threshold `n₀`; for large tori with slopes in `K`, radii
`r ≤ c_* n` and finite `A`:
(1) the event total variation between `L(R_A | φ_M)` and `K^U_{A,r}(φ_M)` is at most
    `C|A|e^{-cβ^{3/10} r} + C Σ_{x∈A} 1_{B_x^U(cw R r)}` for observation sets `A ⊆ B(o, r/2)`;
(2) the covariance of bounded observables on sets at flat distance `≥ r` obeys the same bound times
    the product of the sup norms;
(3), (4) the image-law averages of (1) and (2) are at most `C|A|(e^{-cβ^{3/10}r}+e^{-cRr})` (times
    the sup norms in (4)). The averaged clauses are consequences of the witness tail
    eq. (6.15) [`eq:history-witness-tail`] and are not extra premises: the statement
    asserts them for the image law outright. -/
def InterfacePerturbedConditionalLocalityStatement
    (Wfam : InterfaceWitnessFamily) (enlarge : InterfaceEnlargement) : Prop :=
  ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
    ∃ C c cw cstar β₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < cw ∧ 0 < cstar ∧ 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n : ℕ) →
        ((Θ₁ : ℝ) / (n : ℝ), (Θ₂ : ℝ) / (n : ℝ)) ∈ K →
        ∀ (hn : 3 ≤ (n : ℕ)) (r : ℕ), (r : ℝ) ≤ cstar * (n : ℝ) →
        ∀ (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
          (∀ (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (o : FlatDiagonalTorus n Θ₁ Θ₂),
            A ⊆ sosTriangleBall n Θ₁ Θ₂ o ((r : ℝ) / 2) →
            interfaceEventTV (interfaceCompleteMeasure U β hn M (enlarge β M) A)
                (interfaceRestrictedMeasure U β hn M (enlarge β M) o r A) ≤
              ENNReal.ofReal (C * A.card * Real.exp (-c * Real.rpow β (3 / 10) * r) +
                C * interfaceLocalityReferenceError Wfam cw β A r M)) ∧
          (∀ (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
            (A' : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
            SosTriangleSetsSeparated A A' r →
            ∀ (F G : InterfaceObservationOf M → ℝ) (u v : ℝ), 0 ≤ u → 0 ≤ v →
            (∀ S, |F S| ≤ u) → (∀ S, |G S| ≤ v) →
            |interfaceCompleteCovariance U β hn M (enlarge β M) A A' F G| ≤
              (C * A.card * Real.exp (-c * Real.rpow β (3 / 10) * r) +
                C * interfaceLocalityReferenceError Wfam cw β A r M) * u * v) ∧
          (∀ (o : FlatDiagonalTorus n Θ₁ Θ₂),
            A ⊆ sosTriangleBall n Θ₁ Θ₂ o ((r : ℝ) / 2) →
            interfaceImageExpectationENN U β hn (fun M =>
              interfaceEventTV (interfaceCompleteMeasure U β hn M (enlarge β M) A)
                (interfaceRestrictedMeasure U β hn M (enlarge β M) o r A)) ≤
              ENNReal.ofReal (C * A.card * (Real.exp (-c * Real.rpow β (3 / 10) * r) +
                Real.exp (-c * historyRadius β * r)))) ∧
          (∀ (A' : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
            SosTriangleSetsSeparated A A' r →
            ∀ (F G : ∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂, InterfaceObservationOf M → ℝ)
              (u v : ℝ), 0 ≤ u → 0 ≤ v →
            (∀ M S, |F M S| ≤ u) → (∀ M S, |G M S| ≤ v) →
            interfaceImageExpectationENN U β hn (fun M =>
              ENNReal.ofReal |interfaceCompleteCovariance U β hn M (enlarge β M) A A'
                (F M) (G M)|) ≤
              ENNReal.ofReal (C * A.card * (Real.exp (-c * Real.rpow β (3 / 10) * r) +
                Real.exp (-c * historyRadius β * r)) * u * v))

end
end TiltedIsing.Impl.Interface

/-!
## Statement — `InterfacePerturbedConditionalLocalityStatement`

Source: Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]; TV display
`eq:interface-perturbed-conditional-locality` Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]; covariance sentence Proposition 6.21 [`prop:interface-perturbed-conditional-locality`];
annealed display eq. (6.29) [`eq:sos-annealed-locality`] §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. Witness tail
`InterfaceInteractingWitnessTailStatement`: eq. (6.15) [`eq:history-witness-tail`],
 (statement only; it is the RG-side input of `..._of_witnessTail`).

Parameters (not quantified inside, because the source fixes them before the proposition):
* `Wfam: InterfaceWitnessFamily`: the family `W_n^U` of §4 [`sec:model-grassmann`] (six-class patterns of size at
 least `B`, constants increased for the geometric fat groups, the positive-completion fat
 coefficients and unions of two families), as sets of torus edges. Properties the source uses and
 that must hold of the instance: (a) members have size at least `historyBudget β` and the
 six-class representation; (b) a connected union of enlarged patterns joining `A` to the
 complement of `B(o, r)` with diameter at least `r/2` and low cost belongs to `Wfam` with size at
 least `c R r` (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]); (c) eq. (6.15) [`eq:history-witness-tail`].
 Those are used in the PROOF, not in this statement.
* `enlarge: InterfaceEnlargement`: the geometric enlargement of low-cost expanded components by
 their six-class witness (§4 [`sec:model-grassmann`]); it only enters through the regrouping that defines the
 observed groups.
Statement structure and quantifier order: `U` (abstract admissible perturbation) and compact
positive slope range `K` first; then constants `C, c, cw, c_*, β₀` (the constants of Proposition 6.21 [`prop:interface-perturbed-conditional-locality`], the
witness constant `c` of `B_x^U(cRr)` called `cw`, and the range `r ≤ c_* n`); then `β ≥ β₀`; then `n₀`
(after `β`); then `n ≥ n₀` with slopes in `K`, `3 ≤ n`, `r ≤ c_* n`, finite `A`.
* Conjunct 1 (TV): for every tiling `M` of the physical sector and ball center `o` with `A ⊆ B(o, r/2)`,
 the event total variation between `interfaceCompleteMeasure` (`L(R_A | φ_M)`, all histories, all
 labels) and `interfaceRestrictedMeasure` (`K^U_{A,r}(φ_M)`, window `B(o,r)`, labels retained when
 their closure lies in the window) is at most `C|A|e^{-cβ^{3/10}r} + C Σ_{x∈A} 1_{B_x^U(⌈cw R r⌉)}`.
 `φ_M = sosPhysicalImageReference M` (monotone by `sosPhysicalImageReference_monotone`).
* Conjunct 2 (covariance): sets at flat distance `≥ r` (`SosTriangleSetsSeparated`); `F, G` bounded
 by `u, v` on observations; bound is the same error times `u v` (Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]).
* Conjuncts 3, 4 (annealed): the image-law average (`interfaceImageMeasure`, normalized
 `interfaceImageWeight`) of the TV and of the covariance magnitude is at most
 `C|A|(e^{-cβ^{3/10}r} + e^{-c R r})` (resp. times `u v`); `R = historyRadius β`.
Finiteness: both laws are normalized measures `Z⁻¹ • Σ weight • dirac`. If `Z = ∞` the measure is zero
and the TV clause fails, so finiteness of the complete and restricted normalizers is part of the
conclusion. No `hfinite` and no `enlarge ⊆ patch` premise.
Reading choices: (i) event total variation (supremum over events; the factor 2 relative to
`jointLimitTV` is `jointLimitTV_toMeasure_le_two_mul`); (ii) distance is the flat torus distance as
in the SOS statement; (iii) the annealed constants are the same `C, c` as the quenched ones;
(iv) in conjunct 4 the observables `F M, G M` are indexed by `M` because the atom carrier depends on
the reference.
-/
