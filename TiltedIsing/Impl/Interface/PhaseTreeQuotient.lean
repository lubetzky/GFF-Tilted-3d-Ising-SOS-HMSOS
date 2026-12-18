-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.PhaseTreeLattice
public import TiltedIsing.Impl.Interface.QuotientCrossingCarrier
import Mathlib.Tactic

/-!
# Phase components on the matching-period quotient

This module descends the lifted auxiliary configuration to `ℤ³/Γ_M` and identifies its spin
components by their two end colors.  The no-bubble theorem on the lift supplies connectivity of
each color class and of the disagreement-face class (the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris

private theorem auxiliaryBool_other_eq_not {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

/-- Cubes in the auxiliary cylinder `ℤ³/Γ_M` of §3.3.5 [`sec:interface-perturbations`]. -/
abbrev AuxiliaryCubeQuotient {L : AddSubgroup HexCoord}
    {M : PeriodicHoneycombMatching L} := Cube ⧸ matchingPeriodLattice M

private theorem auxiliarySpin_eq_of_quotientCube_eq {L : AddSubgroup HexCoord}
    {M : PeriodicHoneycombMatching L} (C : AuxiliaryCoverConfig M)
    {a b : Cube}
    (h : (QuotientAddGroup.mk a : AuxiliaryCubeQuotient (M := M)) =
      QuotientAddGroup.mk b) : C.spin a = C.spin b := by
  have hmem : a - b ∈ matchingPeriodLattice M :=
    QuotientAddGroup.eq_iff_sub_mem.mp h
  obtain ⟨t, ht⟩ := hmem
  have hab : a = b + matchingPeriodHom M t := by
    rw [ht]
    abel
  rw [hab]
  exact C.periodic t b

/-- The periodic auxiliary spin as a Boolean function on `ℤ³/Γ_M`. -/
noncomputable def auxiliaryQuotientSpin {L : AddSubgroup HexCoord}
    {M : PeriodicHoneycombMatching L} (C : AuxiliaryCoverConfig M)
    (q : AuxiliaryCubeQuotient (M := M)) : Bool :=
  C.spin (QuotientAddGroup.mk_surjective q).choose

/-- Quotient spin agrees with every lift of its cube. -/
theorem auxiliaryQuotientSpin_mk {L : AddSubgroup HexCoord}
    {M : PeriodicHoneycombMatching L} (C : AuxiliaryCoverConfig M) (c : Cube) :
    auxiliaryQuotientSpin C (QuotientAddGroup.mk c) = C.spin c := by
  unfold auxiliaryQuotientSpin
  apply auxiliarySpin_eq_of_quotientCube_eq C
  exact (QuotientAddGroup.mk_surjective (QuotientAddGroup.mk c)).choose_spec.trans rfl

/-- The quotient spin-component relation.  The lifted no-bubble theorem proves that equality of
spin is exactly connectivity in the cover, so this is the component relation induced on the
auxiliary cylinder. -/
def AuxiliaryQuotientSameSpinComponent {L : AddSubgroup HexCoord}
    {M : PeriodicHoneycombMatching L} (C : AuxiliaryCoverConfig M)
    (q r : AuxiliaryCubeQuotient (M := M)) : Prop :=
  auxiliaryQuotientSpin C q = auxiliaryQuotientSpin C r

/-- A quotient face retains its normal and the cube class based at its lower endpoint. -/
abbrev AuxiliaryQuotientFace {L : AddSubgroup HexCoord}
    {M : PeriodicHoneycombMatching L} := Fin 3 × AuxiliaryCubeQuotient (M := M)

/-- The quotient image of an actual lifted plaquette face. -/
def auxiliaryQuotientFaceOfBond {L : AddSubgroup HexCoord}
    {M : PeriodicHoneycombMatching L} (b : Bond) :
    AuxiliaryQuotientFace (M := M) := (b.2, QuotientAddGroup.mk b.1)

/-- Two active quotient faces belong to the same face component when their covering lifts belong
to one plaquette component. -/
def AuxiliaryQuotientSamePlaquetteComponent {L : AddSubgroup HexCoord}
    {M : PeriodicHoneycombMatching L} (C : AuxiliaryCoverConfig M)
    (p q : AuxiliaryQuotientFace (M := M)) : Prop :=
  ∃ b b' : Bond, auxiliaryQuotientFaceOfBond b = p ∧
    auxiliaryQuotientFaceOfBond b' = q ∧ PlaneSamePlaquetteComponent C.spin b b'

private theorem planeSameSpinComponent_spin_eq (σ : Cube → Bool) {c d : Cube}
    (h : PlaneSameSpinComponent σ c d) : σ c = σ d := by
  induction h with
  | refl => rfl
  | @tail a b p hab ih => exact ih.trans hab.1

/-- The quotient component relation is exactly connectivity of lifted same-spin cubes. -/
theorem auxiliaryQuotientSameSpinComponent_iff_liftedConnected {L : AddSubgroup HexCoord}
    {M : PeriodicHoneycombMatching L} (C : AuxiliaryCoverConfig M)
    (q r : AuxiliaryCubeQuotient (M := M)) :
    AuxiliaryQuotientSameSpinComponent C q r ↔
      ∃ c d : Cube, QuotientAddGroup.mk c = q ∧ QuotientAddGroup.mk d = r ∧
        PlaneSameSpinComponent C.spin c d := by
  constructor
  · intro hqr
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨d, rfl⟩ := QuotientAddGroup.mk_surjective r
    have hspin : C.spin c = C.spin d := by
      calc
        C.spin c = auxiliaryQuotientSpin C (QuotientAddGroup.mk c) :=
          (auxiliaryQuotientSpin_mk C c).symm
        _ = auxiliaryQuotientSpin C (QuotientAddGroup.mk d) := hqr
        _ = C.spin d := auxiliaryQuotientSpin_mk C d
    exact ⟨c, d, rfl, rfl,
      planeNoBubble_sameSpinComponent C.spin (auxiliaryCoverConfig_noBubble C) hspin⟩
  · rintro ⟨c, d, rfl, rfl, hcd⟩
    calc
      auxiliaryQuotientSpin C (QuotientAddGroup.mk c) = C.spin c :=
        auxiliaryQuotientSpin_mk C c
      _ = C.spin d := planeSameSpinComponent_spin_eq C.spin hcd
      _ = auxiliaryQuotientSpin C (QuotientAddGroup.mk d) :=
        (auxiliaryQuotientSpin_mk C d).symm

/-- Every pair of active quotient faces belongs to one quotient plaquette component. -/
theorem auxiliaryQuotientFaces_sameComponent {L : AddSubgroup HexCoord}
    {M : PeriodicHoneycombMatching L} (C : AuxiliaryCoverConfig M)
    {b b' : Bond}
    (hb : C.spin b.1 ≠ C.spin (b.1 + TiltedIsing.unitVec b.2))
    (hb' : C.spin b'.1 ≠ C.spin (b'.1 + TiltedIsing.unitVec b'.2)) :
    AuxiliaryQuotientSamePlaquetteComponent C
      (auxiliaryQuotientFaceOfBond b) (auxiliaryQuotientFaceOfBond b') := by
  exact ⟨b, b', rfl, rfl,
    auxiliaryPhaseTree_noBubble_connected C.spin (auxiliaryCoverConfig_noBubble C) hb hb'⟩

/-- The setoid of spin components on `ℤ³/Γ_M`. -/
def auxiliaryQuotientSpinSetoid {L : AddSubgroup HexCoord}
    {M : PeriodicHoneycombMatching L} (C : AuxiliaryCoverConfig M) :
    Setoid (AuxiliaryCubeQuotient (M := M)) where
  r := AuxiliaryQuotientSameSpinComponent C
  iseqv := ⟨
    (fun (q : AuxiliaryCubeQuotient (M := M)) => show
      AuxiliaryQuotientSameSpinComponent C q q from rfl),
    (fun {q r : AuxiliaryCubeQuotient (M := M)}
        (h : AuxiliaryQuotientSameSpinComponent C q r) => h.symm),
    (fun {q r s : AuxiliaryCubeQuotient (M := M)}
        (h₁ : AuxiliaryQuotientSameSpinComponent C q r)
        (h₂ : AuxiliaryQuotientSameSpinComponent C r s) => h₁.trans h₂)⟩

/-- Vertices of the phase graph on the auxiliary cylinder. -/
abbrev AuxiliaryQuotientSpinComponents {L : AddSubgroup HexCoord}
    {M : PeriodicHoneycombMatching L} (C : AuxiliaryCoverConfig M) :=
  Quotient (auxiliaryQuotientSpinSetoid C)

/-- Color of a quotient spin component. -/
noncomputable def auxiliaryQuotientComponentColor {L : AddSubgroup HexCoord}
    {M : PeriodicHoneycombMatching L} (C : AuxiliaryCoverConfig M)
    (v : AuxiliaryQuotientSpinComponents C) : Bool :=
  Quotient.lift (auxiliaryQuotientSpin C)
    (fun _ _ h => h) v

/-- The quotient component color is the spin on any chosen lift. -/
theorem auxiliaryQuotientComponentColor_mk {L : AddSubgroup HexCoord}
    {M : PeriodicHoneycombMatching L} (C : AuxiliaryCoverConfig M) (c : Cube) :
    auxiliaryQuotientComponentColor C
      (Quotient.mk _ (QuotientAddGroup.mk c)) = C.spin c := by
  change auxiliaryQuotientSpin C (QuotientAddGroup.mk c) = C.spin c
  exact auxiliaryQuotientSpin_mk C c

/-- The quotient face crossing relation on spin-component vertices. -/
def auxiliaryQuotientPhaseRel {L : AddSubgroup HexCoord}
    {M : PeriodicHoneycombMatching L} (C : AuxiliaryCoverConfig M)
    (v w : AuxiliaryQuotientSpinComponents C) : Prop :=
  ∃ c : Cube, ∃ i : Fin 3,
    C.spin c ≠ C.spin (c + TiltedIsing.unitVec i) ∧
    Quotient.mk _ (QuotientAddGroup.mk c) = v ∧
    Quotient.mk _ (QuotientAddGroup.mk (c + TiltedIsing.unitVec i)) = w

/-- The phase graph on quotient spin components. Its edges are precisely the quotient classes
incident to a disagreement face of the lifted configuration. -/
def auxiliaryQuotientPhaseGraph {L : AddSubgroup HexCoord}
    {M : PeriodicHoneycombMatching L} (C : AuxiliaryCoverConfig M) :
    SimpleGraph (AuxiliaryQuotientSpinComponents C) where
  Adj v w := auxiliaryQuotientPhaseRel C v w ∨ auxiliaryQuotientPhaseRel C w v
  symm := ⟨by
    intro v w h
    change auxiliaryQuotientPhaseRel C v w ∨ auxiliaryQuotientPhaseRel C w v at h
    exact Or.symm h
  ⟩
  loopless := ⟨by
    intro v h
    change auxiliaryQuotientPhaseRel C v v ∨ auxiliaryQuotientPhaseRel C v v at h
    rcases h with h | h
    · rcases h with ⟨c, i, hspin, hleft, hright⟩
      have h₁ : auxiliaryQuotientComponentColor C v = C.spin c := by
        rw [← hleft]
        exact auxiliaryQuotientComponentColor_mk C c
      have h₂ : auxiliaryQuotientComponentColor C v =
          C.spin (c + TiltedIsing.unitVec i) := by
        rw [← hright]
        exact auxiliaryQuotientComponentColor_mk C (c + TiltedIsing.unitVec i)
      exact hspin (h₁.symm.trans h₂)
    · rcases h with ⟨c, i, hspin, hleft, hright⟩
      have h₁ : auxiliaryQuotientComponentColor C v =
          C.spin (c + TiltedIsing.unitVec i) := by
        rw [← hright]
        exact auxiliaryQuotientComponentColor_mk C (c + TiltedIsing.unitVec i)
      have h₂ : auxiliaryQuotientComponentColor C v = C.spin c := by
        rw [← hleft]
        exact auxiliaryQuotientComponentColor_mk C c
      exact hspin.symm (h₁.symm.trans h₂)
  ⟩

/-- Equality of quotient component colors is equality of component vertices. -/
theorem auxiliaryQuotientComponentColor_injective {L : AddSubgroup HexCoord}
    {M : PeriodicHoneycombMatching L} (C : AuxiliaryCoverConfig M) :
    Function.Injective (auxiliaryQuotientComponentColor C) := by
  intro v w h
  induction v using Quotient.inductionOn with
  | h q =>
    induction w using Quotient.inductionOn with
    | h r =>
      change auxiliaryQuotientSpin C q = auxiliaryQuotientSpin C r at h
      apply Quotient.sound
      exact h

/-- The auxiliary quotient has exactly two spin components, one for each diagonal end. -/
theorem auxiliaryQuotientSpinComponents_finite {L : AddSubgroup HexCoord}
    {M : PeriodicHoneycombMatching L} (C : AuxiliaryCoverConfig M) :
    Finite (AuxiliaryQuotientSpinComponents C) := by
  exact Finite.of_injective (auxiliaryQuotientComponentColor C)
    (auxiliaryQuotientComponentColor_injective C)

/-- Every quotient face edge joins the two distinct quotient spin components. -/
theorem auxiliaryQuotientPhaseRel_color {L : AddSubgroup HexCoord}
    {M : PeriodicHoneycombMatching L} (C : AuxiliaryCoverConfig M)
    {v w : AuxiliaryQuotientSpinComponents C}
    (h : auxiliaryQuotientPhaseRel C v w) :
    auxiliaryQuotientComponentColor C v ≠ auxiliaryQuotientComponentColor C w := by
  rcases h with ⟨c, i, hspin, rfl, rfl⟩
  rw [auxiliaryQuotientComponentColor_mk, auxiliaryQuotientComponentColor_mk]
  exact hspin

/-- A quotient face has exactly the two distinct spin components at its endpoints. -/
theorem auxiliaryQuotientFace_meets_two_spinComponents {L : AddSubgroup HexCoord}
    {M : PeriodicHoneycombMatching L} (C : AuxiliaryCoverConfig M) (b : Bond)
    (hb : C.spin b.1 ≠ C.spin (b.1 + TiltedIsing.unitVec b.2)) :
    (auxiliaryQuotientComponentColor C
        (Quotient.mk _ (QuotientAddGroup.mk b.1)) = true ∧
      auxiliaryQuotientComponentColor C
        (Quotient.mk _ (QuotientAddGroup.mk (b.1 + TiltedIsing.unitVec b.2))) = false) ∨
    (auxiliaryQuotientComponentColor C
        (Quotient.mk _ (QuotientAddGroup.mk b.1)) = false ∧
      auxiliaryQuotientComponentColor C
        (Quotient.mk _ (QuotientAddGroup.mk (b.1 + TiltedIsing.unitVec b.2))) = true) := by
  rw [auxiliaryQuotientComponentColor_mk, auxiliaryQuotientComponentColor_mk]
  cases h₁ : C.spin b.1 <;> cases h₂ : C.spin (b.1 + TiltedIsing.unitVec b.2) <;>
    simp_all

/-- A disagreement face exists between the two end phases. -/
private theorem auxiliary_end_disagreement_exists {L : AddSubgroup HexCoord}
    {M : PeriodicHoneycombMatching L} (C : AuxiliaryCoverConfig M) :
    ∃ c : Cube, ∃ i : Fin 3,
      C.spin c ≠ C.spin (c + TiltedIsing.unitVec i) := by
  classical
  obtain ⟨⟨lo, hlo⟩, ⟨hi, hhi⟩⟩ := C.diagonalEnds (0, 0)
  let k₀ := lo - 1
  let k₁ := max hi k₀
  let length : ℕ := Int.toNat (k₁ - k₀)
  have hk₀ : k₀ < lo := by dsimp [k₀]; omega
  have hk₁ : hi ≤ k₁ := by dsimp [k₁]; exact le_max_left _ _
  have hstart : C.spin (diagonalFiberCube (0, 0) k₀) = true := by
    exact hlo k₀ hk₀
  have hfinish : C.spin (diagonalFiberCube (0, 0) (k₀ + length)) = false := by
    have hnonneg : 0 ≤ k₁ - k₀ := by dsimp [k₁, k₀]; omega
    have hlength : (length : ℤ) = k₁ - k₀ := by
      simp [length, Int.toNat_of_nonneg hnonneg]
    have heq : k₀ + (length : ℤ) = k₁ := by omega
    simpa [diagonalFiberCube, matchingCube, heq] using hhi k₁ hk₁
  let states := diagonalFiberTrace C.spin ((0, 0), true) k₀ length
  have hbalance := diagonalFiberTrace_crossingCount C.spin ((0, 0), true) k₀ length
    hstart hfinish
  have hpositive : 0 < positiveCrossingCountFrom true states := by
    rw [hbalance]
    omega
  have hfaces := diagonalFiberTrace_positiveFaceIncidences C.spin
    ((0, 0), true) k₀ length
  have hnonempty : ∃ face,
      face ∈ (diagonalFiberBondStateTrace C.spin ((0, 0), true) k₀ length).filter
        (fun f => f.1 = true ∧ f.2 = false) := by
    have hpos : 0 < ((diagonalFiberBondStateTrace C.spin ((0, 0), true) k₀ length).filter
        (fun f => f.1 = true ∧ f.2 = false)).length := by
      rw [← hfaces]
      have hpos' : 0 < positiveCrossingCountFrom
          (C.spin (diagonalFiberCube ((0, 0), true).1 k₀))
          (diagonalFiberTrace C.spin ((0, 0), true) k₀ length) := by
        simpa [states, hstart] using hpositive
      exact hpos'
    have hnotnil :
        (diagonalFiberBondStateTrace C.spin ((0, 0), true) k₀ length).filter
          (fun f => f.1 = true ∧ f.2 = false) ≠ [] := by
      intro hnil
      rw [hnil] at hpos
      simp at hpos
    obtain ⟨face, tail, hlist⟩ := List.exists_cons_of_ne_nil hnotnil
    exact ⟨face, by rw [hlist]; simp⟩
  obtain ⟨face, hmem⟩ := hnonempty
  have hmem' := List.mem_filter.mp hmem
  obtain ⟨j, hj, hstate⟩ := List.mem_flatMap.mp hmem'.1
  obtain ⟨b, hb, hbstate⟩ := List.mem_map.mp hstate
  have hpair : (C.spin b.1, C.spin (b.1 + TiltedIsing.unitVec b.2)) = face := by
    simpa [diagonalFiberBondStateTrace, diagonalFiberBondStateBlock] using hbstate
  refine ⟨b.1, b.2, ?_⟩
  have hpred := of_decide_eq_true hmem'.2
  have hfirst : C.spin b.1 = true := by
    have hfst := congrArg Prod.fst hpair
    exact hfst.trans hpred.1
  have hsecond : C.spin (b.1 + TiltedIsing.unitVec b.2) = false := by
    have hsnd := congrArg Prod.snd hpair
    exact hsnd.trans hpred.2
  rw [hfirst, hsecond]
  decide

/-- The graph adjacency is exactly inequality of the two end colors. -/
theorem auxiliaryQuotientPhaseGraph_adj_iff {L : AddSubgroup HexCoord}
    {M : PeriodicHoneycombMatching L} (C : AuxiliaryCoverConfig M)
    (v w : AuxiliaryQuotientSpinComponents C) :
    (auxiliaryQuotientPhaseGraph C).Adj v w ↔
      auxiliaryQuotientComponentColor C v ≠ auxiliaryQuotientComponentColor C w := by
  change (auxiliaryQuotientPhaseRel C v w ∨ auxiliaryQuotientPhaseRel C w v) ↔ _
  constructor
  · rintro (h | h)
    · exact auxiliaryQuotientPhaseRel_color C h
    · exact (auxiliaryQuotientPhaseRel_color C h).symm
  · intro hcolor
    obtain ⟨c, i, hc⟩ := auxiliary_end_disagreement_exists C
    let x : AuxiliaryQuotientSpinComponents C :=
      Quotient.mk _ (QuotientAddGroup.mk c)
    let y : AuxiliaryQuotientSpinComponents C :=
      Quotient.mk _ (QuotientAddGroup.mk (c + TiltedIsing.unitVec i))
    have hxy : auxiliaryQuotientPhaseRel C x y := ⟨c, i, hc, rfl, rfl⟩
    have hxcolor : auxiliaryQuotientComponentColor C x = C.spin c := by
      exact auxiliaryQuotientComponentColor_mk C c
    have hycolor : auxiliaryQuotientComponentColor C y = C.spin (c + TiltedIsing.unitVec i) := by
      exact auxiliaryQuotientComponentColor_mk C (c + TiltedIsing.unitVec i)
    have hxycolor : auxiliaryQuotientComponentColor C x ≠
        auxiliaryQuotientComponentColor C y := by
      rw [hxcolor, hycolor]
      exact hc
    have hmatch :
        (auxiliaryQuotientComponentColor C v = auxiliaryQuotientComponentColor C x ∧
          auxiliaryQuotientComponentColor C w = auxiliaryQuotientComponentColor C y) ∨
        (auxiliaryQuotientComponentColor C v = auxiliaryQuotientComponentColor C y ∧
          auxiliaryQuotientComponentColor C w = auxiliaryQuotientComponentColor C x) := by
      cases hv : auxiliaryQuotientComponentColor C v <;>
        cases hw : auxiliaryQuotientComponentColor C w <;>
        cases hx : auxiliaryQuotientComponentColor C x <;>
        cases hy : auxiliaryQuotientComponentColor C y <;> simp_all
    rcases hmatch with ⟨hvx, hwy⟩ | ⟨hvy, hwx⟩
    · have hvx' := auxiliaryQuotientComponentColor_injective C hvx
      have hwy' := auxiliaryQuotientComponentColor_injective C hwy
      subst v
      subst w
      exact Or.inl hxy
    · have hvy' := auxiliaryQuotientComponentColor_injective C hvy
      have hwx' := auxiliaryQuotientComponentColor_injective C hwx
      subst v
      subst w
      exact Or.inr hxy

/-- On the auxiliary quotient, the phase graph is a finite tree; every edge is represented by a
plaquette component, and under no-bubble all disagreement plaquettes form one component meeting
exactly the two spin components. This is the quotient phase-tree transfer in the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`].

Statement for the Lean declaration below:

```lean
theorem interfacePerturbedAuxiliaryQuotientPhaseTreeTransfer {L: AddSubgroup HexCoord}
 {M: PeriodicHoneycombMatching L} (C: AuxiliaryCoverConfig M):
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
 (∀ b: Bond,
 C.spin b.1 ≠ C.spin (b.1 + TiltedIsing.unitVec b.2) →
 (auxiliaryQuotientComponentColor C
 (Quotient.mk _ (QuotientAddGroup.mk b.1)) = true ∧
 auxiliaryQuotientComponentColor C
 (Quotient.mk _ (QuotientAddGroup.mk (b.1 + TiltedIsing.unitVec b.2))) = false) ∨
 (auxiliaryQuotientComponentColor C
 (Quotient.mk _ (QuotientAddGroup.mk b.1)) = false ∧
 auxiliaryQuotientComponentColor C
 (Quotient.mk _ (QuotientAddGroup.mk (b.1 + TiltedIsing.unitVec b.2))) = true))
```

Source period lattice and matching: `{L} {M}` with the `AuxiliaryCoverConfig M` carrier; the
`Γ_M = range (matchingPeriodHom M)` identification is the period-lattice definition.
Separated patches and unchanged columns: fields of `C`, used to derive no-bubble inside the
proof.
Two diagonal ends: `C.diagonalEnds`.
Finite tree conclusion: the first two conjuncts.
Every edge is a plaquette component: the third and fourth conjuncts.
Each disagreement face meets exactly the two spin phases: the final conjunct.
No-bubble is derived; it is not a binder in the statement. -/
theorem interfacePerturbedAuxiliaryQuotientPhaseTreeTransfer {L : AddSubgroup HexCoord}
    {M : PeriodicHoneycombMatching L} (C : AuxiliaryCoverConfig M) :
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
          (Quotient.mk _ (QuotientAddGroup.mk (b.1 + TiltedIsing.unitVec b.2))) = true)) := by
  have hNB := auxiliaryCoverConfig_noBubble C
  have htree : (auxiliaryQuotientPhaseGraph C).IsTree := by
    refine ⟨?_, ?_⟩
    · apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
      let q₀ : AuxiliaryQuotientSpinComponents C := Quotient.mk _ (QuotientAddGroup.mk
        (diagonalFiberCube (0, 0) (-1)))
      refine ⟨q₀, ?_⟩
      intro v
      by_cases hcolor : auxiliaryQuotientComponentColor C v =
          auxiliaryQuotientComponentColor C q₀
      · have hvq : v = q₀ := auxiliaryQuotientComponentColor_injective C hcolor
        subst v
        exact (SimpleGraph.reachable_iff_reflTransGen _ _).2
          (Relation.ReflTransGen.refl)
      · have hadj : (auxiliaryQuotientPhaseGraph C).Adj q₀ v :=
          (auxiliaryQuotientPhaseGraph_adj_iff C q₀ v).2 (by
            intro heq
            exact hcolor heq.symm)
        exact (SimpleGraph.reachable_iff_reflTransGen _ _).2
          (Relation.ReflTransGen.single hadj)
    · apply SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr
      intro v w hadj
      rw [SimpleGraph.isBridge_iff_forall_walk_mem_edges]
      intro p
      exact TiltedIsing.Impl.walk_mem_edges_of_separating_map
        (auxiliaryQuotientComponentColor C) (Sym2.mk v w)
        (by
          intro x y hxy hdiff
          have hxyColor := (auxiliaryQuotientPhaseGraph_adj_iff C x y).mp hxy
          have hyxy : auxiliaryQuotientComponentColor C y =
              !auxiliaryQuotientComponentColor C x :=
            auxiliaryBool_other_eq_not hxyColor
          have hvwColor := (auxiliaryQuotientPhaseGraph_adj_iff C v w).mp hadj
          have hwv : auxiliaryQuotientComponentColor C w =
              !auxiliaryQuotientComponentColor C v :=
            auxiliaryBool_other_eq_not hvwColor
          have hmatch :
              (auxiliaryQuotientComponentColor C x = auxiliaryQuotientComponentColor C v ∧
                auxiliaryQuotientComponentColor C y = auxiliaryQuotientComponentColor C w) ∨
              (auxiliaryQuotientComponentColor C x = auxiliaryQuotientComponentColor C w ∧
                auxiliaryQuotientComponentColor C y = auxiliaryQuotientComponentColor C v) := by
            by_cases hxv : auxiliaryQuotientComponentColor C x =
                auxiliaryQuotientComponentColor C v
            · left
              refine ⟨hxv, ?_⟩
              calc
                auxiliaryQuotientComponentColor C y =
                    !auxiliaryQuotientComponentColor C x := hyxy
                _ = !auxiliaryQuotientComponentColor C v := congrArg Bool.not hxv
                _ = auxiliaryQuotientComponentColor C w := hwv.symm
            · right
              have hxw : auxiliaryQuotientComponentColor C x =
                  auxiliaryQuotientComponentColor C w := by
                cases hx : auxiliaryQuotientComponentColor C x <;>
                  cases hv : auxiliaryQuotientComponentColor C v <;> simp_all
              refine ⟨hxw, ?_⟩
              cases hv : auxiliaryQuotientComponentColor C v <;> simp_all
          rcases hmatch with ⟨hxv, hyw⟩ | ⟨hxw, hyv⟩
          · rw [auxiliaryQuotientComponentColor_injective C hxv,
              auxiliaryQuotientComponentColor_injective C hyw]
          · rw [auxiliaryQuotientComponentColor_injective C hxw,
              auxiliaryQuotientComponentColor_injective C hyv]
            exact Sym2.eq_swap)
        p ((auxiliaryQuotientPhaseGraph_adj_iff C v w).mp hadj)
  refine ⟨htree, auxiliaryQuotientSpinComponents_finite C, ?_, ?_, ?_⟩
  · intro b b' hb hb'
    exact auxiliaryPhaseTree_noBubble_connected C.spin hNB hb hb'
  · intro b b' hb hb'
    exact auxiliaryQuotientFaces_sameComponent C hb hb'
  · intro b hb
    exact auxiliaryQuotientFace_meets_two_spinComponents C b hb


end TiltedIsing.Impl.Interface

end
