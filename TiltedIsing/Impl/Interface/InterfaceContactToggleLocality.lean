-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedConcreteCarrier

/-! # Face-level argument for the contact toggle identity

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (the switching joins a mark to the groups whose changed
plaquette set meets its footprint) and §4 [`sec:model-grassmann`] (independent groups).

This file proves the *face-level* half of the contact toggle identity: if a periodic surface `X`
agrees, cube by cube, with the groups' own periodic surfaces `τ a` (three cube-level clauses
`h1`--`h3` below), then the physical contact plaquettes of `X` are the reference contact plaquettes
toggled by the union of the changes `contactFaces (τ a) ∆ contactFaces φ`. The orientation of faces
plays no role: `interfacePhysicalContactFaces` forgets the occupied-side label, and the proof is a
bond-by-bond statement on the two endpoint cubes.

The cube-level clauses themselves (the layered locality over the outer, inner and vertical
insertion layers) are proved in `InterfaceGroupCubeLocality` (`interfaceGroupCubeLocality`), which
discharges `InterfaceGroupCubeLocality` for every complete history.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical symmDiff
noncomputable section

section Bool

/-- Boolean heart of the face argument: at a bond with endpoint values `(xc, xc')` of `X` and
`(fc, fc')` of the reference, if every group's value agrees with `X` wherever it differs from the
reference (`h2`, `h2'`), `X` agrees with the reference wherever no group changes (`h1`, `h1'`), and
a change at the first endpoint by one group excludes a change at the second endpoint by another
group (`h3`), then `X` changes the bond status exactly when one group does. -/
theorem interfaceToggle_bool {ι : Type*} (A : Finset ι) (p q : ι → Bool)
    (xc xc' fc fc' : Bool)
    (h1 : (∀ a ∈ A, p a = fc) → xc = fc)
    (h1' : (∀ a ∈ A, q a = fc') → xc' = fc')
    (h2 : ∀ a ∈ A, p a ≠ fc → xc = p a)
    (h2' : ∀ a ∈ A, q a ≠ fc' → xc' = q a)
    (h3 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ (p a ≠ fc ∧ q b ≠ fc')) :
    (xc ≠ xc') ↔ Xor (fc ≠ fc') (∃ a ∈ A, Xor (p a ≠ q a) (fc ≠ fc')) := by
  -- a touched group takes over both endpoint values
  have key : ∀ b ∈ A, (p b ≠ fc ∨ q b ≠ fc') → xc = p b ∧ xc' = q b := by
    intro b hb htouch
    constructor
    · by_cases hpb : p b ≠ fc
      · exact h2 b hb hpb
      · push Not at hpb
        have hqb : q b ≠ fc' := by
          rcases htouch with h | h
          · exact absurd hpb h
          · exact h
        have hall : ∀ a ∈ A, p a = fc := by
          intro a ha
          by_contra hne
          have hab : a ≠ b := by
            rintro rfl
            exact hne hpb
          exact h3 a ha b hb hab ⟨hne, hqb⟩
        rw [h1 hall, hpb]
    · by_cases hqb : q b ≠ fc'
      · exact h2' b hb hqb
      · push Not at hqb
        have hpb : p b ≠ fc := by
          rcases htouch with h | h
          · exact h
          · exact absurd hqb h
        have hall : ∀ a ∈ A, q a = fc' := by
          intro a ha
          by_contra hne
          have hab : b ≠ a := by
            rintro rfl
            exact hne hqb
          exact h3 b hb a ha hab ⟨hpb, hne⟩
        rw [h1' hall, hqb]
  by_cases hT : ∃ b ∈ A, (p b ≠ fc ∨ q b ≠ fc')
  · obtain ⟨a₀, ha₀, hta₀⟩ := hT
    obtain ⟨hx, hx'⟩ := key a₀ ha₀ hta₀
    have hE : (∃ a ∈ A, Xor (p a ≠ q a) (fc ≠ fc')) ↔ Xor (xc ≠ xc') (fc ≠ fc') := by
      constructor
      · rintro ⟨b, hb, hxor⟩
        by_cases htb : p b ≠ fc ∨ q b ≠ fc'
        · obtain ⟨hx1, hx2⟩ := key b hb htb
          rw [hx1, hx2]
          exact hxor
        · push Not at htb
          rw [htb.1, htb.2] at hxor
          simp [Xor] at hxor
      · intro hxor
        refine ⟨a₀, ha₀, ?_⟩
        rw [← hx, ← hx']
        exact hxor
    rw [hE]
    by_cases hP : xc ≠ xc' <;> by_cases hQ : fc ≠ fc' <;> simp [Xor, hP, hQ]
  · push Not at hT
    have hp : ∀ a ∈ A, p a = fc := fun a ha => (hT a ha).1
    have hq : ∀ a ∈ A, q a = fc' := fun a ha => (hT a ha).2
    rw [h1 hp, h1' hq]
    have : ¬ ∃ a ∈ A, Xor (p a ≠ q a) (fc ≠ fc') := by
      rintro ⟨a, ha, hxor⟩
      rw [hp a ha, hq a ha] at hxor
      simp [Xor] at hxor
    rw [show (∃ a ∈ A, Xor (p a ≠ q a) (fc ≠ fc')) ↔ False from iff_false_intro this]
    simp [Xor]

end Bool

section Bond

variable {n Θ₁ Θ₂ : ℕ+} {C₀ : ℕ} (U : InterfacePerturbation C₀) (hn : 3 ≤ (n : ℕ))
  (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)

/-- The physical contact plaquette of a bond of the common lift: the orbit of the bond under the
physical period lattice. -/
def interfaceBondPlaquette (b : Bond) :
    U.family.Plaquette (interfacePhysicalContactWorld U hn M) :=
  interfacePhysicalPlaquetteEquiv U hn M hM (QuotientAddGroup.mk b.1, b.2)

/-- Every contact plaquette is the orbit of some bond. -/
theorem interfaceBondPlaquette_surjective :
    Function.Surjective (interfaceBondPlaquette U hn M hM) := by
  intro p
  obtain ⟨⟨x, j⟩, rfl⟩ := (interfacePhysicalPlaquetteEquiv U hn M hM).surjective p
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨(c, j), rfl⟩

/-- The orbit of a bond is a contact plaquette of a periodic surface exactly when the bond
separates two unequal spins: the occupied-side label is forgotten, and the period lattice acts
trivially on the spins of a periodic surface. -/
theorem interfaceBondPlaquette_mem_contactFaces (σ : PeriodicTorusSurface n Θ₁ Θ₂) (b : Bond) :
    interfaceBondPlaquette U hn M hM b ∈ interfacePhysicalContactFaces U hn M hM σ ↔
      σ.1 b.1 ≠ σ.1 (b.1 + TiltedIsing.unitVec b.2) := by
  obtain ⟨N, hN⟩ := σ.2
  rw [← Finset.mem_coe, coe_interfacePhysicalContactFaces]
  constructor
  · rintro ⟨q', hq', hq'eq⟩
    have hq'1 : q'.1 = (QuotientAddGroup.mk b.1, b.2) :=
      (interfacePhysicalPlaquetteEquiv U hn M hM).injective hq'eq
    obtain ⟨r, hr, rfl⟩ := hq'
    have hrb : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r =
        quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) (b, r.2) := by
      simp only [quotientOrientedFace] at hq'1 ⊢
      rw [hq'1]
    have hmem := (orientedReferenceFaces_mem_of_orbit_eq n Θ₁ Θ₂ N σ.1 hN r (b, r.2) hrb).mp hr
    exact hmem.1
  · intro hb
    refine ⟨quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) (b, σ.1 b.1), ?_, rfl⟩
    exact ⟨(b, σ.1 b.1), ⟨hb, rfl⟩, rfl⟩

/-- **Face-level toggle identity under cube-level locality.** Let `X` be a periodic surface and
`τ a`, `a ∈ A`, the periodic surfaces of finitely many groups. Suppose (`h1`) `X` agrees with the
reference `φ` at every cube that no group changes, (`h2`) `X` agrees with `τ a` at every cube that
`τ a` changes, and (`h3`) a cube changed by one group is never an endpoint-neighbor, along a bond,
of a cube changed by a different group. Then the physical contact plaquettes of `X` are those of
the reference toggled by the union of the changes of the groups. -/
theorem interfacePhysicalContactFaces_toggle_of_cubeLocality
    {ι : Type*} (A : Finset ι) (τ : ι → PeriodicTorusSurface n Θ₁ Θ₂)
    (φ X : PeriodicTorusSurface n Θ₁ Θ₂)
    (h1 : ∀ c, (∀ a ∈ A, (τ a).1 c = φ.1 c) → X.1 c = φ.1 c)
    (h2 : ∀ a ∈ A, ∀ c, (τ a).1 c ≠ φ.1 c → X.1 c = (τ a).1 c)
    (h3 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ β : Bond,
      ¬ ((τ a).1 β.1 ≠ φ.1 β.1 ∧
        (τ b).1 (β.1 + TiltedIsing.unitVec β.2) ≠ φ.1 (β.1 + TiltedIsing.unitVec β.2))) :
    interfacePhysicalContactFaces U hn M hM X =
      interfacePhysicalContactFaces U hn M hM φ ∆
        A.biUnion (fun a => interfacePhysicalContactFaces U hn M hM (τ a) ∆
          interfacePhysicalContactFaces U hn M hM φ) := by
  ext pl
  obtain ⟨β, rfl⟩ := interfaceBondPlaquette_surjective U hn M hM pl
  simp only [Finset.mem_symmDiff, Finset.mem_biUnion,
    interfaceBondPlaquette_mem_contactFaces]
  have hb := interfaceToggle_bool A (fun a => (τ a).1 β.1)
    (fun a => (τ a).1 (β.1 + TiltedIsing.unitVec β.2))
    (X.1 β.1) (X.1 (β.1 + TiltedIsing.unitVec β.2))
    (φ.1 β.1) (φ.1 (β.1 + TiltedIsing.unitVec β.2))
    (h1 β.1) (h1 _) (fun a ha => h2 a ha _) (fun a ha => h2 a ha _)
    (fun a ha b hb hab => h3 a ha b hb hab β)
  rw [hb]
  simp only [Xor]

end Bond

section Groups

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

local notation "Atom" => @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ

/-- The periodic surface of a complete geometric group: the interface of the composed history
(independent insertion, `interfaceBudgetComposeHistory`) of its atoms over the full reference patch.
For a family of atoms that is not a compatible collection in the patch the reference `φ` is
returned; such families are never groups of a history. -/
def interfaceGroupSurface (g : Finset (Finset Atom)) : PeriodicTorusSurface n Θ₁ Θ₂ :=
  if h : (∀ G ∈ g.biUnion id, interfaceBudgetComponentProjectedFootprint G ⊆
        ((interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ : Finset _) : Set _)) ∧
      (∀ G ∈ g.biUnion id, ∀ H ∈ g.biUnion id, G ≠ H →
        Disjoint (interfaceBudgetComponentProjectedFootprint G)
          (interfaceBudgetComponentProjectedFootprint H)) then
    (interfaceBudgetComposeHistory (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ)
      ⟨g.biUnion id, h⟩).periodicInterface
  else φ

/-- The contact plaquettes changed by a complete geometric group, **corrected definition**: the
symmetric difference of the contact faces of the group's own composed interface with the reference.
Distinct base components of one group may change adjacent cubes (their expanded footprints, hence
the groups, overlap exactly in that case), so the union over atoms of the atoms' own changes is not
the change of the group. -/
def interfaceGroupContactChange' {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (g : Finset (Finset Atom)) :
    Finset (U.family.Plaquette (interfacePhysicalContactWorld U hn M)) :=
  interfacePhysicalContactFaces U hn M hM (interfaceGroupSurface g) ∆
    interfacePhysicalContactFaces U hn M hM φ

/-- **Corrected contact toggle identity** (proved unconditionally in
`InterfaceGroupCubeLocality` as `interfaceContactToggleIdentity'`): the physical contact faces of every complete
history are the reference contact faces toggled by the changes `interfaceGroupContactChange'` of its
regrouped groups. -/
def InterfaceContactToggleIdentity' {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (enlarge : Finset Atom → Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) :
    Prop :=
  ∀ X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
    interfacePhysicalContactFaces U hn M hM X.periodicInterface =
      interfacePerturbedToggleFaces U.family (interfacePhysicalContactWorld U hn M)
        (interfacePhysicalContactFaces U hn M hM φ) (interfaceGroupContactChange' U hn M hM)
        (interfaceHistoryGroups enlarge X)

/-- The three cube-level clauses of the layered locality (proved for every complete history in
`InterfaceGroupCubeLocality` as `interfaceGroupCubeLocality`), for a complete history `X`
and its regrouped groups: `X` agrees with `φ` off the groups' changes, with each group's surface on
that group's changed cubes, and cubes changed by distinct groups are never bond-neighbors. -/
def InterfaceGroupCubeLocality
    (enlarge : Finset Atom → Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) : Prop :=
  (∀ c, (∀ g ∈ interfaceHistoryGroups enlarge X, (interfaceGroupSurface g).1 c = φ.1 c) →
      X.interface c = φ.1 c) ∧
  (∀ g ∈ interfaceHistoryGroups enlarge X, ∀ c, (interfaceGroupSurface g).1 c ≠ φ.1 c →
      X.interface c = (interfaceGroupSurface g).1 c) ∧
  (∀ g ∈ interfaceHistoryGroups enlarge X, ∀ g' ∈ interfaceHistoryGroups enlarge X, g ≠ g' →
    ∀ β : Bond, ¬ ((interfaceGroupSurface g).1 β.1 ≠ φ.1 β.1 ∧
      (interfaceGroupSurface g').1 (β.1 + TiltedIsing.unitVec β.2) ≠
        φ.1 (β.1 + TiltedIsing.unitVec β.2)))

/-- The face-level half of the corrected toggle identity: cube-level locality for every history
implies `InterfaceContactToggleIdentity'`. -/
theorem interfaceContactToggleIdentity'_of_cubeLocality {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (enlarge : Finset Atom → Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hloc : ∀ X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ, InterfaceGroupCubeLocality enlarge X) :
    InterfaceContactToggleIdentity' U hn M hM enlarge := by
  intro X
  obtain ⟨h1, h2, h3⟩ := hloc X
  exact interfacePhysicalContactFaces_toggle_of_cubeLocality U hn M hM
    (interfaceHistoryGroups enlarge X) interfaceGroupSurface φ X.periodicInterface
    h1 h2 h3

end Groups

end
end TiltedIsing.Impl.Interface

/-!
## Statement — contact toggle identity, face-level half (§4 [`sec:model-grassmann`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`])

* Orientation is irrelevant: the contact world
  forgets the occupied-side label, and the proof is bond by bond on two endpoint cubes.
* Corrected group change `interfaceGroupContactChange'`: contact faces of the group's own composed
  interface (`interfaceGroupSurface`, via `interfaceBudgetComposeHistory`) ∆ reference. Reason: distinct
  base components of one regrouped group have disjoint OLD footprints only, and the expanded footprints
  (§3.3.6 [`sec:interface-perturbed-projected-history`], `interfaceExpandedFootprint`, which contain the projections of all changed cubes) of
  components of one group may overlap (`interfaceExpandedGroup_independentInsertion` says so); adjacent
  changed cubes of two atoms of one group would break the union-over-atoms formula
  (both-flipped adjacent cubes with equal reference spins). The union over atoms of
  `interfaceGroupContactChange` is therefore not used.
* `InterfaceContactToggleIdentity'` and `InterfaceGroupCubeLocality` (Props, discharged for every
  complete history by `interfaceContactToggleIdentity'` and `interfaceGroupCubeLocality` in
  `InterfaceGroupCubeLocality`); `interfaceContactToggleIdentity'_of_cubeLocality` (PROVEN, the
  face-level reduction).
-/
