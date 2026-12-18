-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.ContactFunctional
public import TiltedIsing.Impl.Interface.Projection
public import TiltedIsing.Impl.Lozenge.TorusStabilizer
import TiltedIsing.Impl.Lozenge.GeometryPeriodicFootprint

/-!
# Admissible contact perturbations

This is the data in Definition 3.27 [`def:interface-perturbation`].  The contact family uses the plaquette carriers; its
sector index is required to enumerate all torus matchings, and the label
transport is stated on the connected lift of a partial matching.
-/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris

/-- A torus matching together with the positive local-embedding regime in which its
auxiliary period lattice and lifted stepped surface are defined (Definition 3.27 [`def:interface-perturbation`]). -/
structure InterfaceMatchingSector where
  n : ℕ+
  Θ₁ : ℕ+
  Θ₂ : ℕ+
  localEmbedding : 3 ≤ (n : ℕ)
  matching : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)

/-- The canonical periodic plane matching in an auxiliary sector. -/
noncomputable def InterfaceMatchingSector.planeMatching (S : InterfaceMatchingSector) :
    PeriodicHoneycombMatching (diagonalLattice S.n S.Θ₁ S.Θ₂) :=
  honeycombTorusMatchingEquiv S.n S.Θ₁ S.Θ₂ S.localEmbedding S.matching

/-- The source period lattice `Γ_M` of an auxiliary sector. -/
noncomputable def InterfaceMatchingSector.periodLattice (S : InterfaceMatchingSector) :
    AddSubgroup Cube := matchingPeriodLattice S.planeMatching

/-- The auxiliary cylinder subgroup is exactly the range of the period homomorphism,
as established by `periodLatticeDefinition` (§3.3.5 [`sec:interface-perturbations`]). -/
theorem InterfaceMatchingSector.periodLattice_eq_periodHom_range
    (S : InterfaceMatchingSector) :
    S.periodLattice = (matchingPeriodHom S.planeMatching).range := by
  simpa [InterfaceMatchingSector.periodLattice, InterfaceMatchingSector.planeMatching] using
    (periodLatticeDefinition S.n S.Θ₁ S.Θ₂ S.localEmbedding S.matching).2.2.2.2.1

/-- The sector corresponding to a torus matching in the local-embedding regime. -/
def interfaceMatchingSectorOf (n Θ₁ Θ₂ : ℕ+) (hn : 3 ≤ (n : ℕ))
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) : InterfaceMatchingSector :=
  ⟨n, Θ₁, Θ₂, hn, M⟩

/-- A plaquette in the auxiliary cylinder `ℤ³/Γ_M`, with its normal retained. -/
abbrev InterfaceCylinderPlaquette (S : InterfaceMatchingSector) :=
  Fin 3 × (Cube ⧸ S.periodLattice)

/-- The planar unit faces represented by one auxiliary-cylinder plaquette. -/
def InterfaceCylinderPlaquette.lift (S : InterfaceMatchingSector)
    (p : InterfaceCylinderPlaquette S) : Set Bond :=
  {b | b.2 = p.1 ∧ QuotientAddGroup.mk b.1 = p.2}

/-- The quotient lattice adjacency of two cylinder plaquettes: some covering representatives
are distinct adjacent plaquettes in the cubic lattice. -/
def interfaceCylinderPlaquetteAdj (S : InterfaceMatchingSector)
    (p q : InterfaceCylinderPlaquette S) : Prop :=
  p ≠ q ∧ ∃ b ∈ (InterfaceCylinderPlaquette.lift S p),
    ∃ b' ∈ (InterfaceCylinderPlaquette.lift S q), interfacePlaquetteGraph.Adj b b'

/-- The graph on auxiliary plaquettes is the quotient of the plaquette graph. -/
def interfaceCylinderPlaquetteGraph (S : InterfaceMatchingSector) :
    SimpleGraph (InterfaceCylinderPlaquette S) where
  Adj := interfaceCylinderPlaquetteAdj S
  symm := ⟨by
    intro p q h
    rcases h with ⟨hne, b, hb, b', hb', hadj⟩
    change TiltedIsing.PlaquetteAdj b b' at hadj
    rcases hadj with ⟨hne', c, i, j, hij, ha, hb''⟩
    have hadj' : TiltedIsing.PlaquetteAdj b' b :=
      ⟨hne'.symm, c, i, j, hij, hb'', ha⟩
    exact ⟨hne.symm, b', hb', b, hb, hadj'⟩
  ⟩
  loopless := ⟨by
    intro p h
    exact h.1 rfl
  ⟩

/-- Select one covering face for a quotient plaquette. This is a single lift of the face,
not its full `Γ_M` orbit (Definition 3.27 [`def:interface-perturbation`]). -/
noncomputable def InterfaceCylinderPlaquette.liftOne (S : InterfaceMatchingSector)
    (p : InterfaceCylinderPlaquette S) : Bond :=
  ((QuotientAddGroup.mk_surjective p.2).choose, p.1)

/-- The selected covering face projects back to its quotient plaquette. -/
theorem InterfaceCylinderPlaquette.liftOne_mem_lift (S : InterfaceMatchingSector)
    (p : InterfaceCylinderPlaquette S) :
    InterfaceCylinderPlaquette.liftOne S p ∈ InterfaceCylinderPlaquette.lift S p := by
  change (InterfaceCylinderPlaquette.liftOne S p).2 = p.1 ∧
    QuotientAddGroup.mk (InterfaceCylinderPlaquette.liftOne S p).1 = p.2
  constructor
  · rfl
  · change QuotientAddGroup.mk (QuotientAddGroup.mk_surjective p.2).choose = p.2
    exact (QuotientAddGroup.mk_surjective p.2).choose_spec

/-- The quotient plaquette of a covering bond. -/
noncomputable def interfaceCylinderPlaquetteProjection (S : InterfaceMatchingSector) (b : Bond) :
    InterfaceCylinderPlaquette S := (b.2, QuotientAddGroup.mk b.1)

/-- The selected lift maps back to its unique quotient plaquette. -/
theorem interfaceCylinderPlaquetteProjection_liftOne (S : InterfaceMatchingSector)
    (p : InterfaceCylinderPlaquette S) :
    interfaceCylinderPlaquetteProjection S (InterfaceCylinderPlaquette.liftOne S p) = p := by
  apply Prod.ext
  · rfl
  · exact (InterfaceCylinderPlaquette.liftOne_mem_lift S p).2

/-- The full inverse image of a finite quotient carrier in the covering plaquette graph. -/
noncomputable def interfaceCylinderCarrierPreimage (S : InterfaceMatchingSector)
    (N : Finset (InterfaceCylinderPlaquette S)) : Set Bond :=
  {b | interfaceCylinderPlaquetteProjection S b ∈ N}

/-- The covering graph of quotient-carrier edges. An edge joins actual adjacent faces exactly
when they project to distinct adjacent plaquettes of the quotient carrier. A single quotient
plaquette therefore has no artificial edges between two of its period lifts. -/
noncomputable def interfaceCylinderLiftGraph (S : InterfaceMatchingSector)
    (N : Finset (InterfaceCylinderPlaquette S)) : SimpleGraph Bond where
  Adj b b' := b ∈ interfaceCylinderCarrierPreimage S N ∧
    b' ∈ interfaceCylinderCarrierPreimage S N ∧
    interfaceCylinderPlaquetteProjection S b ≠ interfaceCylinderPlaquetteProjection S b' ∧
    interfacePlaquetteGraph.Adj b b'
  symm := ⟨by
    intro b b' h
    exact ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩
  ⟩
  loopless := ⟨by
    intro b h
    exact h.2.2.1 rfl
  ⟩

/-- A root lift of one specified quotient plaquette in a carrier. -/
abbrev InterfaceCylinderLiftRoot (S : InterfaceMatchingSector)
    (N : Finset (InterfaceCylinderPlaquette S)) :=
  {b : Bond // interfaceCylinderPlaquetteProjection S b ∈ N}

/-- The connected component of the full lift of `N` containing `root`. It is one connected
lift of the carrier, rather than a union over the entire period orbit. -/
noncomputable def interfaceConnectedCarrierLift (S : InterfaceMatchingSector)
    (N : Finset (InterfaceCylinderPlaquette S)) (root : InterfaceCylinderLiftRoot S N) :
    Set Bond :=
  {b | ∃ hb : interfaceCylinderPlaquetteProjection S b ∈ N,
    (interfaceCylinderLiftGraph S N).Reachable root.val b}

/-- Translate a covering plaquette by a cube vector. -/
def interfaceTranslateBond (t : Cube) (b : Bond) : Bond := (b.1 + t, b.2)

/-- Translate a set of actual covering plaquettes by one physical lattice vector. -/
def interfaceTranslateBondSet (t : Cube) (A : Set Bond) : Set Bond :=
  {b | ∃ a ∈ A, b = interfaceTranslateBond t a}

/-- Translation of bonds is injective. -/
theorem interfaceTranslateBond_injective (t : Cube) :
    Function.Injective (interfaceTranslateBond t) := by
  intro b b' h
  cases b with
  | mk c i =>
    cases b' with
    | mk c' i' =>
      simp only [interfaceTranslateBond, Prod.mk.injEq] at h
      exact Prod.ext (add_right_cancel h.1) h.2

/-- Cubic plaquette adjacency is invariant under every cube translation. -/
theorem interfacePlaquetteAdj_translate (t : Cube) {b b' : Bond}
    (h : interfacePlaquetteGraph.Adj b b') :
    interfacePlaquetteGraph.Adj (interfaceTranslateBond t b)
      (interfaceTranslateBond t b') := by
  change TiltedIsing.PlaquetteAdj b b' at h
  change TiltedIsing.PlaquetteAdj (interfaceTranslateBond t b)
    (interfaceTranslateBond t b')
  rcases h with ⟨hne, c, i, j, hij, hb, hb'⟩
  refine ⟨?_, c + t, i, j, hij, ?_, ?_⟩
  · intro he
    apply hne
    exact interfaceTranslateBond_injective t he
  · rcases hb with h | h | h | h
    · rw [h]
      simp [interfaceTranslateBond]
    · rw [h]
      simp [interfaceTranslateBond]
    · rw [h]
      simp [interfaceTranslateBond, add_assoc, add_left_comm, add_comm]
    · rw [h]
      simp [interfaceTranslateBond, add_assoc, add_left_comm, add_comm]
  · rcases hb' with h | h | h | h
    · rw [h]
      simp [interfaceTranslateBond]
    · rw [h]
      simp [interfaceTranslateBond]
    · rw [h]
      simp [interfaceTranslateBond, add_assoc, add_left_comm, add_comm]
    · rw [h]
      simp [interfaceTranslateBond, add_assoc, add_left_comm, add_comm]

/-- Translation by a period preserves the quotient plaquette. -/
theorem interfaceCylinderPlaquetteProjection_translate (S : InterfaceMatchingSector)
    {t : Cube} (ht : t ∈ S.periodLattice) (b : Bond) :
    interfaceCylinderPlaquetteProjection S (interfaceTranslateBond t b) =
      interfaceCylinderPlaquetteProjection S b := by
  apply Prod.ext
  · rfl
  · apply QuotientAddGroup.eq_iff_sub_mem.mpr
    change (b.1 + t) - b.1 ∈ S.periodLattice
    simpa using ht

/-- Any quotient edge can be lifted from a prescribed representative of its first endpoint.
The needed shift between two representatives lies in `Γ_M`, and the lifted edge remains
adjacent by translation invariance of cubic plaquette adjacency. -/
theorem interfaceCylinderLiftGraph_lift_edge (S : InterfaceMatchingSector)
    (N : Finset (InterfaceCylinderPlaquette S)) {p q : InterfaceCylinderPlaquette S}
    (hp : p ∈ N) (hq : q ∈ N)
    (hpq : (interfaceCylinderPlaquetteGraph S).Adj p q)
    (b : Bond) (hb : interfaceCylinderPlaquetteProjection S b = p) :
    ∃ b', (interfaceCylinderLiftGraph S N).Adj b b' ∧
      interfaceCylinderPlaquetteProjection S b' = q := by
  rcases hpq with ⟨hpqne, b₀, hb₀, b₁, hb₁, hadj⟩
  have hclass : (QuotientAddGroup.mk b.1 : Cube ⧸ S.periodLattice) =
      QuotientAddGroup.mk b₀.1 := by
    have h₁ : (QuotientAddGroup.mk b.1 : Cube ⧸ S.periodLattice) = p.2 :=
      congrArg Prod.snd hb
    have h₀ : (QuotientAddGroup.mk b₀.1 : Cube ⧸ S.periodLattice) = p.2 := hb₀.2
    exact h₁.trans h₀.symm
  have htmem : b.1 - b₀.1 ∈ S.periodLattice :=
    QuotientAddGroup.eq_iff_sub_mem.mp hclass
  let t := b.1 - b₀.1
  let b' := interfaceTranslateBond t b₁
  have hb₀eq : interfaceTranslateBond t b₀ = b := by
    apply Prod.ext
    · dsimp [interfaceTranslateBond, t]
      abel
    · have hb₀n := hb₀.1
      have hbn := congrArg Prod.fst hb
      change b.2 = p.1 at hbn
      change b₀.2 = p.1 at hb₀n
      exact hb₀n.trans hbn.symm
  have hb'proj : interfaceCylinderPlaquetteProjection S b' = q := by
    dsimp [b']
    rw [interfaceCylinderPlaquetteProjection_translate S htmem b₁]
    change b₁.2 = q.1 ∧ QuotientAddGroup.mk b₁.1 = q.2 at hb₁
    exact Prod.ext hb₁.1 hb₁.2
  refine ⟨b', ?_, hb'proj⟩
  change b ∈ interfaceCylinderCarrierPreimage S N ∧
    b' ∈ interfaceCylinderCarrierPreimage S N ∧
      interfaceCylinderPlaquetteProjection S b ≠
        interfaceCylinderPlaquetteProjection S b' ∧
      interfacePlaquetteGraph.Adj b b'
  refine ⟨?_, ?_, ?_, ?_⟩
  · change interfaceCylinderPlaquetteProjection S b ∈ N
    rw [hb]
    exact hp
  · change interfaceCylinderPlaquetteProjection S b' ∈ N
    rw [hb'proj]
    exact hq
  · rw [hb, hb'proj]
    exact hpqne
  · rw [← hb₀eq]
    exact interfacePlaquetteAdj_translate t hadj

/-- A path inside the quotient carrier lifts from every chosen lift of its initial face. -/
theorem interfaceCylinderLiftGraph_lift_walk (S : InterfaceMatchingSector)
    (N : Finset (InterfaceCylinderPlaquette S))
    {p q : {x : InterfaceCylinderPlaquette S // x ∈ N}}
    (hpath : ((interfaceCylinderPlaquetteGraph S).induce (N : Set _)).Reachable p q)
    (b : Bond) (hb : interfaceCylinderPlaquetteProjection S b = p.1) :
    ∃ b', interfaceCylinderPlaquetteProjection S b' = q.1 ∧
      (interfaceCylinderLiftGraph S N).Reachable b b' := by
  rcases hpath with ⟨w⟩
  induction w generalizing b with
  | nil => exact ⟨b, hb, SimpleGraph.Reachable.refl _⟩
  | @cons a c d hadj tail ih =>
      have hadj' : (interfaceCylinderPlaquetteGraph S).Adj a.1 c.1 := hadj
      obtain ⟨b₁, hstep, hb₁⟩ :=
        interfaceCylinderLiftGraph_lift_edge S N a.property c.property hadj' b hb
      obtain ⟨b₂, hb₂, htail⟩ := ih b₁ hb₁
      exact ⟨b₂, hb₂, hstep.reachable.trans htail⟩

/-- If the quotient carrier is connected, the component of one chosen lift covers every
quotient plaquette in it. This is the covering-space property needed for `N_X` at Definition 3.27 [`def:interface-perturbation`]. -/
theorem interfaceConnectedCarrierLift_projects_onto (S : InterfaceMatchingSector)
    (N : Finset (InterfaceCylinderPlaquette S))
    (hN : ((interfaceCylinderPlaquetteGraph S).induce (N : Set _)).Connected)
    (root : InterfaceCylinderLiftRoot S N) {q : InterfaceCylinderPlaquette S}
    (hq : q ∈ N) :
    ∃ b ∈ interfaceConnectedCarrierLift S N root,
      interfaceCylinderPlaquetteProjection S b = q := by
  let p : {x : InterfaceCylinderPlaquette S // x ∈ N} :=
    ⟨interfaceCylinderPlaquetteProjection S root.val, root.property⟩
  let q' : {x : InterfaceCylinderPlaquette S // x ∈ N} := ⟨q, hq⟩
  obtain ⟨b, hb, hpath⟩ := interfaceCylinderLiftGraph_lift_walk S N
    (hN.preconnected p q') root.val rfl
  have hbmem : interfaceCylinderPlaquetteProjection S b ∈ N := by
    rw [hb]
    exact q'.property
  exact ⟨b, ⟨hbmem, hpath⟩, hb⟩

/-- Period translations act by graph homomorphisms on every lifted carrier. -/
def interfaceCylinderLiftGraphTranslationHom (S : InterfaceMatchingSector)
    (N : Finset (InterfaceCylinderPlaquette S)) (t : Cube)
    (ht : t ∈ S.periodLattice) :
    interfaceCylinderLiftGraph S N →g interfaceCylinderLiftGraph S N where
  toFun := interfaceTranslateBond t
  map_rel' := by
    intro b b' h
    rcases h with ⟨hb, hb', hne, hadj⟩
    refine ⟨?_, ?_, ?_, interfacePlaquetteAdj_translate t hadj⟩
    · change interfaceCylinderPlaquetteProjection S (interfaceTranslateBond t b) ∈ N
      rw [interfaceCylinderPlaquetteProjection_translate S ht]
      exact hb
    · change interfaceCylinderPlaquetteProjection S (interfaceTranslateBond t b') ∈ N
      rw [interfaceCylinderPlaquetteProjection_translate S ht]
      exact hb'
    · simpa only [interfaceCylinderPlaquetteProjection_translate S ht] using hne

/-- Changing the selected root lift within one quotient plaquette translates the entire
connected carrier by that period. Thus the connected lift is unique up to `Γ_M` translation. -/
theorem interfaceConnectedCarrierLift_translate (S : InterfaceMatchingSector)
    (N : Finset (InterfaceCylinderPlaquette S)) {t : Cube}
    (ht : t ∈ S.periodLattice) (root : InterfaceCylinderLiftRoot S N) :
    interfaceConnectedCarrierLift S N
        ⟨interfaceTranslateBond t root.val, by
          rw [interfaceCylinderPlaquetteProjection_translate S ht]
          exact root.property⟩ =
      {b | ∃ a ∈ interfaceConnectedCarrierLift S N root,
        b = interfaceTranslateBond t a} := by
  ext b
  constructor
  · rintro ⟨hb, hreach⟩
    have hback : (-t) ∈ S.periodLattice := S.periodLattice.neg_mem ht
    have hbackreach := hreach.map (interfaceCylinderLiftGraphTranslationHom S N (-t) hback)
    change (interfaceCylinderLiftGraph S N).Reachable
      (interfaceTranslateBond (-t) (interfaceTranslateBond t root.val))
      (interfaceTranslateBond (-t) b) at hbackreach
    have hroot : interfaceTranslateBond (-t) (interfaceTranslateBond t root.val) = root.val := by
      apply Prod.ext
      · simp [interfaceTranslateBond, add_assoc]
      · rfl
    rw [hroot] at hbackreach
    have hbackproj : interfaceCylinderPlaquetteProjection S (interfaceTranslateBond (-t) b) ∈ N := by
      rw [interfaceCylinderPlaquetteProjection_translate S hback]
      exact hb
    have hbackmem : interfaceTranslateBond (-t) b ∈ interfaceConnectedCarrierLift S N root :=
      ⟨hbackproj, hbackreach⟩
    refine ⟨interfaceTranslateBond (-t) b, hbackmem, ?_⟩
    apply Prod.ext
    · simp [interfaceTranslateBond, add_assoc]
    · rfl
  · rintro ⟨a, ha, rfl⟩
    rcases ha with ⟨ha, hreach⟩
    have hreach' := hreach.map (interfaceCylinderLiftGraphTranslationHom S N t ht)
    have hproj : interfaceCylinderPlaquetteProjection S (interfaceTranslateBond t a) ∈ N := by
      rw [interfaceCylinderPlaquetteProjection_translate S ht]
      exact ha
    change (interfaceCylinderLiftGraph S N).Reachable
      (interfaceTranslateBond t root.val) (interfaceTranslateBond t a) at hreach'
    exact ⟨hproj, hreach'⟩

/-- Two roots above the same quotient plaquette give period translates of the same connected
lift. -/
theorem interfaceConnectedCarrierLift_unique_up_to_period (S : InterfaceMatchingSector)
    (N : Finset (InterfaceCylinderPlaquette S))
    (root₁ root₂ : InterfaceCylinderLiftRoot S N)
    (hroot : interfaceCylinderPlaquetteProjection S root₁.val =
      interfaceCylinderPlaquetteProjection S root₂.val) :
    ∃ t ∈ S.periodLattice,
      interfaceConnectedCarrierLift S N root₂ =
        {b | ∃ a ∈ interfaceConnectedCarrierLift S N root₁,
          b = interfaceTranslateBond t a} := by
  have hnormal := congrArg Prod.fst hroot
  have hclass := congrArg Prod.snd hroot
  have ht : root₂.val.1 - root₁.val.1 ∈ S.periodLattice :=
    QuotientAddGroup.eq_iff_sub_mem.mp hclass.symm
  let t := root₂.val.1 - root₁.val.1
  have hshift : interfaceTranslateBond t root₁.val = root₂.val := by
    apply Prod.ext
    · dsimp [interfaceTranslateBond, t]
      abel
    · exact hnormal
  refine ⟨t, ht, ?_⟩
  let root' : InterfaceCylinderLiftRoot S N :=
    ⟨interfaceTranslateBond t root₁.val, by
      rw [interfaceCylinderPlaquetteProjection_translate S ht]
      exact root₁.property⟩
  have hroots : root' = root₂ := Subtype.ext hshift
  rw [← hroots]
  exact interfaceConnectedCarrierLift_translate S N ht root₁

/-- For a connected quotient carrier, any two choices of root lift select the same connected
lift up to one global `Γ_M` translation, even when the roots lie over different carrier faces.
This is the choice-independence statement for the one connected lift of `N_X`. -/
theorem interfaceConnectedCarrierLift_unique_up_to_period_of_connected
    (S : InterfaceMatchingSector) (N : Finset (InterfaceCylinderPlaquette S))
    (hN : ((interfaceCylinderPlaquetteGraph S).induce (N : Set _)).Connected)
    (root₁ root₂ : InterfaceCylinderLiftRoot S N) :
    ∃ t ∈ S.periodLattice,
      interfaceConnectedCarrierLift S N root₂ =
        {b | ∃ a ∈ interfaceConnectedCarrierLift S N root₁,
          b = interfaceTranslateBond t a} := by
  obtain ⟨b, hb, hproj⟩ := interfaceConnectedCarrierLift_projects_onto S N hN root₁
    root₂.property
  have hclass : (QuotientAddGroup.mk b.1 : Cube ⧸ S.periodLattice) =
      QuotientAddGroup.mk root₂.val.1 := congrArg Prod.snd hproj
  have hperiod' : b.1 - root₂.val.1 ∈ S.periodLattice :=
    QuotientAddGroup.eq_iff_sub_mem.mp hclass
  have hperiod : root₂.val.1 - b.1 ∈ S.periodLattice := by
    simpa only [neg_sub] using S.periodLattice.neg_mem hperiod'
  let t : Cube := root₂.val.1 - b.1
  have hshift : interfaceTranslateBond t b = root₂.val := by
    apply Prod.ext
    · dsimp [interfaceTranslateBond, t]
      abel
    · exact congrArg Prod.fst hproj
  let root' : InterfaceCylinderLiftRoot S N :=
    ⟨interfaceTranslateBond t root₁.val, by
      rw [interfaceCylinderPlaquetteProjection_translate S hperiod]
      exact root₁.property⟩
  have hshiftComp := interfaceConnectedCarrierLift_translate S N hperiod root₁
  have hroot₂mem : root₂.val ∈ interfaceConnectedCarrierLift S N root' := by
    rw [hshiftComp]
    exact ⟨b, hb, hshift.symm⟩
  have hreach := hroot₂mem.2
  have hsame : interfaceConnectedCarrierLift S N root₂ =
      interfaceConnectedCarrierLift S N root' := by
    ext z
    constructor
    · rintro ⟨hz, hpath⟩
      exact ⟨hz, hreach.trans hpath⟩
    · rintro ⟨hz, hpath⟩
      exact ⟨hz, hreach.symm.trans hpath⟩
  refine ⟨t, hperiod, ?_⟩
  rw [hsame, hshiftComp]

/-- In the lift graph of a one-plaquette carrier, reachability cannot jump between distinct
period representatives: every lift edge projects to two distinct carrier plaquettes. -/
theorem interfaceCylinderLiftGraph_reachable_eq_singleton
    (S : InterfaceMatchingSector) (p : InterfaceCylinderPlaquette S)
    {b b' : Bond}
    (h : (interfaceCylinderLiftGraph S ({p} : Finset (InterfaceCylinderPlaquette S))).Reachable b b') :
    b = b' := by
  rcases h with ⟨w⟩
  induction w with
  | nil => rfl
  | @cons a c d hadj tail ih =>
      have ha' : a ∈ interfaceCylinderCarrierPreimage S
          ({p} : Finset (InterfaceCylinderPlaquette S)) := hadj.1
      have hc' : c ∈ interfaceCylinderCarrierPreimage S
          ({p} : Finset (InterfaceCylinderPlaquette S)) := hadj.2.1
      change interfaceCylinderPlaquetteProjection S a ∈
        ({p} : Finset (InterfaceCylinderPlaquette S)) at ha'
      change interfaceCylinderPlaquetteProjection S c ∈
        ({p} : Finset (InterfaceCylinderPlaquette S)) at hc'
      have ha := Finset.mem_singleton.mp ha'
      have hc := Finset.mem_singleton.mp hc'
      exact False.elim (hadj.2.2.1 (ha.trans hc.symm))

/-- If every plaquette in a finite carrier has the same quotient projection, then its lift graph
has no edges, so every reachable pair of covering plaquettes is equal. -/
theorem interfaceCylinderLiftGraph_reachable_eq_of_projection_unique
    (S : InterfaceMatchingSector) (N : Finset (InterfaceCylinderPlaquette S))
    (p : InterfaceCylinderPlaquette S) {b b' : Bond}
    (h : (interfaceCylinderLiftGraph S N).Reachable b b')
    (hunique : ∀ q, q ∈ N → q = p) : b = b' := by
  rcases h with ⟨w⟩
  induction w with
  | nil => rfl
  | @cons a c d hadj tail ih =>
      have ha : interfaceCylinderPlaquetteProjection S a ∈ N := hadj.1
      have hc : interfaceCylinderPlaquetteProjection S c ∈ N := hadj.2.1
      exact False.elim (hadj.2.2.1 ((hunique _ ha).trans (hunique _ hc).symm))

/-- The connected lift of a singleton quotient carrier is exactly its chosen single lift. -/
theorem interfaceConnectedCarrierLift_eq_singleton (S : InterfaceMatchingSector)
    (p : InterfaceCylinderPlaquette S)
    (root : InterfaceCylinderLiftRoot S ({p} : Finset (InterfaceCylinderPlaquette S)))
    {b : Bond} (hb : b ∈ interfaceConnectedCarrierLift S {p} root) : b = root.val := by
  rcases hb with ⟨_, hreach⟩
  exact (interfaceCylinderLiftGraph_reachable_eq_singleton S p hreach).symm

/-- Project a connected lifted carrier to its planar diagonal triangles. -/
noncomputable def interfaceConnectedCarrierProjection (S : InterfaceMatchingSector)
    (N : Finset (InterfaceCylinderPlaquette S)) (root : InterfaceCylinderLiftRoot S N) :
    Set HexVertex :=
  {v | ∃ b ∈ interfaceConnectedCarrierLift S N root,
    v ∈ projectedPlaquetteTriangles b}

/-- The projected carrier of a one-plaquette label uses precisely the projection of its one
chosen connected lift. -/
theorem interfaceConnectedCarrierProjection_eq_singleton (S : InterfaceMatchingSector)
    (p : InterfaceCylinderPlaquette S)
    (root : InterfaceCylinderLiftRoot S ({p} : Finset (InterfaceCylinderPlaquette S))) :
    interfaceConnectedCarrierProjection S ({p} : Finset (InterfaceCylinderPlaquette S)) root =
      {v | v ∈ projectedPlaquetteTriangles root.val} := by
  ext v
  constructor
  · rintro ⟨b, hb, hv⟩
    rw [interfaceConnectedCarrierLift_eq_singleton S p root hb] at hv
    exact hv
  · intro hv
    refine ⟨root.val, ?_, hv⟩
    exact ⟨root.property, SimpleGraph.Reachable.refl _⟩

/-- Project a label carrier to its elementary honeycomb triangles. Auxiliary carriers are first
lifted from `ℤ³/Γ_M`, and each face is projected by the `plaquetteEdge` map, which factors
through the diagonal projection (§2 [`sec:tetris`]; §3.3.6 [`sec:interface-perturbed-projected-history`]). -/
noncomputable def interfaceProjectedCarrierOf {C₀ : ℕ}
    (F : InterfaceContactFamily C₀) (sectorEquiv : F.Sector ≃ InterfaceMatchingSector)
    (auxiliaryPlaquetteEquiv : ∀ s,
      F.Plaquette (some s) ≃ InterfaceCylinderPlaquette (sectorEquiv s))
    (w : Option F.Sector) (x : F.Label w) : Set HexVertex := by
  classical
  cases w with
  | none =>
      exact {v | ∃ p ∈ F.carrier none x,
        v ∈ projectedPlaquetteTriangles (F.planarPlaquetteEquiv p)}
  | some s =>
      let N := (F.carrier (some s) x).map (auxiliaryPlaquetteEquiv s).toEmbedding
      let p₀ : F.Plaquette (some s) := Classical.choose (F.carrier_nonempty (some s) x)
      have hp₀ : p₀ ∈ F.carrier (some s) x := Classical.choose_spec
        (F.carrier_nonempty (some s) x)
      let p : InterfaceCylinderPlaquette (sectorEquiv s) := auxiliaryPlaquetteEquiv s p₀
      have hp : p ∈ N := by simp [N, p, hp₀]
      let root : InterfaceCylinderLiftRoot (sectorEquiv s) N :=
        ⟨InterfaceCylinderPlaquette.liftOne (sectorEquiv s) p, by
          rw [interfaceCylinderPlaquetteProjection_liftOne]
          change p ∈ N
          exact hp⟩
      exact interfaceConnectedCarrierProjection (sectorEquiv s) N root

/-- Lift a label carrier to planar unit faces. In an auxiliary sector this uses one selected
covering representative for each quotient plaquette, retaining its face normal. -/
noncomputable def interfaceLiftedCarrierOf {C₀ : ℕ}
    (F : InterfaceContactFamily C₀) (sectorEquiv : F.Sector ≃ InterfaceMatchingSector)
    (auxiliaryPlaquetteEquiv : ∀ s,
      F.Plaquette (some s) ≃ InterfaceCylinderPlaquette (sectorEquiv s))
    (w : Option F.Sector) (x : F.Label w) : Set Bond := by
  classical
  cases w with
  | none => exact {b | ∃ p ∈ F.carrier none x, F.planarPlaquetteEquiv p = b}
  | some s =>
      let N := (F.carrier (some s) x).map (auxiliaryPlaquetteEquiv s).toEmbedding
      let p₀ : F.Plaquette (some s) := Classical.choose (F.carrier_nonempty (some s) x)
      have hp₀ : p₀ ∈ F.carrier (some s) x := Classical.choose_spec
        (F.carrier_nonempty (some s) x)
      let p : InterfaceCylinderPlaquette (sectorEquiv s) := auxiliaryPlaquetteEquiv s p₀
      have hp : p ∈ N := by simp [N, p, hp₀]
      let root : InterfaceCylinderLiftRoot (sectorEquiv s) N :=
        ⟨InterfaceCylinderPlaquette.liftOne (sectorEquiv s) p, by
          rw [interfaceCylinderPlaquetteProjection_liftOne]
          change p ∈ N
          exact hp⟩
      exact interfaceConnectedCarrierLift (sectorEquiv s) N root

/-- Every contact label has a nonempty one-lift carrier. In particular the auxiliary carrier is
not emptied by requiring invariance under all periods of `Γ_M`. -/
theorem interfaceLiftedCarrierOf_nonempty {C₀ : ℕ}
    (F : InterfaceContactFamily C₀) (sectorEquiv : F.Sector ≃ InterfaceMatchingSector)
    (auxiliaryPlaquetteEquiv : ∀ s,
      F.Plaquette (some s) ≃ InterfaceCylinderPlaquette (sectorEquiv s))
    (w : Option F.Sector) (x : F.Label w) :
    (interfaceLiftedCarrierOf F sectorEquiv auxiliaryPlaquetteEquiv w x).Nonempty := by
  cases w with
  | none =>
      obtain ⟨p, hp⟩ := F.carrier_nonempty none x
      exact ⟨F.planarPlaquetteEquiv p, ⟨p, hp, rfl⟩⟩
  | some s =>
      let p₀ : F.Plaquette (some s) := Classical.choose (F.carrier_nonempty (some s) x)
      have hp₀ : p₀ ∈ F.carrier (some s) x := Classical.choose_spec
        (F.carrier_nonempty (some s) x)
      let N := (F.carrier (some s) x).map (auxiliaryPlaquetteEquiv s).toEmbedding
      let p' := auxiliaryPlaquetteEquiv s p₀
      have hp' : p' ∈ N := by simp [N, p', hp₀]
      let root : InterfaceCylinderLiftRoot (sectorEquiv s) N :=
        ⟨InterfaceCylinderPlaquette.liftOne (sectorEquiv s) p', by
          rw [interfaceCylinderPlaquetteProjection_liftOne]
          change p' ∈ N
          exact hp'⟩
      refine ⟨InterfaceCylinderPlaquette.liftOne (sectorEquiv s) p', ?_⟩
      change InterfaceCylinderPlaquette.liftOne (sectorEquiv s) p' ∈
        interfaceConnectedCarrierLift (sectorEquiv s) N root
      change (∃ hb : interfaceCylinderPlaquetteProjection (sectorEquiv s)
        (InterfaceCylinderPlaquette.liftOne (sectorEquiv s) p') ∈ N,
        (interfaceCylinderLiftGraph (sectorEquiv s) N).Reachable root.val
          (InterfaceCylinderPlaquette.liftOne (sectorEquiv s) p'))
      refine ⟨?_, ?_⟩
      · rw [interfaceCylinderPlaquetteProjection_liftOne]
        exact hp'
      exact SimpleGraph.Reachable.refl _

/-- Labels whose projected carrier lies in the chosen connected component of a lifted pattern. -/
def InterfaceLabelsOverPattern {C₀ : ℕ} (F : InterfaceContactFamily C₀)
    (sector : F.Sector) (projectedCarrier : F.Label (some sector) → Set HexVertex)
    {L : AddSubgroup HexCoord} (P : TorusPartialMatching L) (root : P.liftSupport) :=
  {x : F.Label (some sector) // ∃ d : L,
    {v | ∃ u ∈ projectedCarrier x, v = translateHex d.val u} ⊆ P.liftComponent root}

/-- The finite planar labels whose projected carriers lie in the selected component of the
planar lift of a pattern (Definition 3.27 [`def:interface-perturbation`]). -/
def InterfacePlanarLabelsOverPattern {C₀ : ℕ} (F : InterfaceContactFamily C₀)
    {L : AddSubgroup HexCoord} (P : TorusPartialMatching L) (root : P.liftSupport) :=
  {x : F.Label none //
    {v | ∃ p ∈ F.carrier none x, v ∈ projectedPlaquetteTriangles (F.planarPlaquetteEquiv p)}
      ⊆ P.liftComponent root}

/-- The cubic translation selected by placing a projected carrier at period offset `d` from the
root face of the reference matching. `height` is the common anchored height: this formula
vertically re-anchors the matching at the root even when its canonical height there differs
(Definition 3.27 [`def:interface-perturbation`]). -/
noncomputable def interfaceAnchoredPeriodTranslation {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) (p : HexCoord) (height : ℤ)
    (d : L) : Cube :=
  matchingCube p height +
      (if M.val (blackVertex p) = 0 then 0
       else if M.val (blackVertex p) = 1 then unitVec 0 else unitVec 0 + unitVec 1) +
    matchingPeriodHom M d - matchingFaceCube M p

/-- Anchoring fixes the translation to the period-map image of the chosen component offset. -/
theorem interfaceAnchoredPeriodTranslation_eq_periodHom {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) (p : HexCoord) (height : ℤ)
    (hheight : matchingHeight M p = height) (d : L) :
    interfaceAnchoredPeriodTranslation M p height d = matchingPeriodHom M d := by
  unfold interfaceAnchoredPeriodTranslation
  have hroot : matchingCube p height +
      (if M.val (blackVertex p) = 0 then 0
       else if M.val (blackVertex p) = 1 then unitVec 0 else unitVec 0 + unitVec 1) =
      matchingFaceCube M p := by
    simp only [matchingFaceCube, hheight]
  rw [hroot]
  abel

/-- A label's 3D carrier in the chosen lifted component, normalized by re-anchoring the root face
to the common `height` and using the matching's period map (Definition 3.27 [`def:interface-perturbation`]).
The result is compared modulo translations from the component stabilizer. -/
noncomputable def interfaceAnchoredLiftedLabelCarrier {C₀ : ℕ}
    (F : InterfaceContactFamily C₀) (sectorEquiv : F.Sector ≃ InterfaceMatchingSector)
    (auxiliaryPlaquetteEquiv : ∀ s,
      F.Plaquette (some s) ≃ InterfaceCylinderPlaquette (sectorEquiv s))
    (n Θ₁ Θ₂ : ℕ+) (hn : 3 ≤ (n : ℕ))
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (P : TorusPartialMatching (diagonalLattice n Θ₁ Θ₂)) (root : P.liftSupport)
    (height : ℤ)
    (x : InterfaceLabelsOverPattern F
      (sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))
      (interfaceProjectedCarrierOf F sectorEquiv auxiliaryPlaquetteEquiv
        (some (sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)))) P root) :
    Set Bond := by
  classical
  exact interfaceTranslateBondSet
    (interfaceAnchoredPeriodTranslation
      (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M) root.val.1 height
      (Classical.choose x.2))
    (interfaceLiftedCarrierOf F sectorEquiv auxiliaryPlaquetteEquiv
      (some (sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))) x.1)

/-- The planar 3D carrier after anchoring the chosen component's root face at `height`; this is
the planar side of the `H_P = {0}` label correspondence (Definition 3.27 [`def:interface-perturbation`]). -/
noncomputable def interfaceAnchoredPlanarLabelCarrier {C₀ : ℕ}
    (F : InterfaceContactFamily C₀) (sectorEquiv : F.Sector ≃ InterfaceMatchingSector)
    (auxiliaryPlaquetteEquiv : ∀ s,
      F.Plaquette (some s) ≃ InterfaceCylinderPlaquette (sectorEquiv s))
    (n Θ₁ Θ₂ : ℕ+) (hn : 3 ≤ (n : ℕ))
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (P : TorusPartialMatching (diagonalLattice n Θ₁ Θ₂)) (root : P.liftSupport)
    (height : ℤ) (x : InterfacePlanarLabelsOverPattern F P root) : Set Bond := by
  classical
  exact interfaceTranslateBondSet
    (interfaceAnchoredPeriodTranslation
      (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M) root.val.1 height 0)
    (interfaceLiftedCarrierOf F sectorEquiv auxiliaryPlaquetteEquiv none x.1)

/-- Translate a planar triangle set by one diagonal vector. -/
def interfaceTranslateHexSet (d : HexCoord) (A : Set HexVertex) : Set HexVertex :=
  {v | ∃ u ∈ A, v = translateHex d u}

/-- The plaquette projection commutes with translating its cubic representative. -/
theorem projectedPlaquetteTriangles_translateBond (t : Cube) (b : Bond) :
    projectedPlaquetteTriangles (interfaceTranslateBond t b) =
      interfaceTranslateHexSet (diagProj t) (projectedPlaquetteTriangles b) := by
  ext v
  simp [projectedPlaquetteTriangles, interfaceTranslateBond, interfaceTranslateHexSet,
    plaquetteEdge_translate]

/-- The triangle projection of a connected carrier translates with its selected covering root. -/
theorem interfaceConnectedCarrierProjection_translate (S : InterfaceMatchingSector)
    (N : Finset (InterfaceCylinderPlaquette S))
    (root : InterfaceCylinderLiftRoot S N) {t : Cube} (ht : t ∈ S.periodLattice) :
    interfaceConnectedCarrierProjection S N
        ⟨interfaceTranslateBond t root.val, by
          rw [interfaceCylinderPlaquetteProjection_translate S ht]
          exact root.property⟩ =
      interfaceTranslateHexSet (diagProj t)
        (interfaceConnectedCarrierProjection S N root) := by
  let root' : InterfaceCylinderLiftRoot S N :=
    ⟨interfaceTranslateBond t root.val, by
      rw [interfaceCylinderPlaquetteProjection_translate S ht]
      exact root.property⟩
  have hcomp := interfaceConnectedCarrierLift_translate S N ht root
  change interfaceConnectedCarrierProjection S N root' = _
  ext v
  constructor
  · rintro ⟨b, hb, hv⟩
    rw [hcomp] at hb
    rcases hb with ⟨a, ha, rfl⟩
    change v ∈ (projectedPlaquetteTriangles (interfaceTranslateBond t a) : Set HexVertex) at hv
    rw [projectedPlaquetteTriangles_translateBond] at hv
    rcases hv with ⟨u, hu, hv⟩
    exact ⟨u, ⟨a, ha, hu⟩, hv⟩
  · rintro ⟨u, ⟨a, ha, hu⟩, rfl⟩
    refine ⟨interfaceTranslateBond t a, ?_, ?_⟩
    · rw [hcomp]
      exact ⟨a, ha, rfl⟩
    · change translateHex (diagProj t) u ∈
        (projectedPlaquetteTriangles (interfaceTranslateBond t a) : Set HexVertex)
      rw [projectedPlaquetteTriangles_translateBond]
      exact ⟨u, hu, rfl⟩

/-- The projections from any two root choices for a connected auxiliary carrier differ by one
physical diagonal period, uniformly over the entire carrier. -/
theorem interfaceConnectedCarrierProjection_rootChoice (S : InterfaceMatchingSector)
    (N : Finset (InterfaceCylinderPlaquette S))
    (hN : ((interfaceCylinderPlaquetteGraph S).induce (N : Set _)).Connected)
    (root₁ root₂ : InterfaceCylinderLiftRoot S N) :
    ∃ t ∈ S.periodLattice,
      interfaceConnectedCarrierProjection S N root₂ =
        interfaceTranslateHexSet (diagProj t)
          (interfaceConnectedCarrierProjection S N root₁) := by
  obtain ⟨t, ht, hcomp⟩ :=
    interfaceConnectedCarrierLift_unique_up_to_period_of_connected S N hN root₁ root₂
  refine ⟨t, ht, ?_⟩
  ext v
  constructor
  · rintro ⟨b, hb, hv⟩
    rw [hcomp] at hb
    rcases hb with ⟨a, ha, rfl⟩
    change v ∈ (projectedPlaquetteTriangles (interfaceTranslateBond t a) : Set HexVertex) at hv
    rw [projectedPlaquetteTriangles_translateBond] at hv
    rcases hv with ⟨u, hu, hv⟩
    exact ⟨u, ⟨a, ha, hu⟩, hv⟩
  · rintro ⟨u, ⟨a, ha, hu⟩, rfl⟩
    refine ⟨interfaceTranslateBond t a, ?_, ?_⟩
    · rw [hcomp]
      exact ⟨a, ha, rfl⟩
    · change translateHex (diagProj t) u ∈
        (projectedPlaquetteTriangles (interfaceTranslateBond t a) : Set HexVertex)
      rw [projectedPlaquetteTriangles_translateBond]
      exact ⟨u, hu, rfl⟩

/-- Translation composition on the triangle carrier. -/
theorem interfaceTranslateHex_add (d e : HexCoord) (v : HexVertex) :
    translateHex (d + e) v = translateHex d (translateHex e v) := by
  rcases v with ⟨p, b⟩
  simp only [translateHex]
  congr 1
  ext <;> simp <;> abel

/-- The label family over a pattern does not depend on translating the selected planar lift of
its projected carrier by a period in the physical diagonal lattice. -/
noncomputable def interfaceLabelsOverPattern_translateCarrier {C₀ : ℕ}
    (F : InterfaceContactFamily C₀) (sector : F.Sector)
    {L : AddSubgroup HexCoord} (P : TorusPartialMatching L) (root : P.liftSupport)
    (A B : F.Label (some sector) → Set HexVertex) (e : ∀ x, L)
    (hAB : ∀ x, B x = interfaceTranslateHexSet (e x).val (A x)) :
    InterfaceLabelsOverPattern F sector A P root ≃
      InterfaceLabelsOverPattern F sector B P root := by
  classical
  let forward : InterfaceLabelsOverPattern F sector A P root →
      InterfaceLabelsOverPattern F sector B P root := fun x => by
    let d := Classical.choose x.2
    refine ⟨x.1, ⟨d - e x.1, ?_⟩⟩
    have hd := Classical.choose_spec x.2
    intro v hv
    rcases hv with ⟨u, hu, huv⟩
    rw [hAB x.1] at hu
    rcases hu with ⟨u₀, hu₀, huEq⟩
    have htranslate :
        translateHex (d.val - (e x.1).val) (translateHex (e x.1).val u₀) =
          translateHex d.val u₀ := by
      rw [← interfaceTranslateHex_add]
      congr 1
      ext <;> simp <;> abel
    have hvalue : v = translateHex d.val u₀ := by
      calc
        v = translateHex (d.val - (e x.1).val) u := huv
        _ = translateHex (d.val - (e x.1).val)
            (translateHex (e x.1).val u₀) := by rw [huEq]
        _ = translateHex d.val u₀ := htranslate
    rw [hvalue]
    exact hd ⟨u₀, hu₀, rfl⟩
  let backward : InterfaceLabelsOverPattern F sector B P root →
      InterfaceLabelsOverPattern F sector A P root := fun x => by
    let d := Classical.choose x.2
    refine ⟨x.1, ⟨d + e x.1, ?_⟩⟩
    have hd := Classical.choose_spec x.2
    intro v hv
    rcases hv with ⟨u, hu, huv⟩
    have huB : translateHex (e x.1).val u ∈ B x.1 := by
      rw [hAB x.1]
      exact ⟨u, hu, rfl⟩
    have htranslate :
        translateHex (d.val + (e x.1).val) u =
          translateHex d.val (translateHex (e x.1).val u) := by
      exact interfaceTranslateHex_add d.val (e x.1).val u
    have hvalue : v = translateHex d.val (translateHex (e x.1).val u) := by
      calc
        v = translateHex (d + e x.1).val u := huv
        _ = translateHex (d.val + (e x.1).val) u := rfl
        _ = translateHex d.val (translateHex (e x.1).val u) := htranslate
    rw [hvalue]
    exact hd ⟨translateHex (e x.1).val u, huB, rfl⟩
  exact
    { toFun := forward
      invFun := backward
      left_inv := by
        intro x
        dsimp only [forward, backward]
        apply Subtype.ext
        rfl
      right_inv := by
        intro x
        dsimp only [forward, backward]
        apply Subtype.ext
        rfl }

/-- The projected label carrier on the diagonal torus. It is the quotient image of the same
single connected lift used by `interfaceProjectedCarrierOf`, not a union over all period lifts
(Definition 3.27 [`def:interface-perturbation`]). -/
def interfaceQuotientProjectedCarrierOf {C₀ : ℕ} (L : AddSubgroup HexCoord)
    (F : InterfaceContactFamily C₀) (sectorEquiv : F.Sector ≃ InterfaceMatchingSector)
    (auxiliaryPlaquetteEquiv : ∀ s,
      F.Plaquette (some s) ≃ InterfaceCylinderPlaquette (sectorEquiv s))
    (w : Option F.Sector) (x : F.Label w) : Set (QuotientHexVertex L) :=
  {q | ∃ v ∈ interfaceProjectedCarrierOf F sectorEquiv auxiliaryPlaquetteEquiv w x,
    q = quotientHex L v}

/-- A label whose selected single lift lies in the chosen component remains an actual element
of the pattern label family even when its component stabilizer `H_P` is trivial. This witness
case rules out the old orbit-saturation argument that forced `H_P = Γ_M`. -/
theorem interfaceLabelsOverPattern_nonempty_of_selectedLift {C₀ : ℕ}
    (F : InterfaceContactFamily C₀) (sector : F.Sector)
    (projectedCarrier : F.Label (some sector) → Set HexVertex)
    {L : AddSubgroup HexCoord} (P : TorusPartialMatching L) (root : P.liftSupport)
    (x : F.Label (some sector))
    (hx : projectedCarrier x ⊆ P.liftComponent root)
    (_htrivial : P.componentStabilizer root = ⊥) :
    Nonempty (InterfaceLabelsOverPattern F sector projectedCarrier P root) := by
  refine ⟨⟨x, 0, ?_⟩⟩
  intro v hv
  rcases hv with ⟨u, hu, huv⟩
  subst v
  simpa [translateHex] using hx hu

/-- A fixed projected plaquette used for the trivial-stabilizer example. -/
def trivialStabilizerExampleBond : Bond := ((0, 0, 0), 0)

abbrev trivialStabilizerExampleLattice : AddSubgroup HexCoord := ⊥

def trivialStabilizerExampleBlack : HexVertex := blackVertex (0, 0)

def trivialStabilizerExampleWhite : HexVertex :=
  lozengeNeighbor trivialStabilizerExampleBlack 0

def trivialStabilizerExampleBlackQ : QuotientHexVertex trivialStabilizerExampleLattice :=
  quotientHex trivialStabilizerExampleLattice trivialStabilizerExampleBlack

def trivialStabilizerExampleWhiteQ : QuotientHexVertex trivialStabilizerExampleLattice :=
  quotientHex trivialStabilizerExampleLattice trivialStabilizerExampleWhite

/-- The one-edge partial matching on the trivial period quotient used to exhibit a pattern
component with stabilizer `H_P = {0}`. -/
noncomputable def trivialStabilizerExamplePattern :
    TorusPartialMatching trivialStabilizerExampleLattice where
  labels := by
    classical
    exact {(trivialStabilizerExampleBlackQ, (0 : Fin 3)),
      (trivialStabilizerExampleWhiteQ, (0 : Fin 3))}
  unique_label := by
    classical
    intro v i j hi hj
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hi hj
    rcases hi with ⟨_, hi⟩ | ⟨_, hi⟩ <;>
      rcases hj with ⟨_, hj⟩ | ⟨_, hj⟩ <;> omega
  paired := by
    classical
    intro v i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hi
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · change (quotientNeighbor trivialStabilizerExampleLattice
        trivialStabilizerExampleBlackQ 0, (0 : Fin 3)) ∈
          {(trivialStabilizerExampleBlackQ, (0 : Fin 3)),
            (trivialStabilizerExampleWhiteQ, (0 : Fin 3))}
      have hq : quotientNeighbor trivialStabilizerExampleLattice
          trivialStabilizerExampleBlackQ 0 = trivialStabilizerExampleWhiteQ := by
        rw [trivialStabilizerExampleBlackQ, quotientNeighbor_mk]
        rfl
      rw [hq]
      simp [trivialStabilizerExampleBlackQ, trivialStabilizerExampleWhiteQ,
        trivialStabilizerExampleWhite]
    · change (quotientNeighbor trivialStabilizerExampleLattice
        (quotientNeighbor trivialStabilizerExampleLattice
          trivialStabilizerExampleBlackQ 0) 0, (0 : Fin 3)) ∈
          {(trivialStabilizerExampleBlackQ, (0 : Fin 3)),
            (trivialStabilizerExampleWhiteQ, (0 : Fin 3))}
      have hq : quotientNeighbor trivialStabilizerExampleLattice
          (quotientNeighbor trivialStabilizerExampleLattice
            trivialStabilizerExampleBlackQ 0) 0 = trivialStabilizerExampleBlackQ := by
        exact quotientNeighbor_involutive trivialStabilizerExampleLattice 0 _
      rw [hq]
      simp

theorem trivialStabilizerExample_black_mem_support :
    trivialStabilizerExampleBlackQ ∈ trivialStabilizerExamplePattern.support := by
  exact ⟨0, by simp [trivialStabilizerExamplePattern]⟩

theorem trivialStabilizerExample_white_mem_support :
    trivialStabilizerExampleWhiteQ ∈ trivialStabilizerExamplePattern.support := by
  exact ⟨0, by simp [trivialStabilizerExamplePattern]⟩

/-- A root in the selected lifted component of the one-edge example. -/
def trivialStabilizerExampleRoot :
    trivialStabilizerExamplePattern.liftSupport :=
  ⟨trivialStabilizerExampleBlack,
    trivialStabilizerExample_black_mem_support⟩

theorem trivialStabilizerExample_white_in_liftComponent :
    trivialStabilizerExampleWhite ∈
      trivialStabilizerExamplePattern.liftComponent trivialStabilizerExampleRoot := by
  have hw : trivialStabilizerExampleWhite ∈ trivialStabilizerExamplePattern.liftSupport :=
    by
      change quotientHex trivialStabilizerExampleLattice trivialStabilizerExampleWhite ∈
        trivialStabilizerExamplePattern.support
      exact trivialStabilizerExample_white_mem_support
  have hadj : honeycomb.Adj trivialStabilizerExampleBlack trivialStabilizerExampleWhite := by
    change honeycomb.Adj (blackVertex (0, 0))
      (whiteVertex (honeycombNeighborCoord (0, 0) 0))
    exact (honeycomb_adj_black_iff (0, 0) _).2 ⟨0, rfl⟩
  refine ⟨hw, ?_⟩
  change (honeycomb.induce trivialStabilizerExamplePattern.liftSupport).Reachable
    trivialStabilizerExampleRoot ⟨trivialStabilizerExampleWhite, hw⟩
  have hstep : (honeycomb.induce trivialStabilizerExamplePattern.liftSupport).Adj
      trivialStabilizerExampleRoot ⟨trivialStabilizerExampleWhite, hw⟩ := hadj
  exact hstep.reachable

/-- A simple countable contact family with one actual plaquette as its carrier. Its projection
contains both endpoints of the one-edge pattern above (eq. (3.27) [`eq:interface-contact-functional`]). -/
def trivialStabilizerExampleFamily : InterfaceContactFamily 1 where
  Sector := Unit
  Plaquette := fun _ => Bond
  Label := fun _ => PUnit
  countableLabel := by intro; infer_instance
  graph := fun _ => interfacePlaquetteGraph
  planarPlaquetteEquiv := Equiv.refl _
  planarGraph_matches := by intro p q; rfl
  carrier := fun _ _ => {trivialStabilizerExampleBond}
  mass := fun _ _ => 1
  coefficient := fun _ _ => 0
  mass_pos := by intro; simp
  carrier_nonempty := by intro; simp
  carrier_connected := by
    intro w x
    classical
    let S : Set Bond := (({trivialStabilizerExampleBond} : Finset Bond) : Set Bond)
    letI : Nonempty {b : Bond // b ∈ S} :=
      ⟨⟨trivialStabilizerExampleBond, by simp [S]⟩⟩
    letI : Subsingleton {b : Bond // b ∈ S} :=
      ⟨fun b b' => Subtype.ext (by
        have hb : b.val = trivialStabilizerExampleBond := by simpa [S] using b.property
        have hb' : b'.val = trivialStabilizerExampleBond := by simpa [S] using b'.property
        exact hb.trans hb'.symm)⟩
    have hc : (interfacePlaquetteGraph.induce S).Connected :=
      SimpleGraph.Connected.of_subsingleton
    simpa [S] using hc
  carrier_size_le := by intro; simp

/-- The actual projected carrier of the example label. -/
def trivialStabilizerExampleProjectedCarrier (_ : PUnit) : Set HexVertex :=
  projectedPlaquetteTriangles trivialStabilizerExampleBond

private theorem trivialStabilizerExample_projectedCarrier_subset :
    trivialStabilizerExampleProjectedCarrier PUnit.unit ⊆
      trivialStabilizerExamplePattern.liftComponent trivialStabilizerExampleRoot := by
  intro v hv
  have hvb : v ∈ projectedPlaquetteTriangles trivialStabilizerExampleBond := hv
  simp only [projectedPlaquetteTriangles, trivialStabilizerExampleBond,
    plaquetteEdge, diagProj, Finset.mem_insert, Finset.mem_singleton] at hvb
  rcases hvb with rfl | rfl
  · refine ⟨trivialStabilizerExampleRoot.property, ?_⟩
    change (honeycomb.induce trivialStabilizerExamplePattern.liftSupport).Reachable
      trivialStabilizerExampleRoot trivialStabilizerExampleRoot
    exact SimpleGraph.Reachable.refl _
  · exact trivialStabilizerExample_white_in_liftComponent

/-- Concrete non-vacuity witness for the `H_P = {0}` branch of the label-lifting clause:
the one-edge pattern has trivial component stabilizer, while the one-label family contains a
label whose genuine projected plaquette lies in that component (Definition 3.27 [`def:interface-perturbation`]). -/
theorem interfaceLabelsOverPattern_nonempty_trivialStabilizer_example :
    trivialStabilizerExamplePattern.componentStabilizer trivialStabilizerExampleRoot = ⊥ ∧
      Nonempty (InterfaceLabelsOverPattern trivialStabilizerExampleFamily ()
        trivialStabilizerExampleProjectedCarrier trivialStabilizerExamplePattern
        trivialStabilizerExampleRoot) := by
  constructor
  · apply AddSubgroup.ext
    intro t
    letI : Subsingleton trivialStabilizerExampleLattice := by infer_instance
    have ht : t = 0 := Subsingleton.elim t 0
    constructor
    · intro _
      simpa [ht]
    · intro _
      subst t
      exact (trivialStabilizerExamplePattern.componentStabilizer
        trivialStabilizerExampleRoot).zero_mem
  · refine ⟨⟨PUnit.unit, 0, ?_⟩⟩
    intro v hv
    rcases hv with ⟨u, hu, huv⟩
    subst v
    simpa [translateHex] using trivialStabilizerExample_projectedCarrier_subset hu

/-- The trivial-stabilizer example carries a concrete nonempty label with the advertised unit
mass, zero coefficient, and one-plaquette carrier (Definition 3.27 [`def:interface-perturbation`]). -/
theorem trivialStabilizerExample_label_values :
    ∃ x : InterfaceLabelsOverPattern trivialStabilizerExampleFamily ()
        trivialStabilizerExampleProjectedCarrier trivialStabilizerExamplePattern
        trivialStabilizerExampleRoot,
      trivialStabilizerExampleFamily.carrier (some ()) x.1 =
          {trivialStabilizerExampleBond} ∧
        trivialStabilizerExampleFamily.mass (some ()) x.1 = 1 ∧
        trivialStabilizerExampleFamily.coefficient (some ()) x.1 = 0 := by
  obtain ⟨x⟩ := (interfaceLabelsOverPattern_nonempty_trivialStabilizer_example).2
  refine ⟨x, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · rfl

/-- Translation of an actual planar or auxiliary plaquette. In the plane it translates the
bond base; in a cylinder it adds the class of the cube translation in `ℤ³/Γ_M`. -/
noncomputable def interfacePlaquetteTranslate {C₀ : ℕ} (F : InterfaceContactFamily C₀)
    (sectorEquiv : F.Sector ≃ InterfaceMatchingSector)
    (auxiliaryPlaquetteEquiv : ∀ s,
      F.Plaquette (some s) ≃ InterfaceCylinderPlaquette (sectorEquiv s))
    (w : Option F.Sector) (d : Cube) (p : F.Plaquette w) : F.Plaquette w := by
  cases w with
  | none =>
      exact F.planarPlaquetteEquiv.symm
        ((F.planarPlaquetteEquiv p).1 + d, (F.planarPlaquetteEquiv p).2)
  | some s =>
      exact (auxiliaryPlaquetteEquiv s).symm
        (((auxiliaryPlaquetteEquiv s p).1),
          (auxiliaryPlaquetteEquiv s p).2 + QuotientAddGroup.mk d)

/-- Translation covariance of the contact labels. The plaquette action is fixed by translation
of the actual planar bond or quotient-cylinder face, so an identity action cannot satisfy the
carrier law for a non-translation-invariant carrier (Definition 3.27 [`def:interface-perturbation`]). -/
structure InterfaceContactTranslation {C₀ : ℕ} (F : InterfaceContactFamily C₀)
    (sectorEquiv : F.Sector ≃ InterfaceMatchingSector)
    (auxiliaryPlaquetteEquiv : ∀ s,
      F.Plaquette (some s) ≃ InterfaceCylinderPlaquette (sectorEquiv s)) where
  shiftLabel : ∀ w, Cube → F.Label w → F.Label w
  shiftLabel_zero : ∀ w x, shiftLabel w 0 x = x
  shiftLabel_add : ∀ w d e x,
    shiftLabel w (d + e) x = shiftLabel w d (shiftLabel w e x)
  carrier_shift : ∀ w d x p,
    p ∈ F.carrier w (shiftLabel w d x) ↔
      ∃ q ∈ F.carrier w x, p = interfacePlaquetteTranslate F sectorEquiv
        auxiliaryPlaquetteEquiv w d q
  mass_shift : ∀ w d x, F.mass w (shiftLabel w d x) = F.mass w x
  coefficient_shift : ∀ w d x,
    F.coefficient w (shiftLabel w d x) = F.coefficient w x

/-- The canonical quotient equivalence induced by equality of two period lattices. -/
def interfaceCylinderPeriodEquiv {L L' : AddSubgroup Cube} (h : L = L') :
    Cube ⧸ L ≃ Cube ⧸ L' := by
  rw [← h]

/-- Composing canonical period-quotient equivalences corresponds to composing the subgroup
equalities. -/
theorem interfaceCylinderPeriodEquiv_trans {L L' L'' : AddSubgroup Cube}
    (h : L = L') (h' : L' = L'') :
    (interfaceCylinderPeriodEquiv h).trans (interfaceCylinderPeriodEquiv h') =
      interfaceCylinderPeriodEquiv (h.trans h') := by
  cases h
  cases h'
  rfl

/-- The canonical plaquette equivalence of two presentations of the same cylinder. -/
noncomputable def interfaceCylinderPlaquetteEquivOfPeriodEq (S S' : InterfaceMatchingSector)
    (h : S.periodLattice = S'.periodLattice) :
    InterfaceCylinderPlaquette S ≃ InterfaceCylinderPlaquette S' :=
  Equiv.prodCongr (Equiv.refl _) (interfaceCylinderPeriodEquiv h)

/-- Identify label plaquettes from two matching sectors through their common cylinder whenever
their period lattices agree. The equivalence is canonical: it is the identity on
`Fin 3 × (Cube ⧸ Γ)` transported across the two family plaquette equivalences. -/
noncomputable def interfaceSameCylinderPlaquetteEquiv {C₀ : ℕ} (F : InterfaceContactFamily C₀)
    (sectorEquiv : F.Sector ≃ InterfaceMatchingSector)
    (auxiliaryPlaquetteEquiv : ∀ s,
      F.Plaquette (some s) ≃ InterfaceCylinderPlaquette (sectorEquiv s))
    (s s' : F.Sector)
    (h : (sectorEquiv s).periodLattice = (sectorEquiv s').periodLattice) :
    F.Plaquette (some s) ≃ F.Plaquette (some s') := by
  exact (auxiliaryPlaquetteEquiv s).trans
    ((interfaceCylinderPlaquetteEquivOfPeriodEq (sectorEquiv s) (sectorEquiv s') h).trans
      (auxiliaryPlaquetteEquiv s').symm)

/-- Data for an admissible contact perturbation
(Definition 3.27 [`def:interface-perturbation`]).  `family` contains one countable planar label family
and one countable family for every auxiliary sector.  The sector equivalence makes that
quantification range over every torus matching, hence every `Γ_M`.  Activities, carriers,
masses, and coefficients are fields independent of temperature and auxiliary dimer weights.
`labelLift` implements the source's bijection after fixing a reference height on a connected
component of a lifted partial matching. `planarLabelLift` separately records the `H_P = {0}`
correspondence with finite planar labels, including the full anchored carrier and its mass and
coefficient (Definition 3.27 [`def:interface-perturbation`]). -/
structure InterfacePerturbation (C₀ : ℕ) where
  family : InterfaceContactFamily C₀
  sectorEquiv : family.Sector ≃ InterfaceMatchingSector
  /-- Auxiliary plaquettes are faces over the actual quotient by the period lattice
  `Γ_M`, rather than a separate free carrier. -/
  auxiliaryPlaquetteEquiv : ∀ s,
    family.Plaquette (some s) ≃ InterfaceCylinderPlaquette (sectorEquiv s)
  /-- Connectivity in an auxiliary sector uses the quotient of the plaquette adjacency. -/
  auxiliaryGraph_matches : ∀ s p q,
    (family.graph (some s)).Adj p q ↔
      (interfaceCylinderPlaquetteGraph (sectorEquiv s)).Adj
        (auxiliaryPlaquetteEquiv s p) (auxiliaryPlaquetteEquiv s q)
  normC : ℝ
  normC_pos : 0 < normC
  normc : ℝ
  normc_pos : 0 < normc
  threshold : ℝ
  threshold_pos : 0 < threshold
  contactNorm : interfaceContactNorm normC normc threshold family
  translation : InterfaceContactTranslation family sectorEquiv auxiliaryPlaquetteEquiv
  /-- A contact family is attached to the cylinder `ℤ³/Γ`, not to a matching used to name
  that cylinder. This equivalence identifies label types for every pair of sectors with the
  same period lattice. -/
  sameCylinder : ∀ (s s' : family.Sector)
    (h : (sectorEquiv s).periodLattice = (sectorEquiv s').periodLattice),
    family.Label (some s) ≃ family.Label (some s')
  /-- The identified cylinder labels have the same carrier after transport through the
  canonical plaquette equivalence. -/
  sameCylinder_carrier : ∀ (s s' : family.Sector)
    (h : (sectorEquiv s).periodLattice = (sectorEquiv s').periodLattice)
    (x : family.Label (some s)) (p : family.Plaquette (some s')),
    p ∈ family.carrier (some s') (sameCylinder s s' h x) ↔
      ∃ q ∈ family.carrier (some s) x,
        p = interfaceSameCylinderPlaquetteEquiv family sectorEquiv
          auxiliaryPlaquetteEquiv s s' h q
  /-- Mass is a property of the cylinder label, independent of its matching reference. -/
  sameCylinder_mass : ∀ (s s' : family.Sector)
    (h : (sectorEquiv s).periodLattice = (sectorEquiv s').periodLattice)
    (x : family.Label (some s)),
    family.mass (some s') (sameCylinder s s' h x) = family.mass (some s) x
  /-- The contact coefficient is a property of the cylinder label, independent of its
  matching reference. -/
  sameCylinder_coefficient : ∀ (s s' : family.Sector)
    (h : (sectorEquiv s).periodLattice = (sectorEquiv s').periodLattice)
    (x : family.Label (some s)),
    family.coefficient (some s') (sameCylinder s s' h x) =
      family.coefficient (some s) x
  /-- Identifying a cylinder label commutes with the source cube-translation action. -/
  sameCylinder_shiftLabel : ∀ (s s' : family.Sector)
    (h : (sectorEquiv s).periodLattice = (sectorEquiv s').periodLattice)
    (d : Cube) (x : family.Label (some s)),
    sameCylinder s s' h (translation.shiftLabel (some s) d x) =
      translation.shiftLabel (some s') d (sameCylinder s s' h x)
  labelLift : ∀ (n Θ₁ Θ₂ : ℕ+) (hn : 3 ≤ (n : ℕ))
    (M N : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)),
    (P : TorusPartialMatching (diagonalLattice n Θ₁ Θ₂)) →
    ((quotientHoneycomb (diagonalLattice n Θ₁ Θ₂)).induce P.support).Connected →
    P.ContainedIn (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M) →
    P.ContainedIn (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn N) → (root : P.liftSupport) →
    (height : ℤ) →
    InterfaceLabelsOverPattern family (sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))
      (interfaceProjectedCarrierOf family sectorEquiv auxiliaryPlaquetteEquiv
        (some (sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)))) P root ≃
    InterfaceLabelsOverPattern family (sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn N))
      (interfaceProjectedCarrierOf family sectorEquiv auxiliaryPlaquetteEquiv
        (some (sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn N)))) P root
  /-- The label correspondence preserves the connected 3D carrier after both matchings are
  re-anchored to the same root height, modulo the common period-map image of `H_P`. The second
  conjunct records that the two period maps agree on this stabilizer, by `periodMapStabilizer`
  (Definition 3.27 [`def:interface-perturbation`]). -/
  labelLift_carrier : ∀ (n Θ₁ Θ₂ : ℕ+) (hn : 3 ≤ (n : ℕ))
    (M N : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (P : TorusPartialMatching (diagonalLattice n Θ₁ Θ₂))
    (hconn : ((quotientHoneycomb (diagonalLattice n Θ₁ Θ₂)).induce P.support).Connected)
    (hM : P.ContainedIn (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M))
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn N))
    (root : P.liftSupport) (height : ℤ)
    (x : InterfaceLabelsOverPattern family
      (sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))
      (interfaceProjectedCarrierOf family sectorEquiv auxiliaryPlaquetteEquiv
        (some (sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)))) P root),
    ∃ h : P.componentStabilizer root,
      interfaceAnchoredLiftedLabelCarrier family sectorEquiv auxiliaryPlaquetteEquiv
        n Θ₁ Θ₂ hn N P root height
        (labelLift n Θ₁ Θ₂ hn M N P hconn hM hN root height x) =
          interfaceTranslateBondSet
            (matchingPeriodHom (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M) h.val)
            (interfaceAnchoredLiftedLabelCarrier family sectorEquiv auxiliaryPlaquetteEquiv
              n Θ₁ Θ₂ hn M P root height x) ∧
        matchingPeriodHom (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M) h.val =
          matchingPeriodHom (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn N) h.val
  labelLift_mass : ∀ (n Θ₁ Θ₂ : ℕ+) (hn : 3 ≤ (n : ℕ))
    (M N : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (P : TorusPartialMatching (diagonalLattice n Θ₁ Θ₂))
    (hconn : ((quotientHoneycomb (diagonalLattice n Θ₁ Θ₂)).induce P.support).Connected)
    (hM : P.ContainedIn (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M))
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn N))
    (root : P.liftSupport) (height : ℤ)
    (x : InterfaceLabelsOverPattern family
      (sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))
      (interfaceProjectedCarrierOf family sectorEquiv auxiliaryPlaquetteEquiv
        (some (sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)))) P root),
    family.mass (some (sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))) x.1 =
      family.mass (some (sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn N)))
        (labelLift n Θ₁ Θ₂ hn M N P hconn hM hN root height x).1
  labelLift_coefficient : ∀ (n Θ₁ Θ₂ : ℕ+) (hn : 3 ≤ (n : ℕ))
    (M N : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (P : TorusPartialMatching (diagonalLattice n Θ₁ Θ₂))
    (hconn : ((quotientHoneycomb (diagonalLattice n Θ₁ Θ₂)).induce P.support).Connected)
    (hM : P.ContainedIn (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M))
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn N))
    (root : P.liftSupport) (height : ℤ)
    (x : InterfaceLabelsOverPattern family
      (sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))
      (interfaceProjectedCarrierOf family sectorEquiv auxiliaryPlaquetteEquiv
        (some (sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)))) P root),
    family.coefficient (some (sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))) x.1 =
      family.coefficient (some (sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn N)))
        (labelLift n Θ₁ Θ₂ hn M N P hconn hM hN root height x).1
  /-- When the lifted pattern component has trivial period stabilizer, its anchored cylinder
  labels are exactly the finite planar labels on that component (Definition 3.27 [`def:interface-perturbation`]). This separately records the source's planar clause; it is not inferred from the
  matching-to-matching transport above. -/
  planarLabelLift : ∀ (n Θ₁ Θ₂ : ℕ+) (hn : 3 ≤ (n : ℕ))
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (P : TorusPartialMatching (diagonalLattice n Θ₁ Θ₂))
    (hconn : ((quotientHoneycomb (diagonalLattice n Θ₁ Θ₂)).induce P.support).Connected)
    (hM : P.ContainedIn (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M))
    (root : P.liftSupport) (height : ℤ)
    (htrivial : P.componentStabilizer root = ⊥),
    InterfaceLabelsOverPattern family
      (sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))
      (interfaceProjectedCarrierOf family sectorEquiv auxiliaryPlaquetteEquiv
        (some (sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)))) P root ≃
    InterfacePlanarLabelsOverPattern family P root
  /-- The trivial-stabilizer correspondence preserves the full anchored 3D carrier, hence the
  label's relative heights (Definition 3.27 [`def:interface-perturbation`]). -/
  planarLabelLift_carrier : ∀ (n Θ₁ Θ₂ : ℕ+) (hn : 3 ≤ (n : ℕ))
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (P : TorusPartialMatching (diagonalLattice n Θ₁ Θ₂))
    (hconn : ((quotientHoneycomb (diagonalLattice n Θ₁ Θ₂)).induce P.support).Connected)
    (hM : P.ContainedIn (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M))
    (root : P.liftSupport) (height : ℤ)
    (htrivial : P.componentStabilizer root = ⊥)
    (x : InterfaceLabelsOverPattern family
      (sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))
      (interfaceProjectedCarrierOf family sectorEquiv auxiliaryPlaquetteEquiv
        (some (sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)))) P root),
    interfaceAnchoredLiftedLabelCarrier family sectorEquiv auxiliaryPlaquetteEquiv
      n Θ₁ Θ₂ hn M P root height x =
      interfaceAnchoredPlanarLabelCarrier family sectorEquiv auxiliaryPlaquetteEquiv
        n Θ₁ Θ₂ hn M P root height
        (planarLabelLift n Θ₁ Θ₂ hn M P hconn hM root height htrivial x)
  /-- The planar correspondence preserves the source mass and coefficient. -/
  planarLabelLift_mass : ∀ (n Θ₁ Θ₂ : ℕ+) (hn : 3 ≤ (n : ℕ))
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (P : TorusPartialMatching (diagonalLattice n Θ₁ Θ₂))
    (hconn : ((quotientHoneycomb (diagonalLattice n Θ₁ Θ₂)).induce P.support).Connected)
    (hM : P.ContainedIn (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M))
    (root : P.liftSupport) (height : ℤ)
    (htrivial : P.componentStabilizer root = ⊥)
    (x : InterfaceLabelsOverPattern family
      (sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))
      (interfaceProjectedCarrierOf family sectorEquiv auxiliaryPlaquetteEquiv
        (some (sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)))) P root),
    family.mass (some (sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))) x.1 =
      family.mass none
        (planarLabelLift n Θ₁ Θ₂ hn M P hconn hM root height htrivial x).1
  planarLabelLift_coefficient : ∀ (n Θ₁ Θ₂ : ℕ+) (hn : 3 ≤ (n : ℕ))
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (P : TorusPartialMatching (diagonalLattice n Θ₁ Θ₂))
    (hconn : ((quotientHoneycomb (diagonalLattice n Θ₁ Θ₂)).induce P.support).Connected)
    (hM : P.ContainedIn (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M))
    (root : P.liftSupport) (height : ℤ)
    (htrivial : P.componentStabilizer root = ⊥)
    (x : InterfaceLabelsOverPattern family
      (sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))
      (interfaceProjectedCarrierOf family sectorEquiv auxiliaryPlaquetteEquiv
        (some (sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)))) P root),
    family.coefficient (some (sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))) x.1 =
      family.coefficient none
        (planarLabelLift n Θ₁ Θ₂ hn M P hconn hM root height htrivial x).1

/-- The projected carrier determined by a perturbation's plaquette carrier. -/
noncomputable def InterfacePerturbation.projectedCarrier {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (w : Option U.family.Sector)
    (x : U.family.Label w) : Set HexVertex :=
  interfaceProjectedCarrierOf U.family U.sectorEquiv U.auxiliaryPlaquetteEquiv w x

/-- The triangle image of an individual reference plaquette, obtained from its actual covering face. Auxiliary plaques use one representative of the quotient face; labels use the
connected carrier projection above (Definition 3.27 [`def:interface-perturbation`]). -/
noncomputable def InterfacePerturbation.projectedPlaquetteTriangles {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (w : Option U.family.Sector)
    (p : U.family.Plaquette w) : Set HexVertex := by
  cases w with
  | none => exact (TiltedIsing.Impl.Interface.projectedPlaquetteTriangles
      (U.family.planarPlaquetteEquiv p) : Set HexVertex)
  | some s =>
      exact (TiltedIsing.Impl.Interface.projectedPlaquetteTriangles
        (InterfaceCylinderPlaquette.liftOne (U.sectorEquiv s)
          (U.auxiliaryPlaquetteEquiv s p)) : Set HexVertex)

/-- The lifted carrier determined by a perturbation's plaquette carrier. -/
noncomputable def InterfacePerturbation.liftedCarrier {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (w : Option U.family.Sector)
    (x : U.family.Label w) : Set Bond :=
  interfaceLiftedCarrierOf U.family U.sectorEquiv U.auxiliaryPlaquetteEquiv w x

/-- The anchor norm in an admissible perturbation applies uniformly to every auxiliary period
lattice and also to its planar family (Definition 3.27 [`def:interface-perturbation`]). -/
theorem InterfacePerturbation.contactNormBound {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (t : ℝ) (ht : U.threshold ≤ t) :
    ∀ (w : Option U.family.Sector) (p : U.family.Plaquette w),
      anchoredContactLoad U.family t w p ≤
        ENNReal.ofReal (U.normC * Real.exp (-U.normc * t)) :=
  U.contactNorm t ht

end TiltedIsing.Impl.Interface

end
