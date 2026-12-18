-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelPeriodicLift

import Mathlib.Tactic

/-! # Pointwise local periodicity for contour adjacency

See the proof of Proposition 6.25 [`prop:ising-contour-kernel`]. The quotient adjacency is handled on each pair of bonds:
when every period-shifted neighbor representative stays in the retained local region, injectivity
of the quotient map rules out a nonzero period shift. This gives the direct local compatibility
transport used with the restricted-gas carrier equivalence.
-/

@[expose] public section
noncomputable section

open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.ContourGas

namespace TiltedIsing.Impl.Ising

private theorem inPeriodLattice_add_pointwise (n Θ₁ Θ₂ : ℕ+)
    {u v : Cube} (hu : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ u)
    (hv : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ v) :
    TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (u + v) := by
  rcases hu with ⟨a, b, rfl⟩
  rcases hv with ⟨c, d, rfl⟩
  refine ⟨a + c, b + d, ?_⟩
  ext <;> simp <;> ring

private theorem plaquetteAdj_translate_pointwise (δ : Cube) {b b' : Bond}
    (h : TiltedIsing.PlaquetteAdj b b') :
    TiltedIsing.PlaquetteAdj (translateBond δ b) (translateBond δ b') := by
  rcases h with ⟨hne, c, i, j, hij, hb, hb'⟩
  refine ⟨?_, c + δ, i, j, hij, ?_, ?_⟩
  · intro he
    apply hne
    have hbase : b.1 = b'.1 := by
      have this := congrArg Prod.fst he
      change b.1 + δ = b'.1 + δ at this
      exact add_right_cancel this
    have hdir : b.2 = b'.2 := by
      simpa [translateBond] using congrArg Prod.snd he
    exact Prod.ext hbase hdir
  · rcases hb with hb | hb | hb | hb <;>
      subst b <;> simp [translateBond, add_assoc, add_comm, add_left_comm]
  · rcases hb' with hb' | hb' | hb' | hb' <;>
      subst b' <;> simp [translateBond, add_assoc, add_comm, add_left_comm]

private theorem matchingCylinderProject_translate
    {L : AddSubgroup Cube} (δ : Cube) (hδ : δ ∈ L) (b : Bond) :
    MatchingCylinder.project L (translateBond δ b) = MatchingCylinder.project L b := by
  apply Prod.ext
  · apply QuotientAddGroup.eq_iff_sub_mem.mpr
    simpa [translateBond] using hδ
  · rfl

private theorem quotientPeriod_to_inPeriod
    (n Θ₁ Θ₂ : ℕ+) {L : AddSubgroup Cube}
    (hΓ : ∀ δ, δ ∈ L ↔ TiltedIsing.InPeriodLattice n Θ₁ Θ₂ δ)
    {δ : Cube} (hδ : δ ∈ L) : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ δ :=
  (hΓ δ).mp hδ

private theorem inPeriod_to_quotientPeriod
    (n Θ₁ Θ₂ : ℕ+) {L : AddSubgroup Cube}
    (hΓ : ∀ δ, δ ∈ L ↔ TiltedIsing.InPeriodLattice n Θ₁ Θ₂ δ)
    {δ : Cube} (hδ : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ δ) : δ ∈ L :=
  (hΓ δ).mpr hδ

/-- The matching-cylinder pointwise shared-edge relation is the period-translate relation used
by the source contour gas. This identifies the two existential lift formulations directly, without
constructing a graph isomorphism. -/
theorem matchingCylinderAdjacent_iff_periodicLift
    {L : AddSubgroup Cube} (n Θ₁ Θ₂ : ℕ+)
    (hΓ : ∀ δ, δ ∈ L ↔ TiltedIsing.InPeriodLattice n Θ₁ Θ₂ δ)
    (b b' : Bond) :
    MatchingCylinder.Adjacent L (MatchingCylinder.project L b)
        (MatchingCylinder.project L b') ↔ CylinderPlaquetteAdj n Θ₁ Θ₂ b b' := by
  constructor
  · rintro ⟨a, a', ha, ha', hadj⟩
    have hbaseA : (QuotientAddGroup.mk a.1 : MatchingCylinder.CubeClass L) =
        QuotientAddGroup.mk b.1 := congrArg Prod.fst ha
    have hbaseA' : (QuotientAddGroup.mk a'.1 : MatchingCylinder.CubeClass L) =
        QuotientAddGroup.mk b'.1 := congrArg Prod.fst ha'
    let δ₁ : Cube := a.1 - b.1
    let δ₂ : Cube := a'.1 - b'.1
    have hδ₁L : δ₁ ∈ L := by
      exact QuotientAddGroup.eq_iff_sub_mem.mp (by simpa [δ₁] using hbaseA)
    have hδ₂L : δ₂ ∈ L := by
      exact QuotientAddGroup.eq_iff_sub_mem.mp (by simpa [δ₂] using hbaseA')
    have hδ₁ : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ δ₁ :=
      quotientPeriod_to_inPeriod n Θ₁ Θ₂ hΓ hδ₁L
    have hδ₂ : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ δ₂ :=
      quotientPeriod_to_inPeriod n Θ₁ Θ₂ hΓ hδ₂L
    have hshift : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (δ₂ - δ₁) := by
      have hneg := TiltedIsing.Impl.Erasure.inPeriodLattice_neg n Θ₁ Θ₂ hδ₁
      have hadd := inPeriodLattice_add_pointwise n Θ₁ Θ₂ hδ₂ hneg
      simpa [sub_eq_add_neg] using hadd
    have hrepA : a = translateBond δ₁ b := by
      apply Prod.ext
      · change a.1 = b.1 + δ₁
        dsimp [δ₁]
        abel
      · have hdir : a.2 = b.2 := by
          simpa [MatchingCylinder.project] using congrArg Prod.snd ha
        simpa [translateBond] using hdir
    have hrepA' : a' = translateBond δ₂ b' := by
      apply Prod.ext
      · change a'.1 = b'.1 + δ₂
        dsimp [δ₂]
        abel
      · have hdir : a'.2 = b'.2 := by
          simpa [MatchingCylinder.project] using congrArg Prod.snd ha'
        simpa [translateBond] using hdir
    have htrans := plaquetteAdj_translate_pointwise (-δ₁) hadj
    have hcancelA : translateBond (-δ₁) a = b := by
      rw [hrepA]
      apply Prod.ext
      · dsimp [translateBond]
        abel
      · rfl
    have hcancelA' : translateBond (-δ₁) a' = translateBond (δ₂ - δ₁) b' := by
      rw [hrepA']
      apply Prod.ext
      · dsimp [translateBond]
        abel
      · rfl
    rw [hcancelA, hcancelA'] at htrans
    exact ⟨δ₂ - δ₁, hshift, htrans⟩
  · rintro ⟨δ, hδ, hadj⟩
    have hδL := inPeriod_to_quotientPeriod n Θ₁ Θ₂ hΓ hδ
    refine ⟨b, translateBond δ b', rfl, ?_, hadj⟩
    exact matchingCylinderProject_translate δ hδL b'

/-- The base-cube radius-two neighborhood needed for one shared-edge test. The explicit radius
is inherited from `PlaquetteAdj`'s four faces of one elementary square. -/
def plaquetteAdjacencyBaseNeighborhood (S : Set Cube) : Set Cube :=
  {x | ∃ y ∈ S, TiltedIsing.Impl.Ising.cubeL1Distance y x ≤ 2}

/-- A shared-edge witness lies in the radius-two base neighborhood of its first face. -/
theorem plaquetteAdj_target_mem_baseNeighborhood {b b' : Bond}
    (h : TiltedIsing.PlaquetteAdj b b') :
    b'.1 ∈ plaquetteAdjacencyBaseNeighborhood {b.1} := by
  exact ⟨b.1, by simp, plaquetteAdj_base_l1_le_two h⟩

/-- The base cubes of two plaquettes sharing a dual edge differ by at most one in each
coordinate. This sharper, pointwise bound lets the local quotient argument use the retained
unit neighborhood of a contour anchor. -/
theorem plaquetteAdj_base_distanceWithin_one {b b' : Bond}
    (h : TiltedIsing.PlaquetteAdj b b') : planarDistanceWithin b.1 b'.1 1 := by
  rcases h with ⟨_, c, i, j, hij, hb, hb'⟩
  rcases hb with hb | hb | hb | hb <;> subst b
  all_goals
    rcases hb' with hb' | hb' | hb' | hb' <;> subst b'
    all_goals
      fin_cases i <;> fin_cases j <;>
        norm_num [planarDistanceWithin, TiltedIsing.unitVec]

/-- Local injectivity identifies equality of quotient plaquettes with equality of their planar
bond representatives (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem sameCylinderPlaquette_iff_eq_of_local_injective
    {L : AddSubgroup Cube} (n Θ₁ Θ₂ : ℕ+)
    (D : Set Cube)
    (hperiod : ∀ δ : Cube, TiltedIsing.InPeriodLattice n Θ₁ Θ₂ δ →
      ∀ x : Cube,
        (QuotientAddGroup.mk (x + δ) : MatchingCylinder.CubeClass L) =
          QuotientAddGroup.mk x)
    (hinj : Set.InjOn
      (fun x : Cube => (QuotientAddGroup.mk x : MatchingCylinder.CubeClass L)) D)
    (b b' : Bond) (hb : b.1 ∈ D) (hb' : b'.1 ∈ D) :
    SameCylinderPlaquette n Θ₁ Θ₂ b b' ↔ b = b' := by
  constructor
  · rintro ⟨δ, hδ, hbond⟩
    have hbaseQuot :
        (QuotientAddGroup.mk b.1 : MatchingCylinder.CubeClass L) =
          QuotientAddGroup.mk b'.1 := by
      rw [hbond]
      simpa [translateBond] using hperiod δ hδ b'.1
    have hbase : b.1 = b'.1 := hinj hb hb' hbaseQuot
    have hdir : b.2 = b'.2 := by
      simpa [translateBond] using congrArg Prod.snd hbond
    exact Prod.ext hbase hdir
  · intro h
    refine ⟨0, ?_, ?_⟩
    · exact ⟨0, 0, by ext <;> simp⟩
    · simpa [translateBond] using h

/-- Pointwise local adjacency transport. The closure premise says that a translated
representative which witnesses quotient adjacency is still in the injective region. It must be
verified for the chosen window: injectivity on a cube window alone does not imply this when a
quotient edge crosses a periodic seam. -/
theorem cylinderPlaquetteAdj_iff_planar_of_local_injective
    {L : AddSubgroup Cube} (n Θ₁ Θ₂ : ℕ+)
    (D : Set Cube)
    (hperiod : ∀ δ : Cube, TiltedIsing.InPeriodLattice n Θ₁ Θ₂ δ →
      ∀ x : Cube,
        (QuotientAddGroup.mk (x + δ) : MatchingCylinder.CubeClass L) =
          QuotientAddGroup.mk x)
    (hinj : Set.InjOn
      (fun x : Cube => (QuotientAddGroup.mk x : MatchingCylinder.CubeClass L)) D)
    (b b' : Bond) (hb : b.1 ∈ D) (hb' : b'.1 ∈ D)
    (hclosed : ∀ δ : Cube, TiltedIsing.InPeriodLattice n Θ₁ Θ₂ δ →
      TiltedIsing.PlaquetteAdj b (translateBond δ b') →
        (translateBond δ b').1 ∈ D) :
    CylinderPlaquetteAdj n Θ₁ Θ₂ b b' ↔ TiltedIsing.PlaquetteAdj b b' := by
  constructor
  · rintro ⟨δ, hδ, hAdj⟩
    have htranslated : (translateBond δ b').1 ∈ D := hclosed δ hδ hAdj
    have hquot := hperiod δ hδ b'.1
    have hbase : (translateBond δ b').1 = b'.1 := by
      simpa [translateBond] using hinj htranslated hb' hquot
    have hδzero : δ = 0 := by
      have hEq : b'.1 + δ = b'.1 + 0 := by simpa [translateBond] using hbase
      exact add_left_cancel hEq
    simpa [translateBond, hδzero] using hAdj
  · intro hAdj
    refine ⟨0, ?_, ?_⟩
    · exact ⟨0, 0, by ext <;> simp⟩
    · simpa [translateBond] using hAdj

/-- The local closure condition in the pointwise adjacency theorem follows from retaining the
radius-two face-base neighborhood. This is the concrete use of the unit-range adjacency relation. -/
theorem cylinderPlaquetteAdj_iff_planar_of_retained_neighborhood
    {L : AddSubgroup Cube} (n Θ₁ Θ₂ : ℕ+)
    (D S : Set Cube)
    (hperiod : ∀ δ : Cube, TiltedIsing.InPeriodLattice n Θ₁ Θ₂ δ →
      ∀ x : Cube,
        (QuotientAddGroup.mk (x + δ) : MatchingCylinder.CubeClass L) =
          QuotientAddGroup.mk x)
    (hinj : Set.InjOn
      (fun x : Cube => (QuotientAddGroup.mk x : MatchingCylinder.CubeClass L)) D)
    (hretain : plaquetteAdjacencyBaseNeighborhood S ⊆ D)
    (b b' : Bond) (hb : b.1 ∈ S) (hb' : b'.1 ∈ S) :
    CylinderPlaquetteAdj n Θ₁ Θ₂ b b' ↔ TiltedIsing.PlaquetteAdj b b' := by
  apply cylinderPlaquetteAdj_iff_planar_of_local_injective
    n Θ₁ Θ₂ D hperiod hinj b b'
    (hretain ⟨b.1, hb, by simp [cubeL1Distance]⟩)
    (hretain ⟨b'.1, hb', by simp [cubeL1Distance]⟩)
  intro v hv hAdj
  exact hretain ⟨b.1, hb, plaquetteAdj_base_l1_le_two hAdj⟩

/-- The actual quotient plaquette graph adjacency agrees pointwise with planar shared-edge
adjacency when both base cubes and all unit-range witnesses remain in an injective local window.
This is the local adjacency statement on the graph's defining relation, proved directly from
the period-lift characterization rather than by transporting a graph wrapper. -/
theorem matchingCylinderAdjacent_iff_planar_of_retained_neighborhood
    {L : AddSubgroup Cube} (n Θ₁ Θ₂ : ℕ+)
    (hΓ : ∀ δ : Cube, δ ∈ L ↔ TiltedIsing.InPeriodLattice n Θ₁ Θ₂ δ)
    (D S : Set Cube)
    (hinj : Set.InjOn
      (fun x : Cube => (QuotientAddGroup.mk x : MatchingCylinder.CubeClass L)) D)
    (hretain : plaquetteAdjacencyBaseNeighborhood S ⊆ D)
    (b b' : Bond) (hb : b.1 ∈ S) (hb' : b'.1 ∈ S) :
    MatchingCylinder.Adjacent L (MatchingCylinder.project L b)
        (MatchingCylinder.project L b') ↔ TiltedIsing.PlaquetteAdj b b' := by
  have hperiod : ∀ δ : Cube, TiltedIsing.InPeriodLattice n Θ₁ Θ₂ δ →
      ∀ x : Cube,
        (QuotientAddGroup.mk (x + δ) : MatchingCylinder.CubeClass L) =
          QuotientAddGroup.mk x := by
    intro δ hδ x
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    simpa using (hΓ δ).mpr hδ
  rw [matchingCylinderAdjacent_iff_periodicLift n Θ₁ Θ₂ hΓ b b']
  exact cylinderPlaquetteAdj_iff_planar_of_retained_neighborhood
    n Θ₁ Θ₂ D S hperiod hinj hretain b b' hb hb'

/-- The local incompatibility predicate is transported pointwise from the quotient to the
covering lattice. This is the geometric premise needed by `gasAllowedFamilyEquiv`; it does not
wrap the local adjacency relation in a graph isomorphism. -/
theorem contoursIncompatible_iff_planar_of_local_injective
    {L : AddSubgroup Cube} (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (D : Set Cube)
    (hperiod : ∀ δ : Cube, TiltedIsing.InPeriodLattice n Θ₁ Θ₂ δ →
      ∀ x : Cube,
        (QuotientAddGroup.mk (x + δ) : MatchingCylinder.CubeClass L) =
          QuotientAddGroup.mk x)
    (hinj : Set.InjOn
      (fun x : Cube => (QuotientAddGroup.mk x : MatchingCylinder.CubeClass L)) D)
    (γ δ : IsingContour n Θ₁ Θ₂ M)
    (hγ : ∀ b ∈ γ.1, b.1 ∈ D) (hδ : ∀ b ∈ δ.1, b.1 ∈ D)
    (hclosed : ∀ b ∈ γ.1, ∀ b' ∈ δ.1, ∀ v : Cube,
      TiltedIsing.InPeriodLattice n Θ₁ Θ₂ v →
      TiltedIsing.PlaquetteAdj b (translateBond v b') →
        (translateBond v b').1 ∈ D) :
    contoursIncompatible γ δ ↔
      ∃ b ∈ γ.1, ∃ b' ∈ δ.1, b = b' ∨ TiltedIsing.PlaquetteAdj b b' := by
  constructor
  · rintro ⟨b, hb, b', hb', hrel⟩
    refine ⟨b, hb, b', hb', ?_⟩
    rcases hrel with hsame | hadj
    · exact Or.inl ((sameCylinderPlaquette_iff_eq_of_local_injective
        n Θ₁ Θ₂ D hperiod hinj b b' (hγ b hb) (hδ b' hb')).mp hsame)
    · exact Or.inr ((cylinderPlaquetteAdj_iff_planar_of_local_injective
        n Θ₁ Θ₂ D hperiod hinj b b' (hγ b hb) (hδ b' hb')
        (hclosed b hb b' hb')).mp hadj)
  · rintro ⟨b, hb, b', hb', hrel⟩
    refine ⟨b, hb, b', hb', ?_⟩
    rcases hrel with heq | hadj
    · exact Or.inl ((sameCylinderPlaquette_iff_eq_of_local_injective
        n Θ₁ Θ₂ D hperiod hinj b b' (hγ b hb) (hδ b' hb')).mpr heq)
    · exact Or.inr ((cylinderPlaquetteAdj_iff_planar_of_local_injective
        n Θ₁ Θ₂ D hperiod hinj b b' (hγ b hb) (hδ b' hb')
        (hclosed b hb b' hb')).mpr hadj)

/-- Compatibility, the negation of local incompatibility, transports along the same pointwise
criterion. -/
theorem contoursCompatible_iff_planar_of_local_injective
    {L : AddSubgroup Cube} (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (D : Set Cube)
    (hperiod : ∀ δ : Cube, TiltedIsing.InPeriodLattice n Θ₁ Θ₂ δ →
      ∀ x : Cube,
        (QuotientAddGroup.mk (x + δ) : MatchingCylinder.CubeClass L) =
          QuotientAddGroup.mk x)
    (hinj : Set.InjOn
      (fun x : Cube => (QuotientAddGroup.mk x : MatchingCylinder.CubeClass L)) D)
    (γ δ : IsingContour n Θ₁ Θ₂ M)
    (hγ : ∀ b ∈ γ.1, b.1 ∈ D) (hδ : ∀ b ∈ δ.1, b.1 ∈ D)
    (hclosed : ∀ b ∈ γ.1, ∀ b' ∈ δ.1, ∀ v : Cube,
      TiltedIsing.InPeriodLattice n Θ₁ Θ₂ v →
      TiltedIsing.PlaquetteAdj b (translateBond v b') →
        (translateBond v b').1 ∈ D) :
    ¬ contoursIncompatible γ δ ↔
      ¬ (∃ b ∈ γ.1, ∃ b' ∈ δ.1,
        b = b' ∨ TiltedIsing.PlaquetteAdj b b') := by
  rw [contoursIncompatible_iff_planar_of_local_injective
    n Θ₁ Θ₂ M D hperiod hinj γ δ hγ hδ hclosed]

/-- Pairwise compatibility transports when the retained cube set contains the radius-two base
neighborhood of the two contour supports. Every periodic shared-face witness is then represented
inside the injective region, so the local predicate agrees pointwise with planar incompatibility.
This is the direct predicate input for `gasAllowedFamilyEquiv`. -/
theorem contoursCompatible_iff_planar_of_retained_neighborhood
    {L : AddSubgroup Cube} (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (D S : Set Cube)
    (hperiod : ∀ δ : Cube, TiltedIsing.InPeriodLattice n Θ₁ Θ₂ δ →
      ∀ x : Cube,
        (QuotientAddGroup.mk (x + δ) : MatchingCylinder.CubeClass L) =
          QuotientAddGroup.mk x)
    (hinj : Set.InjOn
      (fun x : Cube => (QuotientAddGroup.mk x : MatchingCylinder.CubeClass L)) D)
    (hretain : plaquetteAdjacencyBaseNeighborhood S ⊆ D)
    (γ δ : IsingContour n Θ₁ Θ₂ M)
    (hγ : ∀ b ∈ γ.1, b.1 ∈ S) (hδ : ∀ b ∈ δ.1, b.1 ∈ S) :
    ¬ contoursIncompatible γ δ ↔
      ¬ (∃ b ∈ γ.1, ∃ b' ∈ δ.1,
        b = b' ∨ TiltedIsing.PlaquetteAdj b b') := by
  apply contoursCompatible_iff_planar_of_local_injective
    n Θ₁ Θ₂ M D hperiod hinj γ δ
  · intro b hb
    exact hretain ⟨b.1, hγ b hb, by simp [cubeL1Distance]⟩
  · intro b hb
    exact hretain ⟨b.1, hδ b hb, by simp [cubeL1Distance]⟩
  · intro b hb b' hb' v hv hadj
    exact hretain ⟨b.1, hγ b hb, plaquetteAdj_base_l1_le_two hadj⟩

end TiltedIsing.Impl.Ising
end

