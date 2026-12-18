-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceDecoderThirdAgreement
public import TiltedIsing.Impl.Transfer.InterfaceDecoderLocal
public import TiltedIsing.Impl.Transfer.InterfaceDecoderLocalInterface

/-! # The decoder agrees with the face-rooted history off an explicit box event

Lemma 6.15 [`lem:physical-reconstruction`] (the decoding returns the same data in all
sufficiently large volumes that contain the specified patch and defect list) and §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]
(the proof of Theorem 6.3 [`thm:interface-gff-complete`]).  For a finite set `A` of cubes and a cutoff `N`, the bad event
`InterfaceDecBad A N` of the joint-limit carrier is the union of

* the non-planarity event: the surface datum is the exceptional value `none` at a site of
  `interfaceDecSites A N` (the diagonal sites of the cubes of `A` and the sites `v - (k,k)`,
  `v` a column of a cube of `A`, `k` among the first `N` integers in the order `0,-1,1,-2,...`);
* the escape event: for some column of a cube of `A` none of the first `N` candidates is a horizontal
  face witness (`InterfaceDecAnchorWitness`).

Both are determined by the configuration in a finite box (`interfaceDecBad_box`).  No bound on the anchor offsets is used: the escape
event is made small by the almost sure existence of a witness in the limit, not by a deterministic
Lipschitz bound.

Source as above.  Lean: `interfaceDecode_agree_off_bad` and
`interfaceDecode_mem_cylinder_iff`.  Quantifiers: all of `U`, `beta`, `n Theta_1 Theta_2`, the pair
`(M, X)`, `A`, `N`, `eta`.  Premises: orientation `2` over the origin and
`interfaceJointEncode U beta M X` outside `InterfaceDecBad A N`.  Constants: none.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical

noncomputable section

/-- At a site the datum is planar iff the encoded surface datum is not the exceptional value. -/
theorem interfaceDatumPlanar_iff {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (X : InterfaceHistoryOf M) (s : ℤ × ℤ) :
    InterfaceDatumPlanar U β M X s ↔ (interfaceJointEncode U β M X).1 s ≠ none := by
  unfold InterfaceDatumPlanar
  change _ ↔ interfaceSurfaceDatum (interfaceWitnessEnlargement U β M)
    (interfacePerturbedCompleteObservation (interfaceWitnessEnlargement U β M) (fun _ => True) X)
    s ≠ none
  rw [interfaceObservation_eq_groups]
  unfold interfaceSurfaceDatum
  by_cases h : ∀ G ∈ (interfaceHistoryGroups (interfaceWitnessEnlargement U β M) X).filter
      (fun G => InterfaceGroupMeets (interfaceWitnessEnlargement U β M) G s),
      PlanarAt (diagonalLattice n Θ₁ Θ₂)
        (interfaceGroupTriangles (interfaceWitnessEnlargement U β M) G) s
  · rw [if_pos h]
    exact ⟨fun _ => by simp, fun _ => h⟩
  · rw [if_neg h]
    exact ⟨fun h' => absurd h' h, fun h' => absurd rfl h'⟩

/-- The `k`-th candidate offset of the anchor search, in the order `0, -1, 1, -2, ...`. -/
abbrev interfaceDecCand (m : ℕ) : ℤ := Equiv.intEquivNat.symm m

/-- The sites at which planarity is needed for the cubes of `A` and the first `N` candidates. -/
def interfaceDecSites (A : Finset Cube) (N : ℕ) : Finset (ℤ × ℤ) :=
  A.image diagProj ∪ A.biUnion fun c => (Finset.range N).image fun m =>
    (c.1, c.2.1) - (interfaceDecCand m, interfaceDecCand m)

/-- The sites of the base field read by the first `N` candidates of the anchor search. -/
def interfaceDecAnchorBox (A : Finset Cube) (N : ℕ) : Finset (ℤ × ℤ) :=
  A.biUnion fun c => (Finset.range N).biUnion fun m =>
    interfaceDecBox ((c.1, c.2.1) - (interfaceDecCand m, interfaceDecCand m))

/-- The non-planarity event. -/
def InterfaceDecNonPlanar (A : Finset Cube) (N : ℕ) : Set InterfaceJointLimitConfiguration :=
  {x | ∃ s ∈ interfaceDecSites A N, x.1 s = none}

/-- The escape event: some column of a cube of `A` has no witness among the first `N` candidates. -/
def InterfaceDecEsc (A : Finset Cube) (N : ℕ) : Set InterfaceJointLimitConfiguration :=
  {x | ∃ c ∈ A, ∀ m < N, ¬ InterfaceDecAnchorWitness x.2 (c.1, c.2.1) (interfaceDecCand m)}

/-- The bad event. -/
def InterfaceDecBad (A : Finset Cube) (N : ℕ) : Set InterfaceJointLimitConfiguration :=
  InterfaceDecNonPlanar A N ∪ InterfaceDecEsc A N

theorem interfaceDecNonPlanar_box (A : Finset Cube) (N : ℕ) (x y : InterfaceJointLimitConfiguration)
    (h : ∀ z ∈ interfaceDecSites A N, x.1 z = y.1 z ∧ x.2 z = y.2 z) :
    x ∈ InterfaceDecNonPlanar A N ↔ y ∈ InterfaceDecNonPlanar A N := by
  constructor
  · rintro ⟨s, hs, hx⟩
    exact ⟨s, hs, (h s hs).1.symm.trans hx⟩
  · rintro ⟨s, hs, hy⟩
    exact ⟨s, hs, (h s hs).1.trans hy⟩

theorem interfaceDecEsc_box (A : Finset Cube) (N : ℕ) (x y : InterfaceJointLimitConfiguration)
    (h : ∀ z ∈ interfaceDecAnchorBox A N, x.1 z = y.1 z ∧ x.2 z = y.2 z) :
    x ∈ InterfaceDecEsc A N → y ∈ InterfaceDecEsc A N := by
  rintro ⟨c, hc, hx⟩
  refine ⟨c, hc, fun m hm hw => hx m hm ?_⟩
  refine (interfaceDecAnchorWitness_congr x.2 y.2 (c.1, c.2.1) (interfaceDecCand m) ?_).2 hw
  intro q hq
  exact (h q (Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_biUnion.mpr
    ⟨m, Finset.mem_range.mpr hm, hq⟩⟩)).2

/-- Membership in the escape event depends only on the base field in the anchor box. -/
theorem interfaceDecEsc_box_iff (A : Finset Cube) (N : ℕ) (x y : InterfaceJointLimitConfiguration)
    (h : ∀ z ∈ interfaceDecAnchorBox A N, x.1 z = y.1 z ∧ x.2 z = y.2 z) :
    x ∈ InterfaceDecEsc A N ↔ y ∈ InterfaceDecEsc A N :=
  ⟨interfaceDecEsc_box A N x y h, interfaceDecEsc_box A N y x fun z hz => ⟨(h z hz).1.symm,
    (h z hz).2.symm⟩⟩

/-- The bad event is determined by the configuration in the box
`interfaceDecSites ∪ interfaceDecAnchorBox`. -/
theorem interfaceDecBad_box (A : Finset Cube) (N : ℕ) (x y : InterfaceJointLimitConfiguration)
    (h : ∀ z ∈ interfaceDecSites A N ∪ interfaceDecAnchorBox A N,
      x.1 z = y.1 z ∧ x.2 z = y.2 z) :
    x ∈ InterfaceDecBad A N ↔ y ∈ InterfaceDecBad A N := by
  unfold InterfaceDecBad
  simp only [Set.mem_union]
  rw [interfaceDecNonPlanar_box A N x y fun z hz => h z (Finset.mem_union_left _ hz),
    interfaceDecEsc_box_iff A N x y fun z hz => h z (Finset.mem_union_right _ hz)]

theorem interfaceDecNonPlanar_box_iff' (A : Finset Cube) (N : ℕ) (x y : InterfaceJointLimitConfiguration)
    (h : ∀ z ∈ interfaceDecSites A N, x.1 z = y.1 z ∧ x.2 z = y.2 z) :
    x ∈ InterfaceDecNonPlanar A N ↔ y ∈ InterfaceDecNonPlanar A N :=
  interfaceDecNonPlanar_box A N x y h

/-- **Off the bad event the decoder agrees with the face-rooted history at every cube of `A`** (all
four fields: interface `I`, sorting `S`, middle `H` and reference). -/
theorem interfaceDecode_agree_off_bad {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (X : InterfaceHistoryOf M)
    (hroot : (physicalMatchingEquiv n Θ₁ Θ₂ M.1).val (blackVertex 0) = 2)
    (A : Finset Cube) (N : ℕ) (hbad : interfaceJointEncode U β M X ∉ InterfaceDecBad A N)
    (c : Cube) (hc : c ∈ A) :
    (interfaceDecode (interfaceJointEncode U β M X)).interface c =
        (interfacePalmHistory ⟨M, X⟩).interface c ∧
      (interfaceDecode (interfaceJointEncode U β M X)).sorting c =
        (interfacePalmHistory ⟨M, X⟩).sorting c ∧
      (interfaceDecode (interfaceJointEncode U β M X)).middle c =
        (interfacePalmHistory ⟨M, X⟩).middle c ∧
      (interfaceDecode (interfaceJointEncode U β M X)).reference c =
        (interfacePalmHistory ⟨M, X⟩).reference c := by
  have hbad' : (∀ s ∈ interfaceDecSites A N, (interfaceJointEncode U β M X).1 s ≠ none) ∧
      ∀ c ∈ A, ∃ m < N, InterfaceDecAnchorWitness (interfaceJointEncode U β M X).2
        (c.1, c.2.1) (interfaceDecCand m) := by
    simp only [InterfaceDecBad, InterfaceDecNonPlanar, InterfaceDecEsc, Set.mem_union,
      Set.mem_setOf_eq, not_or, not_exists, not_and, not_forall, not_not] at hbad
    exact ⟨fun s hs => fun h => hbad.1 s hs h, fun c hc => by
      obtain ⟨m, hm, hw⟩ := hbad.2 c hc
      exact ⟨m, hm, hw⟩⟩
  have hs : InterfaceDatumPlanar U β M X (diagProj c) :=
    (interfaceDatumPlanar_iff U β M X _).2
      (hbad'.1 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc)))
  have hw : ∃ k : ℕ, InterfaceDecAnchorWitness (interfaceJointBaseField M) (c.1, c.2.1)
      (interfaceDecCand k) := by
    obtain ⟨m, -, hm⟩ := hbad'.2 c hc
    exact ⟨m, hm⟩
  have hmin : Nat.find hw < N := by
    obtain ⟨m, hm, hmw⟩ := hbad'.2 c hc
    exact lt_of_le_of_lt (Nat.find_min' hw hmw) hm
  have hparam : interfaceDecAnchorParam (interfaceJointBaseField M) (c.1, c.2.1) =
      interfaceDecCand (Nat.find hw) := by
    unfold interfaceDecAnchorParam
    rw [dif_pos hw]
  have ha : InterfaceDatumPlanar U β M X
      (interfaceDecAnchorSite (interfaceJointBaseField M) (c.1, c.2.1)) := by
    refine (interfaceDatumPlanar_iff U β M X _).2 (hbad'.1 _ ?_)
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_image.mpr
      ⟨Nat.find hw, Finset.mem_range.mpr hmin, ?_⟩⟩)
    unfold interfaceDecAnchorSite
    rw [hparam]
  exact ⟨interfaceDecode_interface_agree U β M X hroot c hs ha,
    interfaceDecode_sorting_agree U β M X hroot c hs,
    interfaceDecode_middle_agree U β M X hroot c hs,
    interfaceDecode_reference_agree U β M X hroot c⟩

/-- Off the bad event the decoded history and the face-rooted history lie in the same cylinders over
`A`. -/
theorem interfaceDecode_mem_cylinder_iff {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (X : InterfaceHistoryOf M)
    (hroot : (physicalMatchingEquiv n Θ₁ Θ₂ M.1).val (blackVertex 0) = 2)
    (A : Finset Cube) (N : ℕ) (hbad : interfaceJointEncode U β M X ∉ InterfaceDecBad A N)
    (η : Cube → Bool × Bool × Bool × Bool) :
    interfaceDecode (interfaceJointEncode U β M X) ∈ interfacePhysicalHistoryCylinder A η ↔
      interfacePalmHistory ⟨M, X⟩ ∈ interfacePhysicalHistoryCylinder A η := by
  have key : ∀ c ∈ A,
      ((interfaceDecode (interfaceJointEncode U β M X)).interface c,
        (interfaceDecode (interfaceJointEncode U β M X)).sorting c,
        (interfaceDecode (interfaceJointEncode U β M X)).middle c,
        (interfaceDecode (interfaceJointEncode U β M X)).reference c) =
      ((interfacePalmHistory ⟨M, X⟩).interface c, (interfacePalmHistory ⟨M, X⟩).sorting c,
        (interfacePalmHistory ⟨M, X⟩).middle c, (interfacePalmHistory ⟨M, X⟩).reference c) := by
    intro c hc
    obtain ⟨h1, h2, h3, h4⟩ := interfaceDecode_agree_off_bad U β M X hroot A N hbad c hc
    rw [h1, h2, h3, h4]
  constructor
  · intro h c hc
    rw [← key c hc]
    exact h c hc
  · intro h c hc
    rw [key c hc]
    exact h c hc

end

end TiltedIsing.Impl.Transfer

end
