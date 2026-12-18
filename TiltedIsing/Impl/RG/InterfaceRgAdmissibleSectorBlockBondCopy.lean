-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLift
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion
import TiltedIsing.Impl.Interface.InterfacePerturbedPositivePrimitive

/-! # Disagreement incidences of a copied auxiliary history stage -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.Ising.ContourTransferRegion
open scoped Classical

noncomputable section

/-- A bond with a changed disagreement status. The flag is true for an
added disagreement and false for a removed disagreement. -/
def auxiliaryStageBondChange (φ σ : Cube → Bool) (added : Bool) (q : Bond) : Prop :=
  (IsReferencePlaquette φ q ↔ added = false) ∧
    (IsReferencePlaquette σ q ↔ added = true)

private theorem stageBondChange_endpoint {φ σ : Cube → Bool} {added : Bool} {q : Bond}
    (h : auxiliaryStageBondChange φ σ added q) :
    σ q.1 ≠ φ q.1 ∨ σ (q.1 + TiltedIsing.unitVec q.2) ≠ φ (q.1 + TiltedIsing.unitVec q.2) := by
  by_contra! he
  have he' : IsReferencePlaquette σ q ↔ IsReferencePlaquette φ q := by
    unfold IsReferencePlaquette
    rw [he.1, he.2]
  cases added
  · exact Bool.noConfusion (h.2.mp (he'.mpr (h.1.mpr rfl)))
  · exact Bool.noConfusion (h.1.mp (he'.mp (h.2.mpr rfl)))

private theorem stageBondChange_period {L : Type} [AddCommGroup L] {G : L →+ Cube}
    {φ σ : Cube → Bool} (hφ : CylPeriodic G φ) (hσ : CylPeriodic G σ)
    (added : Bool) (q : Bond) (d : L) :
    auxiliaryStageBondChange φ σ added (interfaceTranslateBond (G d) q) ↔
      auxiliaryStageBondChange φ σ added q := by
  unfold auxiliaryStageBondChange IsReferencePlaquette interfaceTranslateBond
  dsimp only
  rw [add_right_comm q.1 (G d), hφ, hφ, hσ, hσ]

private theorem changedBondOrbits_eq_windowImage {L : Type} [AddCommGroup L] {G : L →+ Cube}
    {φ σ : Cube → Bool} (hφ : CylPeriodic G φ) (hσ : CylPeriodic G σ)
    (W : Set HexVertex) (a : Cube)
    (hlift : ∀ c, σ c ≠ φ c → ∃ d : L, IsWCube W (c + G d + a)) (added : Bool) :
    project G.range '' {q | auxiliaryStageBondChange φ σ added q} =
      (fun q => project G.range (interfaceTranslateBond (-a) q)) ''
        {q | IsWBond W q ∧ auxiliaryStageBondChange φ σ added (interfaceTranslateBond (-a) q)} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hwb : ∃ d : L, IsWBond W (interfaceTranslateBond (G d + a) q) := by
      rcases stageBondChange_endpoint hq with hc | hc
      · obtain ⟨d, hd⟩ := hlift q.1 hc
        exact ⟨d, isWBond_of_isWCube (by
          simpa only [interfaceTranslateBond, add_assoc] using hd) q.2⟩
      · obtain ⟨d, hd⟩ := hlift (q.1 + TiltedIsing.unitVec q.2) hc
        refine ⟨d, isWBond_of_isWCube_succ (c := q.1 + (G d + a)) q.2 ?_⟩
        rw [add_right_comm q.1 (G d + a)]
        simpa only [add_assoc] using hd
    obtain ⟨d, hd⟩ := hwb
    have hshift : interfaceTranslateBond (-a) (interfaceTranslateBond (G d + a) q) =
        interfaceTranslateBond (G d) q := by rw [interfaceTranslateBond_add]; simp
    refine ⟨_, ⟨hd, ?_⟩, ?_⟩
    · rw [hshift]
      exact (stageBondChange_period hφ hσ added q d).mpr hq
    · change project G.range (interfaceTranslateBond (-a) (interfaceTranslateBond (G d + a) q)) = _
      rw [hshift]
      exact project_interfaceTranslateBond_of_mem (L := G.range) ⟨d, rfl⟩ q
  · rintro ⟨q, ⟨_, hq⟩, rfl⟩
    exact ⟨_, hq, rfl⟩

private theorem encard_images_eq_of_fibres {A B C : Type}
    (S : Set A) (f : A → B) (g : A → C)
    (h : ∀ x ∈ S, ∀ y ∈ S, f x = f y ↔ g x = g y) :
    (f '' S).encard = (g '' S).encard := by
  let lift (b : B) (hb : b ∈ f '' S) := hb.choose
  have prop (b : B) (hb : b ∈ f '' S) : lift b hb ∈ S ∧ f (lift b hb) = b := hb.choose_spec
  let mapImage (b : ↥(f '' S)) : ↥(g '' S) := ⟨g (lift b b.property), _, (prop b b.property).1, rfl⟩
  refine Set.encard_congr (Equiv.ofBijective mapImage ⟨?_, ?_⟩)
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ he
    have he' : g (lift a ha) = g (lift b hb) := congrArg Subtype.val he
    apply Subtype.ext
    exact (prop a ha).2.symm.trans
      (((h _ (prop a ha).1 _ (prop b hb).1).mpr he').trans (prop b hb).2)
  · rintro ⟨_, a, ha, rfl⟩
    have hfa : f a ∈ f '' S := ⟨a, ha, rfl⟩
    exact ⟨⟨f a, hfa⟩, Subtype.ext ((h _ (prop _ hfa).1 a ha).mp (prop _ hfa).2)⟩

private theorem windowBond_gives_target_period {L : AddSubgroup HexCoord}
    (M N : PeriodicHoneycombMatching L) (P : TorusPartialMatching L)
    (hP : ((quotientHoneycomb L).induce P.support).Connected)
    (hM : P.ContainedIn M) (hN : P.ContainedIn N) (root : P.liftSupport)
    (a b : Cube) {q r : Bond}
    (hq : IsWBond (P.liftComponent root) q) (hr : IsWBond (P.liftComponent root) r)
    (he : project (matchingPeriodHom M).range (interfaceTranslateBond a q) =
      project (matchingPeriodHom M).range (interfaceTranslateBond a r)) :
    project (matchingPeriodHom N).range (interfaceTranslateBond b q) =
      project (matchingPeriodHom N).range (interfaceTranslateBond b r) := by
  obtain ⟨_, ⟨d, rfl⟩, hd⟩ := project_eq_iff_translate.mp he
  let t := matchingPeriodHom M d
  have hqr : q = interfaceTranslateBond t r := by
    have hh := congrArg (interfaceTranslateBond (-a)) hd
    rw [interfaceTranslateBond_neg_cancel, interfaceTranslateBond_add t,
      interfaceTranslateBond_add, show a + t + -a = t by abel] at hh
    exact hh
  obtain ⟨v, hv⟩ := projectedPlaquetteTriangles_nonempty r
  have hw := hr v hv
  have hwt : translateHex d.val v ∈ P.liftComponent root := by
    apply hq
    change translateHex d.val v ∈ (projectedPlaquetteTriangles q : Set HexVertex)
    rw [hqr, projectedPlaquetteTriangles_translateBond, diagProj_matchingPeriodHom M d]
    exact ⟨v, hv, rfl⟩
  have hs := mem_componentStabilizer_of_meet P root d.property hw hwt
  have hper := periodMapStabilizer P hP M N hM hN root ⟨d, hs⟩
  apply project_eq_iff_translate.mpr
  refine ⟨t, ⟨d, hper.symm⟩, ?_⟩
  rw [hqr, interfaceTranslateBond_add, interfaceTranslateBond_add, add_comm]

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

/-- For the actual periodized stage copy, added and removed disagreement
bonds separately have the same orbit counts on the two matching cylinders.
The counts include changes adjacent to the edge of the lifted footprint
and use the common stabilizer on winding windows (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryNormalizedBlock_stageCopy_bondCounts_with_support
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆
      P.support)
    (N : PeriodicHoneycombMatching Λ) (hN : P.ContainedIn N)
    (σ : Cube → Bool)
    (hσ : σ = B.val.history.lower.intermediate ∨ σ = B.val.history.lower.finalSurface ∨
      σ = B.val.history.interface)
    (height : ℤ) :
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N root.val.1
    ∃ τ : Cube → Bool, CylPeriodic (matchingPeriodHom N) τ ∧
      (∀ c, MeetsW (P.liftComponent root) c →
        τ (c - (b, b, b)) = σ (c - (a, a, a))) ∧
      AuxiliaryStageCopySupport N (P.liftComponent root) (a, a, a) (b, b, b)
        (auxiliaryReference S₀) σ τ ∧
      ∀ added : Bool,
      (project (auxiliaryPeriodMap S₀).range '' {q | auxiliaryStageBondChange (auxiliaryReference S₀) σ added q}).encard =
      (project (matchingPeriodHom N).range '' {q | auxiliaryStageBondChange (matchingSurface N) τ added q}).encard := by
  intro a b
  let M := (S₀).planeMatching
  let A : Cube := (a, a, a)
  let D : Cube := (b, b, b)
  let W := P.liftComponent root
  obtain ⟨τ, hτ, hagree, hdelta⟩ := auxiliaryNormalizedBlock_stageCopy U s B P hP root hM hW N hN σ hσ height
  refine ⟨τ, hτ, hagree, hdelta, fun added => ?_⟩
  have hσper : CylPeriodic (auxiliaryPeriodMap S₀) σ := by
    rcases hσ with rfl | rfl | rfl
    · exact B.val.history.lower.intermediatePeriodic.1
    · exact B.val.history.lower.finalPeriodic.1
    · exact B.val.history.interfaceAdmissible.1
  have hsrc (c : Cube) (hc : σ c ≠ auxiliaryReference S₀ c) :
      ∃ d : Λ, IsWCube W (c + auxiliaryPeriodMap S₀ d + A) :=
    auxiliaryNormalizedBlock_stageChange_lifts U s B P hP root hW σ hσ c hc a
  have hdst (c : Cube) (hc : τ c ≠ matchingSurface N c) :
      ∃ d : Λ, IsWCube W (c + matchingPeriodHom N d + D) := by
    have hc' : τ (c + D - D) ≠ matchingSurface N (c + D - D) := by rwa [add_sub_cancel_right]
    have hh := (hdelta (c + D)).mp hc'
    obtain ⟨d, hd, _⟩ := hh
    refine ⟨-d, ?_⟩
    rw [map_neg, ← sub_eq_add_neg, sub_add_eq_add_sub]
    exact hd
  let f (q : Bond) := project (auxiliaryPeriodMap S₀).range (interfaceTranslateBond (-A) q)
  let g (q : Bond) := project (matchingPeriodHom N).range (interfaceTranslateBond (-D) q)
  let X := {q | IsWBond W q ∧ auxiliaryStageBondChange (auxiliaryReference S₀) σ added
    (interfaceTranslateBond (-A) q)}
  have hset : {q | IsWBond W q ∧ auxiliaryStageBondChange (matchingSurface N) τ added
      (interfaceTranslateBond (-D) q)} = X := by
    ext q
    change (IsWBond W q ∧ _) ↔ (IsWBond W q ∧ _)
    refine and_congr_right fun hq => ?_
    have hq' := meetsW_of_face hq
    have hm := auxiliaryRootedReference_spin_eq_of_meets M N P hM hN root height q.1 hq'.1
    have hn := auxiliaryRootedReference_spin_eq_of_meets M N P hM hN root height
      (q.1 + TiltedIsing.unitVec q.2) hq'.2
    change matchingSurface M (q.1 - A) = matchingSurface N (q.1 - D) at hm
    change matchingSurface M (q.1 + TiltedIsing.unitVec q.2 - A) =
      matchingSurface N (q.1 + TiltedIsing.unitVec q.2 - D) at hn
    simp only [auxiliaryStageBondChange, IsReferencePlaquette, interfaceTranslateBond,
      ← sub_eq_add_neg, sub_add_eq_add_sub]
    rw [hagree q.1 hq'.1, hagree _ hq'.2, ← hm, ← hn]
  rw [changedBondOrbits_eq_windowImage (auxiliaryReference_periodic S₀) hσper W A hsrc,
    changedBondOrbits_eq_windowImage (matchingSurface_periodic N) hτ W D hdst, hset]
  change (f '' X).encard = (g '' X).encard
  apply encard_images_eq_of_fibres
  intro q hq r hr
  exact ⟨windowBond_gives_target_period M N P hP hM hN root (-A) (-D) hq.1 hr.1,
    windowBond_gives_target_period N M P hP hN hM root (-D) (-A) hq.1 hr.1⟩

private theorem project_image_mem_iff {L : Type} [AddCommGroup L] {G : L →+ Cube}
    (Q : Bond → Prop) (hQ : ∀ d q, Q (interfaceTranslateBond (G d) q) ↔ Q q) (q : Bond) :
    project G.range q ∈ project G.range '' {r | Q r} ↔ Q q := by
  constructor
  · rintro ⟨r, hr, he⟩
    obtain ⟨_, ⟨d, rfl⟩, rfl⟩ := project_eq_iff_translate.mp he
    exact (hQ d q).mp hr
  · intro h
    exact ⟨q, h, rfl⟩

private theorem stageBondChange_images {L : Type} [AddCommGroup L] {G : L →+ Cube}
    {φ σ : Cube → Bool} (hφ : CylPeriodic G φ) (hσ : CylPeriodic G σ) :
    let F (r : Cube → Bool) := project G.range '' {q | IsReferencePlaquette r q}
    (project G.range '' {q | auxiliaryStageBondChange φ σ true q}) = F σ \ F φ ∧
      (project G.range '' {q | auxiliaryStageBondChange φ σ false q}) = F φ \ F σ := by
  intro F
  have h (ρ : Cube → Bool) (hρ : CylPeriodic G ρ) (q : Bond) :
      project G.range q ∈ F ρ ↔ IsReferencePlaquette ρ q := by
    apply project_image_mem_iff
    intro d r
    unfold IsReferencePlaquette interfaceTranslateBond
    dsimp only
    rw [add_right_comm r.1 (G d), hρ, hρ]
  constructor
  all_goals
    ext p
    obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective p.1
    have he : project G.range (c, p.2) = p := Prod.ext hc rfl
    rw [← he, project_image_mem_iff _ (fun d q => stageBondChange_period hφ hσ _ q d),
      Set.mem_sdiff, h _ (by assumption), h _ (by assumption)]
    simp [auxiliaryStageBondChange, and_comm]

private theorem auxiliaryProjectedDisagreements_finite (S : InterfaceMatchingSector) (σ : Cube → Bool)
    (h : (auxiliaryInterfacePlaquettes S σ).Finite) :
    (project (auxiliaryPeriodMap S).range '' {q | IsReferencePlaquette σ q}).Finite := by
  apply (h.preimage (auxiliaryBondOrbitEquiv S).injective.injOn).subset
  rintro p ⟨q, hq, rfl⟩
  exact ⟨q, hq, rfl⟩

/-- Copying the final spin changes of an actual block preserves its real
Ising excess on the destination matching cylinder. This is the energy
part of the anchored copy, prior to checking its inverse-step tests. -/
theorem auxiliaryNormalizedBlock_interfaceCopy_excess_with_support
    (B : AuxiliaryNormalizedBlock S₀) (h₃ : AuxiliarySectorVerticalActive S₀)
    (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆
      P.support)
    (N : PeriodicHoneycombMatching Λ) (hN : P.ContainedIn N) (height : ℤ) :
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N root.val.1
    ∃ τ : Cube → Bool, CylPeriodic (matchingPeriodHom N) τ ∧
      (∀ c, MeetsW (P.liftComponent root) c →
        τ (c - (b, b, b)) = B.val.history.interface (c - (a, a, a))) ∧
      AuxiliaryStageCopySupport N (P.liftComponent root) (a, a, a) (b, b, b)
        (auxiliaryReference S₀) B.val.history.interface τ ∧
      (cylEnergy (matchingPeriodHom N) τ : ℝ) -
        cylEnergy (matchingPeriodHom N) (matchingSurface N) = B.val.history.excess := by
  intro a b
  let σ := B.val.history.interface
  let M := (S₀).planeMatching
  obtain ⟨τ, hτ, hagree, hdelta, horbit⟩ :=
    auxiliaryNormalizedBlock_stageCopy_bondCounts_with_support U s B P hP root hM hW N hN σ
      (Or.inr (Or.inr rfl)) height
  refine ⟨τ, hτ, hagree, hdelta, ?_⟩
  let FM (ρ : Cube → Bool) := project (matchingPeriodHom M).range '' {q | IsReferencePlaquette ρ q}
  let FN (ρ : Cube → Bool) := project (matchingPeriodHom N).range '' {q | IsReferencePlaquette ρ q}
  let A := FM σ
  let R := FM (matchingSurface M)
  let D := FN τ
  let S := FN (matchingSurface N)
  obtain ⟨hmAdd, hmRemove⟩ := stageBondChange_images (auxiliaryReference_periodic S₀)
    B.val.history.interfaceAdmissible.1
  obtain ⟨hnAdd, hnRemove⟩ := stageBondChange_images (matchingSurface_periodic N) hτ
  change project (auxiliaryPeriodMap S₀).range ''
    {q | auxiliaryStageBondChange (auxiliaryReference S₀) σ true q} = A \ R at hmAdd
  change project (auxiliaryPeriodMap S₀).range ''
    {q | auxiliaryStageBondChange (auxiliaryReference S₀) σ false q} = R \ A at hmRemove
  have hAdd : (A \ R).encard = (D \ S).encard := by
    simpa only [hmAdd, hnAdd] using horbit true
  have hRemove : (R \ A).encard = (S \ D).encard := by
    simpa only [hmRemove, hnRemove] using horbit false
  have hA : A.Finite := auxiliaryProjectedDisagreements_finite S₀ σ
    (auxiliaryHistory_plaquettes_finite U s B.val h₃)
  have hR : R.Finite := auxiliaryProjectedDisagreements_finite S₀ _
    (auxiliaryReference_plaquettes_finite S₀)
  let e := honeycombTorusMatchingEquiv (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).localEmbedding
  let T := interfaceMatchingSectorOf (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).localEmbedding (e.symm N)
  have hNplane : T.planeMatching = N := e.apply_symm_apply N
  have hS : S.Finite := by
    have hf := auxiliaryProjectedDisagreements_finite T _ (auxiliaryReference_plaquettes_finite T)
    change (project (matchingPeriodHom T.planeMatching).range ''
      {q | IsReferencePlaquette (matchingSurface T.planeMatching) q}).Finite at hf
    rw [hNplane] at hf
    exact hf
  have hAddFinite : (D \ S).Finite := by
    rw [← Set.encard_lt_top_iff, ← hAdd]
    exact (hA.subset Set.sdiff_subset).encard_lt_top
  have hD : D.Finite := (hAddFinite.union hS).subset fun p hp => by
    by_cases hs : p ∈ S
    · exact Or.inr hs
    · exact Or.inl ⟨hp, hs⟩
  have h₁ : (A \ R).ncard = (D \ S).ncard := congrArg ENat.toNat hAdd
  have h₂ : (R \ A).ncard = (S \ D).ncard := congrArg ENat.toNat hRemove
  have hAR := Set.ncard_inter_add_ncard_sdiff_eq_ncard A R hA
  have hRA := Set.ncard_inter_add_ncard_sdiff_eq_ncard R A hR
  have hDS := Set.ncard_inter_add_ncard_sdiff_eq_ncard D S hD
  have hSD := Set.ncard_inter_add_ncard_sdiff_eq_ncard S D hS
  rw [Set.inter_comm R A] at hRA
  rw [Set.inter_comm S D] at hSD
  change (D.ncard : ℝ) - S.ncard = (A.ncard : ℝ) - R.ncard
  exact_mod_cast show (D.ncard : ℤ) - S.ncard = (A.ncard : ℤ) - R.ncard by omega

/-- Added and removed bond orbit counts agree after copying the stage. -/
theorem auxiliaryNormalizedBlock_stageCopy_bondCounts
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆
      P.support)
    (N : PeriodicHoneycombMatching Λ) (hN : P.ContainedIn N)
    (σ : Cube → Bool)
    (hσ : σ = B.val.history.lower.intermediate ∨ σ = B.val.history.lower.finalSurface ∨
      σ = B.val.history.interface)
    (height : ℤ) :
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N root.val.1
    ∃ τ : Cube → Bool, CylPeriodic (matchingPeriodHom N) τ ∧
      (∀ c, MeetsW (P.liftComponent root) c →
        τ (c - (b, b, b)) = σ (c - (a, a, a))) ∧
      ∀ added : Bool,
      (project (auxiliaryPeriodMap S₀).range '' {q | auxiliaryStageBondChange (auxiliaryReference S₀) σ added q}).encard =
      (project (matchingPeriodHom N).range '' {q | auxiliaryStageBondChange (matchingSurface N) τ added q}).encard := by
  obtain ⟨τ, hτ, hagree, _, hcounts⟩ := auxiliaryNormalizedBlock_stageCopy_bondCounts_with_support
    U s B P hP root hM hW N hN σ hσ height
  exact ⟨τ, hτ, hagree, hcounts⟩

/-- The final stage copy preserves the Ising excess. -/
theorem auxiliaryNormalizedBlock_interfaceCopy_excess
    (B : AuxiliaryNormalizedBlock S₀) (h₃ : AuxiliarySectorVerticalActive S₀)
    (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆
      P.support)
    (N : PeriodicHoneycombMatching Λ) (hN : P.ContainedIn N) (height : ℤ) :
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N root.val.1
    ∃ τ : Cube → Bool, CylPeriodic (matchingPeriodHom N) τ ∧
      (∀ c, MeetsW (P.liftComponent root) c →
        τ (c - (b, b, b)) = B.val.history.interface (c - (a, a, a))) ∧
      (cylEnergy (matchingPeriodHom N) τ : ℝ) -
        cylEnergy (matchingPeriodHom N) (matchingSurface N) = B.val.history.excess := by
  obtain ⟨τ, hτ, hagree, _, hE⟩ := auxiliaryNormalizedBlock_interfaceCopy_excess_with_support
    U s B h₃ P hP root hM hW N hN height
  exact ⟨τ, hτ, hagree, hE⟩

end
end TiltedIsing.Impl.RG
