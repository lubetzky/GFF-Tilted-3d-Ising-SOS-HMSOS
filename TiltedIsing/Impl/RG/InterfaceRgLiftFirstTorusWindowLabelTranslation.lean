-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstTorusWindowBlockTranslation
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstTorusReferenceMarkTranslation
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorLabelEligibility
import TiltedIsing.Impl.RG.CanonicalTranslationGeometry

/-! # Translated label eligibility for the actual lift-first torus gas -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n a b : ℕ+}
local notation "Λ" => diagonalLattice n a b

private theorem mem_quotientProjectedCarrier (s : U.family.Sector)
    (hperiod : ∀ d ∈ (U.sectorEquiv s).periodLattice, diagProj d ∈ Λ)
    (x : U.family.Label (some s)) (q : QuotientHexVertex Λ) :
    q ∈ quotientHex Λ '' U.projectedCarrier (some s) x ↔
      ∃ b₀ : Bond, (U.auxiliaryPlaquetteEquiv s).symm
        (interfaceCylinderPlaquetteProjection (U.sectorEquiv s) b₀) ∈ U.family.carrier (some s) x ∧
        ∃ v ∈ projectedPlaquetteTriangles b₀, quotientHex Λ v = q := by
  let S := U.sectorEquiv s
  let e := U.auxiliaryPlaquetteEquiv s
  let N := (U.family.carrier (some s) x).map e.toEmbedding
  have hconn : ((interfaceCylinderPlaquetteGraph S).induce (N : Set _)).Connected := by
    let f : ((U.family.graph (some s)).induce
        (U.family.carrier (some s) x : Set _)) →g
        ((interfaceCylinderPlaquetteGraph S).induce (N : Set _)) :=
      { toFun := fun p => ⟨e p.val, Finset.mem_map.mpr ⟨p.val, p.property, rfl⟩⟩
        map_rel' := fun {p r} h => (U.auxiliaryGraph_matches s p.val r.val).mp h }
    apply (U.family.carrier_connected (some s) x).map f
    intro p
    obtain ⟨r, hr, he⟩ := Finset.mem_map.mp p.property
    exact ⟨⟨r, hr⟩, Subtype.ext he⟩
  have read (root : InterfaceCylinderLiftRoot S N) :
      q ∈ quotientHex Λ '' interfaceConnectedCarrierProjection S N root ↔
        ∃ b₀ : Bond, e.symm (interfaceCylinderPlaquetteProjection S b₀) ∈ U.family.carrier (some s) x ∧
          ∃ v ∈ projectedPlaquetteTriangles b₀, quotientHex Λ v = q := by
    constructor
    · rintro ⟨v, ⟨b₀, hb, hv⟩, rfl⟩
      refine ⟨b₀, ?_, v, hv, rfl⟩
      obtain ⟨p, hp, he⟩ := Finset.mem_map.mp hb.1
      exact ((e.symm_apply_eq.mpr he.symm).symm) ▸ hp
    · rintro ⟨b₀, hb, v, hv, rfl⟩
      have hbN : interfaceCylinderPlaquetteProjection S b₀ ∈ N :=
        Finset.mem_map.mpr ⟨_, hb, e.apply_symm_apply _⟩
      obtain ⟨b₁, hb₁, he⟩ := interfaceConnectedCarrierLift_projects_onto S N hconn root hbN
      let d := b₁.1 - b₀.1
      have hd : d ∈ S.periodLattice :=
        QuotientAddGroup.eq_iff_sub_mem.mp (congrArg Prod.snd he)
      have hshift : interfaceTranslateBond d b₀ = b₁ := by
        apply Prod.ext
        · change b₀.1 + (b₁.1 - b₀.1) = b₁.1
          abel
        · exact (congrArg Prod.fst he).symm
      refine ⟨translateHex (diagProj d) v, ⟨b₁, hb₁, ?_⟩, quotientHex_translate_period (hperiod d hd) v⟩
      change translateHex (diagProj d) v ∈ (projectedPlaquetteTriangles b₁ : Set HexVertex)
      rw [← hshift, projectedPlaquetteTriangles_translateBond]
      exact ⟨v, hv, rfl⟩
  exact read _

/-- Membership in the partial matching support translates on the quotient. -/
theorem auxiliaryLiftFirst_translatedWindow_support (t : HexCoord) (P : TorusPartialMatching Λ)
    (q : QuotientHexVertex Λ) :
    auxiliaryLiftFirstTorusVertexTranslation t q ∈ (auxiliaryLiftFirstTranslateTorusWindow t P).support ↔
      q ∈ P.support := by
  change (∃ i, (auxiliaryLiftFirstTorusVertexTranslation t q, i) ∈
    (auxiliaryLiftFirstTranslateTorusWindow t P).labels) ↔ ∃ i, (q, i) ∈ P.labels
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨⟨p, j⟩, hp, he⟩ := Finset.mem_map.mp hi
    change (auxiliaryLiftFirstTorusVertexTranslation t p, j) =
      (auxiliaryLiftFirstTorusVertexTranslation t q, i) at he
    exact ⟨j, ((auxiliaryLiftFirstTorusVertexTranslation t).injective (Prod.mk.inj he).1) ▸ hp⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, Finset.mem_map.mpr ⟨(q, i), hi, rfl⟩⟩

/-- On a projected bond, contact-face translation can be computed before quotienting. -/
theorem auxiliaryLiftFirst_contactFaceShift_bond (s s' : U.family.Sector)
    (h : (U.sectorEquiv s).periodLattice = (U.sectorEquiv s').periodLattice)
    (u : Cube) (b₀ : Bond) :
    auxiliaryLiftFirst_contactFaceShift U s s' h u ((U.auxiliaryPlaquetteEquiv s).symm
      (interfaceCylinderPlaquetteProjection (U.sectorEquiv s) b₀)) =
      (U.auxiliaryPlaquetteEquiv s').symm
        (interfaceCylinderPlaquetteProjection (U.sectorEquiv s') (interfaceTranslateBond u b₀)) := by
  apply (U.auxiliaryPlaquetteEquiv s').injective
  simp only [auxiliaryLiftFirst_contactFaceShift, interfaceSameCylinderPlaquetteEquiv,
    interfaceCylinderPlaquetteEquivOfPeriodEq, Equiv.trans_apply, Equiv.apply_symm_apply]
  have hc (c : Cube) : interfaceCylinderPeriodEquiv h (QuotientAddGroup.mk c) =
      QuotientAddGroup.mk c := by
    generalize (U.sectorEquiv s').periodLattice = B at h ⊢
    subst B
    rfl
  change (b₀.2, interfaceCylinderPeriodEquiv h (QuotientAddGroup.mk b₀.1) + QuotientAddGroup.mk u) =
    (b₀.2, QuotientAddGroup.mk (b₀.1 + u))
  rw [hc, QuotientAddGroup.mk_add]

/-- The translated matching window is connected whenever the source window is. -/
theorem auxiliaryLiftFirst_translatedWindow_connected (t : HexCoord) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) :
    ((quotientHoneycomb Λ).induce (auxiliaryLiftFirstTranslateTorusWindow t P).support).Connected := by
  let e : QuotientHexVertex Λ ≃ QuotientHexVertex Λ := auxiliaryLiftFirstTorusVertexTranslation t
  let Q := auxiliaryLiftFirstTranslateTorusWindow t P
  let f : ((quotientHoneycomb Λ).induce P.support) →g ((quotientHoneycomb Λ).induce Q.support) :=
    { toFun := fun q => ⟨e q.val, (auxiliaryLiftFirst_translatedWindow_support t P q.val).mpr q.property⟩
      map_rel' := by
        intro q r h
        obtain ⟨p, s, hp, hs, ha⟩ := (quotientHoneycomb_adj_iff Λ q.val r.val).mp h
        apply (quotientHoneycomb_adj_iff Λ (e q.val) (e r.val)).mpr
        refine ⟨translateHex (sortingTranslation t) p, translateHex (sortingTranslation t) s,
          (canonicalVertexTranslation_mk t p).trans (congrArg e hp),
          (canonicalVertexTranslation_mk t s).trans (congrArg e hs), ?_⟩
        have ht (z : HexVertex) : gridTriangleTranslate 1 (sortingTranslation t) z =
            translateHex (sortingTranslation t) z := by
          rcases z with ⟨w, color⟩
          simp [gridTriangleTranslate, translateHex, Prod.add_def]
        simpa only [ht] using (honeycomb_adj_gridTriangleTranslate 1 (sortingTranslation t) p s).mpr ha }
  apply hP.map f
  intro q
  obtain ⟨p, hp⟩ := e.surjective q.val
  exact ⟨⟨p, (auxiliaryLiftFirst_translatedWindow_support t P p).mp (hp.symm ▸ q.property)⟩, Subtype.ext hp⟩

/-- Translation carries the entire quotient triangle carrier of each ambient
contact label and preserves its mass and activity. -/
theorem auxiliaryLiftFirst_torusAmbientLabels_translate (hn : 3 ≤ (n : ℕ)) (t : HexCoord)
    (M : HoneycombTorusMatching Λ) :
    let N := auxiliaryLiftFirstTranslateTorusMatching t M
    let S := interfaceMatchingSectorOf n a b hn M
    let S' := interfaceMatchingSectorOf n a b hn N
    let s := U.sectorEquiv.symm S
    let s' := U.sectorEquiv.symm S'
    ∃ u : Cube, diagProj u = sortingTranslation t ∧
      (∀ c, auxiliaryReference S' c = auxiliaryReference S (c - u)) ∧
      ∃ hp : (U.sectorEquiv s).periodLattice = (U.sectorEquiv s').periodLattice,
      ∃ E : U.family.Label (some s) ≃ U.family.Label (some s'),
        ∀ x,
          quotientHex Λ '' U.projectedCarrier (some s') (E x) =
            auxiliaryLiftFirstTorusVertexTranslation t '' (quotientHex Λ '' U.projectedCarrier (some s) x) ∧
          (∀ p, auxiliaryLiftFirst_contactFaceShift U s s' hp u p ∈
            U.family.carrier (some s') (E x) ↔ p ∈ U.family.carrier (some s) x) ∧
          U.family.mass (some s') (E x) = U.family.mass (some s) x ∧
          ∀ β, contactActivity U.family β (some s') (E x) = contactActivity U.family β (some s) x := by
  intro N S S' s s'
  obtain ⟨v, hv, href, hp, L, hcarrier, hweight⟩ := auxiliaryLiftFirst_torusLabels_translate U hn t M
  let u := -v
  have hu : diagProj u = sortingTranslation t := by
    have h := congrArg Neg.neg hv
    simpa [u, diagProj, sub_eq_add_neg, add_comm] using h
  let f := auxiliaryLiftFirst_contactFaceShift U s s' hp u
  have read (x : U.family.Label (some s)) (p : U.family.Plaquette (some s)) :
      f p ∈ U.family.carrier (some s') (L x) ↔ p ∈ U.family.carrier (some s) x := by
    rw [hcarrier x (f p)]
    change (∃ q ∈ U.family.carrier (some s) x, f p = f q) ↔ _
    exact ⟨fun ⟨q, hq, h⟩ => f.injective h ▸ hq, fun h => ⟨p, h, rfl⟩⟩
  have project (B : InterfaceMatchingSector) (hB : diagonalLattice B.n B.Θ₁ B.Θ₂ = Λ)
      (d : Cube) (hd : d ∈ B.periodLattice) : diagProj d ∈ Λ := by
    rw [← hB]
    rw [InterfaceMatchingSector.periodLattice_eq_periodHom_range] at hd
    obtain ⟨w, rfl⟩ := hd
    change diagonalProjection _ ∈ _
    rw [matchingPeriodHom_projection]
    exact w.property
  have hx : U.sectorEquiv s = S := U.sectorEquiv.apply_symm_apply _
  have hy : U.sectorEquiv s' = S' := U.sectorEquiv.apply_symm_apply _
  have hperiod (d : Cube) (hd : d ∈ (U.sectorEquiv s).periodLattice) : diagProj d ∈ Λ :=
    project _ (by rw [hx]; rfl) d hd
  have hperiod' (d : Cube) (hd : d ∈ (U.sectorEquiv s').periodLattice) : diagProj d ∈ Λ :=
    project _ (by rw [hy]; rfl) d hd
  let e : QuotientHexVertex Λ ≃ QuotientHexVertex Λ := auxiliaryLiftFirstTorusVertexTranslation t
  have hb (b₀ : Bond) :
      f ((U.auxiliaryPlaquetteEquiv s).symm
        (interfaceCylinderPlaquetteProjection (U.sectorEquiv s) b₀)) =
      (U.auxiliaryPlaquetteEquiv s').symm
        (interfaceCylinderPlaquetteProjection (U.sectorEquiv s') (interfaceTranslateBond u b₀)) :=
    auxiliaryLiftFirst_contactFaceShift_bond U s s' hp u b₀
  have htriangle (p : HexVertex) : quotientHex Λ (translateHex (diagProj u) p) = e (quotientHex Λ p) := by
    rw [hu]
    exact canonicalVertexTranslation_mk t p
  have hcarrier' (x : U.family.Label (some s)) :
      quotientHex Λ '' U.projectedCarrier (some s') (L x) =
        e '' (quotientHex Λ '' U.projectedCarrier (some s) x) := by
    ext q
    rw [mem_quotientProjectedCarrier U s' hperiod']
    constructor
    · rintro ⟨b₁, hb₁, w, hw, rfl⟩
      let b₀ := interfaceTranslateBond (-u) b₁
      have hshift : interfaceTranslateBond u b₀ = b₁ := by
        rcases b₁ with ⟨c, i⟩
        simp [b₀, interfaceTranslateBond, add_assoc]
      rw [← hshift, ← hb b₀, read] at hb₁
      change w ∈ (projectedPlaquetteTriangles b₁ : Set HexVertex) at hw
      rw [← hshift, projectedPlaquetteTriangles_translateBond] at hw
      obtain ⟨p, hp', rfl⟩ := hw
      exact ⟨quotientHex Λ p, (mem_quotientProjectedCarrier U s hperiod x _).mpr ⟨b₀, hb₁, p, hp', rfl⟩,
        (htriangle p).symm⟩
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨b₀, hb₀, p, hp', rfl⟩ := (mem_quotientProjectedCarrier U s hperiod x r).mp hr
      refine ⟨interfaceTranslateBond u b₀, ?_, translateHex (diagProj u) p, ?_, htriangle p⟩
      · rw [← hb b₀, read]
        exact hb₀
      · change translateHex (diagProj u) p ∈ (projectedPlaquetteTriangles (interfaceTranslateBond u b₀) : Set HexVertex)
        rw [projectedPlaquetteTriangles_translateBond]
        exact ⟨p, hp', rfl⟩
  exact ⟨u, hu, fun c => by simpa [u, sub_eq_add_neg] using href c, hp,
    L, fun x => ⟨hcarrier' x, read x, hweight x⟩⟩

-- Statement (Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Definition 4.3 [`def:rg-admissible`]).
-- The actual contact label bijection restricts to the translated anchored
-- window. It carries the entire quotient triangle carrier, and preserves
-- the mass and activity of every eligible label.
theorem auxiliaryLiftFirst_torusWindowLabels_translate (hn : 3 ≤ (n : ℕ)) (t : HexCoord)
    (M : HoneycombTorusMatching Λ) (P : TorusPartialMatching Λ)
    (root : P.liftSupport) (hP : ((quotientHoneycomb Λ).induce P.support).Connected)
    (root' : (auxiliaryLiftFirstTranslateTorusWindow t P).liftSupport) :
    let N := auxiliaryLiftFirstTranslateTorusMatching t M
    let Q := auxiliaryLiftFirstTranslateTorusWindow t P
    let S := interfaceMatchingSectorOf n a b hn M
    let S' := interfaceMatchingSectorOf n a b hn N
    let s := U.sectorEquiv.symm S
    let s' := U.sectorEquiv.symm S'
    ∃ u : Cube, diagProj u = sortingTranslation t ∧
      (∀ c, auxiliaryReference S' c = auxiliaryReference S (c - u)) ∧
      ∃ hp : (U.sectorEquiv s).periodLattice = (U.sectorEquiv s').periodLattice,
      ∃ E : AuxiliaryLiftFirstTorusWindowLabel U hn M P root ≃
        AuxiliaryLiftFirstTorusWindowLabel U hn N Q root',
        ∀ x,
          quotientHex Λ '' U.projectedCarrier (some s') (E x).val =
            auxiliaryLiftFirstTorusVertexTranslation t '' (quotientHex Λ '' U.projectedCarrier (some s) x.val) ∧
          (∀ p, auxiliaryLiftFirst_contactFaceShift U s s' hp u p ∈
            U.family.carrier (some s') (E x).val ↔ p ∈ U.family.carrier (some s) x.val) ∧
          U.family.mass (some s') (E x).val = U.family.mass (some s) x.val ∧
          ∀ β, contactActivity U.family β (some s') (E x).val = contactActivity U.family β (some s) x.val := by
  intro N Q S S' s s'
  have hQ := auxiliaryLiftFirst_translatedWindow_connected t P hP
  obtain ⟨u, hu, href, hp, L, hL⟩ := auxiliaryLiftFirst_torusAmbientLabels_translate U hn t M
  let e : QuotientHexVertex Λ ≃ QuotientHexVertex Λ := auxiliaryLiftFirstTorusVertexTranslation t
  have eligible (x : U.family.Label (some s)) :
      (∃ d : Λ, interfaceTranslateHexSet d.val (U.projectedCarrier (some s) x) ⊆ P.liftComponent root) ↔
      ∃ d : Λ, interfaceTranslateHexSet d.val (U.projectedCarrier (some s') (L x)) ⊆ Q.liftComponent root' := by
    rw [auxiliaryLabelOverPattern_iff U s x P hP root,
      auxiliaryLabelOverPattern_iff U s' (L x) Q hQ root', (hL x).1]
    constructor
    · intro h q hq
      obtain ⟨p, hp', he⟩ := hq
      exact he ▸ (auxiliaryLiftFirst_translatedWindow_support t P p).mpr (h hp')
    · intro h p hp'
      exact (auxiliaryLiftFirst_translatedWindow_support t P p).mp (h (Set.mem_image_of_mem e hp'))
  exact ⟨u, hu, href, hp, L.subtypeEquiv eligible, fun x => hL x.val⟩

private theorem sectorPeriod_projects (S : InterfaceMatchingSector)
    (d : Cube) (hd : d ∈ S.periodLattice) :
    diagProj d ∈ diagonalLattice S.n S.Θ₁ S.Θ₂ := by
  rw [InterfaceMatchingSector.periodLattice_eq_periodHom_range] at hd
  obtain ⟨w, rfl⟩ := hd
  change diagonalProjection _ ∈ _
  rw [matchingPeriodHom_projection]
  exact w.property

private theorem translateHexSet_eq_image (d : HexCoord) (A : Set HexVertex) :
    interfaceTranslateHexSet d A = translateHex d '' A := by
  ext v
  simp only [interfaceTranslateHexSet, Set.mem_ofPred_eq, Set.mem_image]
  exact exists_congr (fun z => and_congr_right (fun _ => eq_comm))

private theorem sameProjectedFace (S : InterfaceMatchingSector) (b₀ b₁ : Bond)
    (h : interfaceCylinderPlaquetteProjection S b₀ = interfaceCylinderPlaquetteProjection S b₁) :
    let K := diagonalLattice S.n S.Θ₁ S.Θ₂
    quotientHex K '' (projectedPlaquetteTriangles b₀ : Set HexVertex) =
      quotientHex K '' (projectedPlaquetteTriangles b₁ : Set HexVertex) := by
  intro K
  let d := b₀.1 - b₁.1
  have hd : d ∈ S.periodLattice :=
    QuotientAddGroup.eq_iff_sub_mem.mp (congrArg Prod.snd h)
  have hb : b₀ = interfaceTranslateBond d b₁ := by
    apply Prod.ext
    · change b₀.1 = b₁.1 + (b₀.1 - b₁.1)
      abel
    · exact congrArg Prod.fst h
  have htri : ∀ v, quotientHex K (translateHex (diagProj d) v) = quotientHex K v :=
    quotientHex_translate_period (sectorPeriod_projects S d hd)
  rw [hb, projectedPlaquetteTriangles_translateBond, translateHexSet_eq_image, Set.image_image]
  exact congrArg (fun f : HexVertex → QuotientHexVertex K => f '' _) (funext htri)

private theorem meetsCarrier_iff
    (s : U.family.Sector) (hS : diagonalLattice (U.sectorEquiv s).n
      (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂ = Λ)
    (p : U.family.Plaquette (some s)) (l : U.family.Label (some s)) :
    interfacePlaquetteMeetsProjectedCarrier U (some s) p l ↔
      ∃ q ∈ quotientHex Λ '' U.projectedPlaquetteTriangles (some s) p,
        q ∈ quotientHex Λ '' U.projectedCarrier (some s) l := by
  unfold interfacePlaquetteMeetsProjectedCarrier
  dsimp only
  rw [hS]
  constructor
  · rintro ⟨z, hz, v, hv, d, hd⟩
    refine ⟨quotientHex Λ v, ⟨z, hz, ?_⟩, v, hv, rfl⟩
    rw [← hd, quotientHex_translate_period d.property]
  · rintro ⟨_, ⟨z, hz, rfl⟩, v, hv, he⟩
    obtain ⟨hd, hc⟩ := (quotientHex_eq_iff Λ v z).mp he
    refine ⟨z, hz, v, hv, ⟨v.1 - z.1, hd⟩, Prod.ext ?_ hc.symm⟩
    change z.1 + (v.1 - z.1) = v.1
    abel

private theorem contactTriangles_translate (t : HexCoord) (s s' : U.family.Sector)
    (hS' : diagonalLattice (U.sectorEquiv s').n (U.sectorEquiv s').Θ₁ (U.sectorEquiv s').Θ₂ = Λ)
    (hp : (U.sectorEquiv s).periodLattice = (U.sectorEquiv s').periodLattice)
    (u : Cube) (hu : diagProj u = sortingTranslation t) (p : U.family.Plaquette (some s)) :
    quotientHex Λ '' U.projectedPlaquetteTriangles (some s')
      (auxiliaryLiftFirst_contactFaceShift U s s' hp u p) =
      auxiliaryLiftFirstTorusVertexTranslation t '' (quotientHex Λ '' U.projectedPlaquetteTriangles (some s) p) := by
  let f := auxiliaryLiftFirst_contactFaceShift U s s' hp u
  let b := InterfaceCylinderPlaquette.liftOne (U.sectorEquiv s) (U.auxiliaryPlaquetteEquiv s p)
  let b' := InterfaceCylinderPlaquette.liftOne (U.sectorEquiv s') (U.auxiliaryPlaquetteEquiv s' (f p))
  have hb : interfaceCylinderPlaquetteProjection (U.sectorEquiv s') b' =
      interfaceCylinderPlaquetteProjection (U.sectorEquiv s') (interfaceTranslateBond u b) := by
    apply (U.auxiliaryPlaquetteEquiv s').symm.injective
    rw [show interfaceCylinderPlaquetteProjection (U.sectorEquiv s') b' =
        U.auxiliaryPlaquetteEquiv s' (f p) from interfaceCylinderPlaquetteProjection_liftOne _ _,
      Equiv.symm_apply_apply, ← auxiliaryLiftFirst_contactFaceShift_bond U s s' hp u b]
    congr 1
    rw [show interfaceCylinderPlaquetteProjection (U.sectorEquiv s) b =
      U.auxiliaryPlaquetteEquiv s p from interfaceCylinderPlaquetteProjection_liftOne _ _, Equiv.symm_apply_apply]
  have hproj := sameProjectedFace (U.sectorEquiv s') b' (interfaceTranslateBond u b) hb
  dsimp only at hproj
  rw [hS'] at hproj
  change quotientHex Λ '' (projectedPlaquetteTriangles b' : Set HexVertex) =
    auxiliaryLiftFirstTorusVertexTranslation t '' (quotientHex Λ '' (projectedPlaquetteTriangles b : Set HexVertex))
  rw [hproj, projectedPlaquetteTriangles_translateBond, translateHexSet_eq_image,
    Set.image_image, Set.image_image, hu]
  apply congrArg (fun f : HexVertex → QuotientHexVertex Λ => f '' _)
  funext v
  exact canonicalVertexTranslation_mk t v

private theorem translatedClosure (t : HexCoord) (s s' : U.family.Sector)
    (hS : diagonalLattice (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂ = Λ)
    (hS' : diagonalLattice (U.sectorEquiv s').n (U.sectorEquiv s').Θ₁ (U.sectorEquiv s').Θ₂ = Λ)
    (hp : (U.sectorEquiv s).periodLattice = (U.sectorEquiv s').periodLattice)
    (u : Cube) (hu : diagProj u = sortingTranslation t)
    (I : Finset (U.family.Plaquette (some s))) (x : U.family.Label (some s)) (y : U.family.Label (some s'))
    (hxy : quotientHex Λ '' U.projectedCarrier (some s') y =
      auxiliaryLiftFirstTorusVertexTranslation t '' (quotientHex Λ '' U.projectedCarrier (some s) x)) :
    let f := auxiliaryLiftFirst_contactFaceShift U s s' hp u
    (interfaceContactClosurePattern U (some s') (I.map f.toEmbedding) y).image Subtype.val =
      ((interfaceContactClosurePattern U (some s) I x).image Subtype.val).map f.toEmbedding := by
  intro f
  have read (w : Option U.family.Sector) (J : Finset (U.family.Plaquette w))
      (l : U.family.Label w) (p : U.family.Plaquette w) :
      p ∈ (interfaceContactClosurePattern U w J l).image Subtype.val ↔
        p ∈ J ∧ interfacePlaquetteMeetsProjectedCarrier U w p l := by
    simp only [Finset.mem_image, interfaceContactClosurePattern, Finset.mem_filter, Finset.mem_attach,
      true_and]
    exact ⟨fun ⟨q, hq, h⟩ => h ▸ ⟨q.property, hq⟩, fun ⟨hp, h⟩ => ⟨⟨p, hp⟩, h, rfl⟩⟩
  ext p'
  obtain ⟨p, rfl⟩ := f.surjective p'
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply, read, read, Finset.mem_map_equiv,
    Equiv.symm_apply_apply]
  refine and_congr_right (fun _ => ?_)
  rw [meetsCarrier_iff U s hS, meetsCarrier_iff U s' hS',
    show quotientHex Λ '' U.projectedPlaquetteTriangles (some s') (f p) = _ from
      contactTriangles_translate U t s s' hS' hp u hu p, hxy]
  let e : QuotientHexVertex Λ ≃ QuotientHexVertex Λ := auxiliaryLiftFirstTorusVertexTranslation t
  constructor
  · rintro ⟨q, ⟨p, hp, he⟩, r, hr, hrq⟩
    exact ⟨p, hp, e.injective (hrq.trans he.symm) ▸ hr⟩
  · rintro ⟨q, hq, hx⟩
    exact ⟨e q, Set.mem_image_of_mem e hq, Set.mem_image_of_mem e hx⟩

/-- The ambient reference mark equivalence carries the full tiling closure as
well as the contact share. This also applies to the mark-only sectors. -/
theorem auxiliaryLiftFirst_torusAmbientMarks_translate (hn : 3 ≤ (n : ℕ)) (t : HexCoord)
    (M : HoneycombTorusMatching Λ) :
    let N := auxiliaryLiftFirstTranslateTorusMatching t M
    let S := interfaceMatchingSectorOf n a b hn M
    let S' := interfaceMatchingSectorOf n a b hn N
    let s := U.sectorEquiv.symm S
    let s' := U.sectorEquiv.symm S'
    ∃ u : Cube, diagProj u = sortingTranslation t ∧
       physicalInterfaceCubeTranslate u (auxiliaryReference S) = auxiliaryReference S' ∧
      ∃ hp : (U.sectorEquiv s).periodLattice = (U.sectorEquiv s').periodLattice,
      ∃ E : AuxiliaryReferenceMark U s ≃ AuxiliaryReferenceMark U s',
        ∀ m, auxiliaryReferenceMarkFootprint U s' (E m) =
            (auxiliaryReferenceMarkFootprint U s m).map
              (auxiliaryLiftFirst_contactFaceShift U s s' hp u).toEmbedding ∧
          ∀ β, auxiliaryReferenceMarkWeight U s' β (E m) = auxiliaryReferenceMarkWeight U s β m := by
  intro N S S' s s'
  obtain ⟨u, hu, href, hp, L, hL⟩ := auxiliaryLiftFirst_torusAmbientLabels_translate U hn t M
  have hσ : physicalInterfaceCubeTranslate u (auxiliaryReference S) = auxiliaryReference S' :=
    funext (fun c => (href c).symm)
  have hσ' : physicalInterfaceCubeTranslate u (auxiliaryReference (U.sectorEquiv s)) =
      auxiliaryReference (U.sectorEquiv s') := by
    rw [U.sectorEquiv.apply_symm_apply S, U.sectorEquiv.apply_symm_apply S']
    exact hσ
  have hfin : (auxiliaryInterfacePlaquettes (U.sectorEquiv s')
      (physicalInterfaceCubeTranslate u (auxiliaryReference (U.sectorEquiv s)))).Finite := by
    rw [hσ']
    exact auxiliaryReference_plaquettes_finite _
  have hfaces := auxiliaryLiftFirst_contactFaces_translate U s s' hp u _
    (auxiliaryReference_plaquettes_finite _) hfin
  rw [hσ'] at hfaces
  let f := auxiliaryLiftFirst_contactFaceShift U s s' hp u
  have sites (x : U.family.Label (some s)) (p : U.family.Plaquette (some s)) :
      p ∈ auxiliaryReferenceMarkSites U s x ↔ f p ∈ auxiliaryReferenceMarkSites U s' (L x) := by
    simp only [auxiliaryReferenceMarkSites, Finset.mem_inter, hfaces, Finset.mem_map_equiv,
      Equiv.symm_apply_apply, f]
    exact and_congr_right (fun _ => ((hL x).2.1 p).symm)
  let E : AuxiliaryReferenceMark U s ≃ AuxiliaryReferenceMark U s' :=
    Equiv.sigmaCongr L (fun x => f.subtypeEquiv (sites x))
  have hS : diagonalLattice (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂ = Λ := by
    rw [U.sectorEquiv.apply_symm_apply S]
    rfl
  have hS' : diagonalLattice (U.sectorEquiv s').n (U.sectorEquiv s').Θ₁ (U.sectorEquiv s').Θ₂ = Λ := by
    rw [U.sectorEquiv.apply_symm_apply S']
    rfl
  refine ⟨u, hu, hσ, hp, E, fun m => ⟨?_, ?_⟩⟩
  · change (interfaceContactClosurePattern U (some s')
      (interfacePerturbedContactFaces U s' (auxiliaryReference (U.sectorEquiv s'))) (L m.1)).image
      Subtype.val = _
    rw [hfaces]
    exact translatedClosure U t s s' hS hS' hp u hu _ m.1 (L m.1) (hL m.1).1
  · intro β
    have card : (auxiliaryReferenceMarkSites U s m.1).card =
        (auxiliaryReferenceMarkSites U s' (L m.1)).card := by
      simpa only [Fintype.card_coe] using Fintype.card_congr (f.subtypeEquiv (sites m.1))
    change contactActivity U.family β (some s') (L m.1) /
        (auxiliaryReferenceMarkSites U s' (L m.1)).card =
      contactActivity U.family β (some s) m.1 / (auxiliaryReferenceMarkSites U s m.1).card
    rw [(hL m.1).2.2.2 β, card]

-- Statement (the proof of Proposition 3.28 [`prop:interface-perturbed-history-budget`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]).
/-- Translation reindexes the reference incidences of each eligible label and keeps its
contact share, with the interaction labels and their tiling closures carried by the
same equivalence. -/
theorem auxiliaryLiftFirst_torusWindowMarks_translate (hn : 3 ≤ (n : ℕ)) (t : HexCoord)
    (M : HoneycombTorusMatching Λ) (P : TorusPartialMatching Λ)
    (root : P.liftSupport) (hP : ((quotientHoneycomb Λ).induce P.support).Connected)
    (root' : (auxiliaryLiftFirstTranslateTorusWindow t P).liftSupport) :
    let N := auxiliaryLiftFirstTranslateTorusMatching t M
    let Q := auxiliaryLiftFirstTranslateTorusWindow t P
    let S := interfaceMatchingSectorOf n a b hn M
    let S' := interfaceMatchingSectorOf n a b hn N
    let s := U.sectorEquiv.symm S
    let s' := U.sectorEquiv.symm S'
    ∃ u : Cube, diagProj u = sortingTranslation t ∧
      physicalInterfaceCubeTranslate u (auxiliaryReference S) = auxiliaryReference S' ∧
      ∃ hp : (U.sectorEquiv s).periodLattice = (U.sectorEquiv s').periodLattice,
      ∃ (L : AuxiliaryLiftFirstTorusWindowLabel U hn M P root ≃
          AuxiliaryLiftFirstTorusWindowLabel U hn N Q root')
        (E : (Σ x : AuxiliaryLiftFirstTorusWindowLabel U hn M P root,
            ↥(auxiliaryReferenceMarkSites U s x.val)) ≃
          (Σ x : AuxiliaryLiftFirstTorusWindowLabel U hn N Q root',
            ↥(auxiliaryReferenceMarkSites U s' x.val))),
        (∀ x,
          quotientHex Λ '' U.projectedCarrier (some s') (L x).val =
            auxiliaryLiftFirstTorusVertexTranslation t '' (quotientHex Λ '' U.projectedCarrier (some s) x.val) ∧
          (∀ p, auxiliaryLiftFirst_contactFaceShift U s s' hp u p ∈
            U.family.carrier (some s') (L x).val ↔ p ∈ U.family.carrier (some s) x.val) ∧
          U.family.mass (some s') (L x).val = U.family.mass (some s) x.val ∧
          ∀ β, contactActivity U.family β (some s') (L x).val = contactActivity U.family β (some s) x.val) ∧
        (∀ x,
          (auxiliaryLiftFirstTorusWindowGas U hn N Q root' 0).lf (.inr (L x)) =
            ((auxiliaryLiftFirstTorusWindowGas U hn M P root 0).lf (.inr x)).map
              (auxiliaryLiftFirst_contactFaceShift U s s' hp u).toEmbedding) ∧
        ∀ m, (E m).1 = L m.1 ∧ (E m).2.val =
          auxiliaryLiftFirst_contactFaceShift U s s' hp u m.2.val ∧
          ∀ β, auxiliaryReferenceMarkWeight U s' β ⟨(E m).1.val, (E m).2⟩ =
            auxiliaryReferenceMarkWeight U s β ⟨m.1.val, m.2⟩ := by
  intro N Q S S' s s'
  obtain ⟨u, hu, href, hp, L, hL⟩ := auxiliaryLiftFirst_torusWindowLabels_translate
    U hn t M P root hP root'
  have hσ : physicalInterfaceCubeTranslate u (auxiliaryReference S) = auxiliaryReference S' :=
    funext (fun c => (href c).symm)
  have hσ' : physicalInterfaceCubeTranslate u (auxiliaryReference (U.sectorEquiv s)) =
      auxiliaryReference (U.sectorEquiv s') := by
    rw [U.sectorEquiv.apply_symm_apply S, U.sectorEquiv.apply_symm_apply S']
    exact hσ
  have hfin : (auxiliaryInterfacePlaquettes (U.sectorEquiv s')
      (physicalInterfaceCubeTranslate u (auxiliaryReference (U.sectorEquiv s)))).Finite := by
    rw [hσ']
    exact auxiliaryReference_plaquettes_finite _
  have hfaces := auxiliaryLiftFirst_contactFaces_translate U s s' hp u _
    (auxiliaryReference_plaquettes_finite _) hfin
  rw [hσ'] at hfaces
  let f := auxiliaryLiftFirst_contactFaceShift U s s' hp u
  have sites (x : AuxiliaryLiftFirstTorusWindowLabel U hn M P root) (p : U.family.Plaquette (some s)) :
      p ∈ auxiliaryReferenceMarkSites U s x.val ↔ f p ∈ auxiliaryReferenceMarkSites U s' (L x).val := by
    simp only [auxiliaryReferenceMarkSites, Finset.mem_inter, hfaces, Finset.mem_map_equiv,
      Equiv.symm_apply_apply, f]
    exact and_congr_right (fun _ => ((hL x).2.1 p).symm)
  let E : (Σ x : AuxiliaryLiftFirstTorusWindowLabel U hn M P root,
      ↥(auxiliaryReferenceMarkSites U s x.val)) ≃
      (Σ x : AuxiliaryLiftFirstTorusWindowLabel U hn N Q root',
      ↥(auxiliaryReferenceMarkSites U s' x.val)) :=
    Equiv.sigmaCongr L (fun x => f.subtypeEquiv (sites x))
  have hS : diagonalLattice (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂ = Λ := by
    rw [U.sectorEquiv.apply_symm_apply S]
    rfl
  have hS' : diagonalLattice (U.sectorEquiv s').n (U.sectorEquiv s').Θ₁ (U.sectorEquiv s').Θ₂ = Λ := by
    rw [U.sectorEquiv.apply_symm_apply S']
    rfl
  have hfoot (x : AuxiliaryLiftFirstTorusWindowLabel U hn M P root) :
      (auxiliaryLiftFirstTorusWindowGas U hn N Q root' 0).lf (.inr (L x)) =
        ((auxiliaryLiftFirstTorusWindowGas U hn M P root 0).lf (.inr x)).map f.toEmbedding := by
    change (interfaceContactClosurePattern U (some s')
      (interfacePerturbedContactFaces U s' (auxiliaryReference (U.sectorEquiv s'))) (L x).val).image
      Subtype.val = _
    rw [hfaces]
    exact translatedClosure U t s s' hS hS' hp u hu _ x.val (L x).val (hL x).1
  refine ⟨u, hu, hσ, hp, L, E, hL, hfoot, fun m => ⟨rfl, rfl, ?_⟩⟩
  intro β
  have card : (auxiliaryReferenceMarkSites U s m.1.val).card =
      (auxiliaryReferenceMarkSites U s' (L m.1).val).card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr (f.subtypeEquiv (sites m.1))
  change contactActivity U.family β (some s') (L m.1).val /
      (auxiliaryReferenceMarkSites U s' (L m.1).val).card =
    contactActivity U.family β (some s) m.1.val / (auxiliaryReferenceMarkSites U s m.1.val).card
  rw [(hL m.1).2.2.2 β, card]

end
end TiltedIsing.Impl.RG
