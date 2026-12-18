-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockVerticalReindex
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorActivity

/-! # Transporting the owners of third-stage columns -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical

section Supports

variable {L L' : Type} [AddCommGroup L] [AddCommGroup L']
  {i : Fin 3} {G : L →+ Cube} {G' : L' →+ Cube} {S I S' I' : Cube → Bool}

private theorem axisPatch_support_iff (F : Finset (CylAxisDefect G i S))
    (hs : CylAxisDefectFamilySeparated F) (hp : combineCylAxisDefectFamily G i S F hs = I)
    (x : CylAxisSquareTorus G i) :
    (∃ d ∈ F, x ∈ d.support) ↔
      x ∈ (fun c : Cube => (QuotientAddGroup.mk (axisPlanePoint i c) : CylAxisSquareTorus G i)) ''
        {c | I c ≠ S c} := by
  constructor
  · rintro ⟨d, hd, hx⟩
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hv : v ∈ axisDefectSupport i d.configuration S := by
      rw [d.supportLiftEq]
      exact hx
    rw [axisDefectSupport_eq_changedCube_image] at hv
    obtain ⟨c, hc, rfl⟩ := hv
    have he := combineCylAxisDefectFamily_eq_on_support F hs d hd c hx
    rw [hp] at he
    exact ⟨c, fun hi => hc (he.symm.trans hi), rfl⟩
  · rintro ⟨c, hc, rfl⟩
    change I c ≠ S c at hc
    by_contra! h
    apply hc
    rw [← hp]
    exact combineCylAxisDefectFamily_eq_off_support F hs c h

private theorem axisPatch_defect_spin (F : Finset (CylAxisDefect G i S))
    (hs : CylAxisDefectFamilySeparated F) (hp : combineCylAxisDefectFamily G i S F hs = I)
    (d : CylAxisDefect G i S) (hd : d ∈ F) (c : Cube) :
    d.configuration c =
      if (QuotientAddGroup.mk (axisPlanePoint i c) : CylAxisSquareTorus G i) ∈ d.support then I c else S c := by
  split_ifs with h
  · rw [← hp]
    exact (combineCylAxisDefectFamily_eq_on_support F hs d hd c h).symm
  · by_contra hc
    have hm := axisDefectSupport_of_spin_ne i d.configuration S c hc
    rw [d.supportLiftEq] at hm
    exact h hm

private theorem transported_defect_spin {p q : Prop} [Decidable p] [Decidable q]
    {S I S' I' d d' : Bool} (hs : S' = S) (hi : I' = I)
    (hd : d = if p then I else S) (hd' : d' = if q then I' else S')
    (h : I ≠ S → (p ↔ q)) :
    d' = d := by
  rw [hd, hd', hs, hi]
  by_cases hdiff : I ≠ S
  · exact if_congr (h hdiff).symm rfl rfl
  · rw [not_ne_iff.mp hdiff]
    simp only [ite_self]

private theorem transferred_axisSupport_subset {E : Set (CylAxisSquareTorus G i)}
    {E' : Set (CylAxisSquareTorus G' i)}
    (e : E ≃ E') (ha : ∀ x y : E,
      CylAxisQuotientSqStarAdj G i x y → CylAxisQuotientSqStarAdj G' i (e x) (e y))
    (d : CylAxisDefect G i S) (hd : d.support ⊆ E)
    (F' : Finset (CylAxisDefect G' i S')) (hs' : CylAxisDefectFamilySeparated F')
    (hcover : ∀ y ∈ E', ∃ d' ∈ F', y ∈ d'.support)
    (d' : CylAxisDefect G' i S') (hd' : d' ∈ F')
    (x : E) (hx : x.val ∈ d.support) (hx' : (e x).val ∈ d'.support) :
    ∀ y : E, y.val ∈ d.support → (e y).val ∈ d'.support := by
  intro y hy
  have reach {v} (p : Relation.ReflTransGen
      (fun u v => u ∈ d.support ∧ v ∈ d.support ∧ CylAxisQuotientSqStarAdj G i u v) x.val v) :
      ∀ hv : v ∈ d.support, (e ⟨v, hd hv⟩).val ∈ d'.support := by
    induction p with
    | refl => exact fun _ => hx'
    | @tail u v _ huv ih =>
      intro hv
      let a : E := ⟨u, hd huv.1⟩
      let b : E := ⟨v, hd hv⟩
      obtain ⟨d₁, hd₁, hb⟩ := hcover (e b).val (e b).property
      by_cases h : d' = d₁
      · exact h.symm ▸ hb
      · exact (hs' d' hd' d₁ hd₁ h (e a).val (ih huv.1) (e b).val hb
          (Or.inr (ha a b huv.2.2))).elim
  exact reach (d.connected x.val y.val hx hy) hy

/-- Separated connected defect families pair along an adjacency-preserving support equivalence. -/
theorem axisFamilies_equiv_of_supportEquiv
    (F : Finset (CylAxisDefect G i S)) (hF : CylAxisDefectFamilySeparated F)
    (hFne : ∀ d ∈ F, d.support.Nonempty) (hp : combineCylAxisDefectFamily G i S F hF = I)
    (F' : Finset (CylAxisDefect G' i S')) (hF' : CylAxisDefectFamilySeparated F')
    (hF'ne : ∀ d ∈ F', d.support.Nonempty) (hp' : combineCylAxisDefectFamily G' i S' F' hF' = I')
    (q : Cube → CylAxisSquareTorus G i) (hq : q = fun c => QuotientAddGroup.mk (axisPlanePoint i c))
    (q' : Cube → CylAxisSquareTorus G' i) (hq' : q' = fun c => QuotientAddGroup.mk (axisPlanePoint i c))
    (e : ↥(q '' {c | I c ≠ S c}) ≃ ↥(q' '' {c | I' c ≠ S' c}))
    (ha : ∀ x y : ↥(q '' {c | I c ≠ S c}), CylAxisQuotientSqStarAdj G i x y ↔ CylAxisQuotientSqStarAdj G' i (e x) (e y)) :
    ∃ ef : (↥F) ≃ (↥F'), ∀ d x, x.val ∈ d.val.support ↔ (e x).val ∈ (ef d).val.support := by
  let E := q '' {c | I c ≠ S c}
  let E' := q' '' {c | I' c ≠ S' c}
  have cover (x) : (∃ d ∈ F, x ∈ d.support) ↔ x ∈ E := by
    dsimp only [E]; rw [hq]; exact axisPatch_support_iff F hF hp x
  have cover' (x) : (∃ d ∈ F', x ∈ d.support) ↔ x ∈ E' := by
    dsimp only [E']; rw [hq']; exact axisPatch_support_iff F' hF' hp' x
  have back (x y : E') : CylAxisQuotientSqStarAdj G' i x y →
      CylAxisQuotientSqStarAdj G i (e.symm x) (e.symm y) := by
    intro h
    apply (ha _ _).mpr
    simpa only [Equiv.apply_symm_apply] using h
  have matchAt (d : ↥F) (d' : ↥F') (x : E)
      (hx : x.val ∈ d.val.support) (hx' : (e x).val ∈ d'.val.support) :
      ∀ y : E, y.val ∈ d.val.support ↔ (e y).val ∈ d'.val.support := by
    have hd : d.val.support ⊆ E := fun _ h => (cover _).mp ⟨d.val, d.property, h⟩
    have hd' : d'.val.support ⊆ E' := fun _ h => (cover' _).mp ⟨d'.val, d'.property, h⟩
    intro y
    refine ⟨transferred_axisSupport_subset e (fun u v => (ha u v).mp) d.val hd F' hF'
      (fun z => (cover' z).mpr) d'.val d'.property x hx hx' y, ?_⟩
    intro hy
    have hxback : (e.symm (e x)).val ∈ d.val.support := by
      simpa only [Equiv.symm_apply_apply] using hx
    have h := transferred_axisSupport_subset e.symm back d'.val hd' F hF
      (fun z => (cover z).mpr) d.val d.property (e x) hx' hxback (e y) hy
    simpa only [Equiv.symm_apply_apply] using h
  have owner (d : ↥F) : ∃ d' : ↥F', ∀ x : E, x.val ∈ d.val.support ↔ (e x).val ∈ d'.val.support := by
    obtain ⟨x, hx⟩ := hFne d.val d.property
    let u : E := ⟨x, (cover x).mp ⟨d.val, d.property, hx⟩⟩
    obtain ⟨d', hd', hu⟩ := (cover' (e u).val).mpr (e u).property
    exact ⟨⟨d', hd'⟩, matchAt d ⟨d', hd'⟩ u hx hu⟩
  let f (d : ↥F) := (owner d).choose
  have hf (d : ↥F) := (owner d).choose_spec
  have hbij : Function.Bijective f := by
    constructor
    · intro d₁ d₂ he
      obtain ⟨x, hx⟩ := hFne d₁.val d₁.property
      let u : E := ⟨x, (cover x).mp ⟨d₁.val, d₁.property, hx⟩⟩
      have h₁ := (hf d₁ u).mp hx
      change (e u).val ∈ (f d₁).val.support at h₁
      rw [he] at h₁
      have h₂ := (hf d₂ u).mpr h₁
      apply Subtype.ext
      by_contra hn
      exact hF _ d₁.property _ d₂.property hn _ hx _ h₂ (Or.inl rfl)
    · intro d'
      obtain ⟨y, hy⟩ := hF'ne d'.val d'.property
      let v : E' := ⟨y, (cover' y).mp ⟨d'.val, d'.property, hy⟩⟩
      let u := e.symm v
      obtain ⟨d, hd, hu⟩ := (cover u.val).mpr u.property
      let z : ↥F := ⟨d, hd⟩
      have h₁ := (hf z u).mp hu
      have h₂ : (e u).val ∈ d'.val.support := by
        change (e (e.symm v)).val ∈ d'.val.support
        rwa [Equiv.apply_symm_apply]
      refine ⟨z, Subtype.ext ?_⟩
      by_contra hn
      exact hF' _ (f z).property _ d'.property hn _ h₁ _ h₂ (Or.inl rfl)
  exact ⟨Equiv.ofBijective f hbij, hf⟩

end Supports

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

/-- The third-stage defects of the copied block correspond bijectively
to the original defects. On an anchored changed column, membership in
a source defect support agrees with membership in the corresponding
destination defect support (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryNormalizedBlock_thirdStageCopy_familyEquiv
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆
      P.support)
    (N : InterfaceMatchingSector) (hL : diagonalLattice N.n N.Θ₁ N.Θ₂ = Λ)
    (hN : P.ContainedIn (hL ▸ N.planeMatching))
    (h₃M : AuxiliarySectorVerticalActive S₀) (h₃N : AuxiliarySectorVerticalActive N)
    (height : ℤ) :
    let N' : PeriodicHoneycombMatching Λ := hL ▸ N.planeMatching
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N' root.val.1
    let W := P.liftComponent root
    let S := B.val.history.lower.finalSurface
    let I := B.val.history.interface
    let G := matchingPeriodHom (S₀).planeMatching
    let G' := matchingPeriodHom N'
    let q (c : Cube) : CylAxisSquareTorus G 2 := QuotientAddGroup.mk (squareOfCube c)
    let q' (c : Cube) : CylAxisSquareTorus G' 2 := QuotientAddGroup.mk (squareOfCube c)
    ∃ S' I' : Cube → Bool,
      CylSurface G' S' ∧ CylInterface G' I' ∧ AntitoneIn 2 S' ∧ tetris 2 I' = S' ∧
      (∀ c, MeetsW W c → S' (c - (b, b, b)) = S (c - (a, a, a)) ∧
        I' (c - (b, b, b)) = I (c - (a, a, a))) ∧
      ∃ (F : Finset (CylAxisDefect G' 2 S')) (hsep : CylAxisDefectFamilySeparated F),
        (∀ d ∈ F, d.support.Nonempty) ∧ combineCylAxisDefectFamily G' 2 S' F hsep = I' ∧
        ∃ e : (↥B.val.history.verticalDefects) ≃ (↥F),
          ∀ (d : ↥B.val.history.verticalDefects) c, IsWCube W c →
            I (c - (a, a, a)) ≠ S (c - (a, a, a)) →
            (q (c - (a, a, a)) ∈ d.val.support ↔
              q' (c - (b, b, b)) ∈ (e d).val.support) := by
  intro N' a b W S I G G' q q'
  obtain ⟨S', I', hS', hI', hanti, hsort, hcopy, ⟨F, hsep, hne, hp⟩, e, ha, he⟩ :=
    auxiliaryNormalizedBlock_thirdStageCopy_supportEquiv U s B P hP root hM hW N hL hN h₃M h₃N height
  obtain ⟨ef, hef⟩ := axisFamilies_equiv_of_supportEquiv B.val.history.verticalDefects
    B.val.history.verticalSeparated B.val.history.verticalNonempty B.val.history.interfaceIsPatch.symm
    F hsep hne hp q rfl q' rfl e ha
  have hsupp (d : ↥B.val.history.verticalDefects) (c : Cube) (hc : IsWCube W c)
      (hdiff : I (c - (a, a, a)) ≠ S (c - (a, a, a))) :
      q (c - (a, a, a)) ∈ d.val.support ↔ q' (c - (b, b, b)) ∈ (ef d).val.support := by
    let x : ↥(q '' {c | I c ≠ S c}) := ⟨q (c - (a, a, a)), _, hdiff, rfl⟩
    have hx := hef d x
    have hy : (e x).val = q' (c - (b, b, b)) := he c hc hdiff
    rwa [hy] at hx
  exact ⟨S', I', hS', hI', hanti, hsort, hcopy, F, hsep, hne, hp, ef, hsupp⟩

/-- The reindexed defects agree individually on the anchored cubes,
including cubes where the complete patch agrees with its reference
(the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryNormalizedBlock_thirdStageCopy_defectSpinEquiv
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆
      P.support)
    (N : InterfaceMatchingSector) (hL : diagonalLattice N.n N.Θ₁ N.Θ₂ = Λ)
    (hN : P.ContainedIn (hL ▸ N.planeMatching))
    (h₃M : AuxiliarySectorVerticalActive S₀) (h₃N : AuxiliarySectorVerticalActive N)
    (height : ℤ) :
    let N' : PeriodicHoneycombMatching Λ := hL ▸ N.planeMatching
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N' root.val.1
    let W := P.liftComponent root
    let S := B.val.history.lower.finalSurface
    let I := B.val.history.interface
    let G := matchingPeriodHom (S₀).planeMatching
    let G' := matchingPeriodHom N'
    let q (c : Cube) : CylAxisSquareTorus G 2 := QuotientAddGroup.mk (squareOfCube c)
    let q' (c : Cube) : CylAxisSquareTorus G' 2 := QuotientAddGroup.mk (squareOfCube c)
    ∃ S' I' : Cube → Bool,
      CylSurface G' S' ∧ CylInterface G' I' ∧ AntitoneIn 2 S' ∧ tetris 2 I' = S' ∧
      (∀ c, MeetsW W c → S' (c - (b, b, b)) = S (c - (a, a, a)) ∧
        I' (c - (b, b, b)) = I (c - (a, a, a))) ∧
      ∃ (F : Finset (CylAxisDefect G' 2 S')) (hsep : CylAxisDefectFamilySeparated F),
        (∀ d ∈ F, d.support.Nonempty) ∧ combineCylAxisDefectFamily G' 2 S' F hsep = I' ∧
        ∃ e : (↥B.val.history.verticalDefects) ≃ (↥F),
          (∀ (d : ↥B.val.history.verticalDefects) c, IsWCube W c →
            I (c - (a, a, a)) ≠ S (c - (a, a, a)) →
            (q (c - (a, a, a)) ∈ d.val.support ↔
              q' (c - (b, b, b)) ∈ (e d).val.support)) ∧
          (∀ (d : ↥B.val.history.verticalDefects) c, IsWCube W c →
            (e d).val.configuration (c - (b, b, b)) = d.val.configuration (c - (a, a, a))) := by
  intro N' a b W S I G G' q q'
  obtain ⟨S', I', hS', hI', hanti, hsort, hcopy, F, hsep, hne, hp, ef, hsupp⟩ :=
    auxiliaryNormalizedBlock_thirdStageCopy_familyEquiv U s B P hP root hM hW
      N hL hN h₃M h₃N height
  refine ⟨S', I', hS', hI', hanti, hsort, hcopy, F, hsep, hne, hp, ef, hsupp, ?_⟩
  intro d c hc
  have hdest := axisPatch_defect_spin F hsep hp (ef d).val (ef d).property (c - (b, b, b))
  have hsrc := axisPatch_defect_spin B.val.history.verticalDefects B.val.history.verticalSeparated
    B.val.history.interfaceIsPatch.symm d.val d.property (c - (a, a, a))
  obtain ⟨hSx, hIx⟩ := hcopy c ⟨0, hc 0⟩
  exact transported_defect_spin hSx hIx hsrc hdest (hsupp d c hc)

/-- Each history block of an actual marked gas configuration carries
its third-stage defect owners into a matching containing its raw pattern
(the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryGas_historyBlock_thirdStage_familyEquiv
    (h₃ : AuxiliarySectorVerticalActive S₀) (t : ℝ)
    (g : (auxiliaryNormalizedGasData U s t).Config)
    (B : AuxiliaryNormalizedBlock S₀) (hB : Sum.inl B ∈ g.support)
    (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hWin : (periodicPatternSupport (S₀).n (S₀).Θ₁ (S₀).Θ₂
      (auxiliaryGasPatternTiles U s t g) : Set _) ⊆ P.support)
    (N : HoneycombTorusMatching Λ) (hTiles : auxiliaryGasPatternTiles U s t g ⊆ canonicalMatchingTiles N)
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv (S₀).n (S₀).Θ₁ (S₀).Θ₂
      (S₀).localEmbedding N))
    (height : ℤ) :
    let N' := (interfaceMatchingSectorOf (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).localEmbedding N).planeMatching
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N' root.val.1
    let W := P.liftComponent root
    let S := B.val.history.lower.finalSurface
    let I := B.val.history.interface
    let G := matchingPeriodHom (S₀).planeMatching
    let G' := matchingPeriodHom N'
    let q (c : Cube) : CylAxisSquareTorus G 2 := QuotientAddGroup.mk (squareOfCube c)
    let q' (c : Cube) : CylAxisSquareTorus G' 2 := QuotientAddGroup.mk (squareOfCube c)
    ∃ S' I' : Cube → Bool,
      CylSurface G' S' ∧ CylInterface G' I' ∧ AntitoneIn 2 S' ∧ tetris 2 I' = S' ∧
      (∀ c, MeetsW W c → S' (c - (b, b, b)) = S (c - (a, a, a)) ∧
        I' (c - (b, b, b)) = I (c - (a, a, a))) ∧
      ∃ (F : Finset (CylAxisDefect G' 2 S')) (hsep : CylAxisDefectFamilySeparated F),
        (∀ d ∈ F, d.support.Nonempty) ∧ combineCylAxisDefectFamily G' 2 S' F hsep = I' ∧
        ∃ e : (↥B.val.history.verticalDefects) ≃ (↥F),
          ∀ (d : ↥B.val.history.verticalDefects) c, IsWCube W c →
            I (c - (a, a, a)) ≠ S (c - (a, a, a)) →
            (q (c - (a, a, a)) ∈ d.val.support ↔
              q' (c - (b, b, b)) ∈ (e d).val.support) := by
  have hW := auxiliaryGas_historyBlock_window_subset U s t g B hB P hWin
  let N₀ := interfaceMatchingSectorOf (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).localEmbedding N
  have h₃N : AuxiliarySectorVerticalActive N₀ :=
    auxiliaryGasPattern_verticalActive_of_block U s t h₃ g B hB N hTiles
  exact auxiliaryNormalizedBlock_thirdStageCopy_familyEquiv U s B P hP root hM hW
    N₀ rfl hN h₃ h₃N height

end TiltedIsing.Impl.RG
