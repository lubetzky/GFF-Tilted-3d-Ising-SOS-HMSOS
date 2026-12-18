-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionChainRealization
import TiltedIsing.Impl.RG.JetKernelOneStepContraction
import TiltedIsing.Impl.RG.JetKernelOneStepHistorySum
import Mathlib.Tactic

/-! # Bijection of complete finite-section correction addresses and labelled chains -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The canonical branch data at order `k+1`, with the native slot
counts of the tagged degree-four correction. -/
abbrev PhysicalT3ChainCutDatum (F : PhysicalT3PlaneShellCutoff) (k : ℕ) :=
  {d : JetKernelOneStepColorDatum (k+2) //
    (⟨k,d⟩ : Σ j : ℕ, JetKernelOneStepColorDatum (j+2)) ∈ F.branch ∧
      d.pairs = k+1 ∧ d.external = 4}

instance physicalT3ChainCutDatumFinite (F : PhysicalT3PlaneShellCutoff) (k : ℕ) :
    Finite (PhysicalT3ChainCutDatum F k) :=
  Finite.of_injective (fun d => (⟨⟨k,d.val⟩,d.property.1⟩ : ↥F.branch)) (by
    intro a b h
    apply Subtype.ext
    exact eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2)

/-- The original colour datum, the tagged primitive child and the
production vertex. The tag records the degree-four input of `[u zⁿ]`. -/
abbrev PhysicalT3TaggedCorrectionAddress (F : PhysicalT3PlaneShellCutoff) (k : ℕ) :=
  Σ d : PhysicalT3ChainCutDatum F k,
    {tag : Fin (k+2) // ∀ i, (d.val.family.words i).length = if i = tag then 4 else 2} ×
      PhysicalT3ProductionVertex d.val.family [] (F.internal d.val.pairs)

noncomputable instance physicalT3TaggedCorrectionAddressFinite (F : PhysicalT3PlaneShellCutoff) (k : ℕ) :
    Finite (PhysicalT3TaggedCorrectionAddress F k) := by
  classical
  letI (d : PhysicalT3ChainCutDatum F k) : Finite
      ({tag : Fin (k+2) // ∀ i, (d.val.family.words i).length = if i = tag then 4 else 2} ×
        PhysicalT3ProductionVertex d.val.family [] (F.internal d.val.pairs)) := by
    letI : Fintype (PhysicalT3ProductionVertex d.val.family [] (F.internal d.val.pairs)) :=
      inferInstanceAs (Fintype ((Fin ([] : SourceWord).length → Fin (k+2)) ×
        Equiv.Perm (Fin d.val.external) × (↥(F.internal d.val.pairs) ×
          JetKernelOneStepWickHistories d.val.family.blackVertex d.val.family.whiteVertex)))
    infer_instance
  unfold PhysicalT3TaggedCorrectionAddress
  infer_instance

/-- The original full receiving word before the output permutation. -/
@[expose] noncomputable def physicalT3_chainAddress_external {ι : Type*} (coord : ι → JetLeg × Pt)
    (output : Fin 4 → ι) {F : PhysicalT3PlaneShellCutoff} {k : ℕ}
    (a : PhysicalT3TaggedCorrectionAddress F k) (i : Fin a.1.val.external) : JetLeg × Pt :=
  coord (output (Fin.cast a.1.property.2.2 i))

/-- Colour preservation on a native branch whose receiving count is four. -/
@[expose] def physicalT3ChainColorSupportAt {ι : Type*} (coord : ι → JetLeg × Pt)
    (output : Fin 4 → ι) {n q t : ℕ} (ht : t = 4)
    {a : GaussianOccurrenceFamily (Fin (n+1)) (q+q+t)}
    {S : Finset (Fin (q+q) → JetLeg × Pt)}
    (v : PhysicalT3ProductionVertex a [] S) (tag : Fin (n+1)) : Prop := by
  subst t
  exact physicalT3QuarticCorrectionColorSupport v tag (Prod.fst ∘ coord ∘ output)
    (Prod.snd ∘ coord ∘ output)

/-- The physical section, passing native child masks and colour-preserving
selected pairs of an actual tagged correction address. -/
@[expose] def PhysicalT3ChainAddressSupport {ι : Type*} (coord : ι → JetLeg × Pt)
    (output : Fin 4 → ι) {F : PhysicalT3PlaneShellCutoff} {k : ℕ}
    (a : PhysicalT3TaggedCorrectionAddress F k) : Prop :=
  let ext := physicalT3_chainAddress_external coord output a
  (∀ j, a.2.2.2.2.1.val j ∈ Set.range coord) ∧
  (∀ i, a.1.val.mask i (Prod.fst ∘ physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) a.2.2 i)) ∧
  physicalT3ChainColorSupportAt coord output a.1.property.2.2 a.2.2 a.2.1.val

/-- Each supported original address determines exactly one full placement. -/
theorem physicalT3_chainAddress_existsUnique_placement {ι : Type*} (coord : ι → JetLeg × Pt)
    (inj : Function.Injective coord) (output : Fin 4 → ι)
    {F : PhysicalT3PlaneShellCutoff} {k : ℕ} (a : PhysicalT3TaggedCorrectionAddress F k)
    (h : PhysicalT3ChainAddressSupport coord output a) :
    ∃! b : PhysicalT3ChainPlacements (fun i => decide ((coord i).1.1.val % 2 = 0)) output (k+1),
      PhysicalT3ChainRealizes coord a.1.property.2.2 a.1.val.family (F := F) a.2.2 a.2.1.val b := by
  rcases a with ⟨⟨d,hd,hq,ht⟩,⟨tag,hlen⟩,v⟩
  obtain ⟨hz,_,hcol⟩ := h
  -- Work with the native pair and output counts only here.
  have aux {q t : ℕ} (hq : q = k+1) (ht : t = 4)
      (a : GaussianOccurrenceFamily (Fin (k+2)) (q+q+t))
      (v : PhysicalT3ProductionVertex a [] (F.internal q))
      (hlen : ∀ i, (a.words i).length = if i = tag then 4 else 2)
      (hz : ∀ j, v.2.2.1.val j ∈ Set.range coord)
      (hcol : physicalT3ChainColorSupportAt coord output ht v tag) :
      ∃! b : PhysicalT3ChainPlacements (fun i => decide ((coord i).1.1.val % 2 = 0)) output (k+1),
        PhysicalT3ChainRealizes coord ht a (F := F) v tag b := by
    subst q
    subst t
    choose z hzi using hz
    let coords := Fin.append z (output ∘ v.2.1)
    have hc : physicalT3PlaneOccurrences (Prod.fst ∘ coord ∘ output)
        (Prod.snd ∘ coord ∘ output) v = coord ∘ coords := by
      funext j
      refine j.addCases (fun i => ?_) (fun i => ?_)
      · simp only [physicalT3PlaneOccurrences, jetKernelOneStepOccurrences, Fin.append_left, Function.comp_apply, coords]
        exact (hzi i).symm
      · simp only [physicalT3PlaneOccurrences, jetKernelOneStepOccurrences, Fin.append_right, Function.comp_apply, coords]
    obtain ⟨b,hb⟩ := physicalT3_chainPlacementMatches_exists coord inj output a F v tag hlen coords
      (congrFun hc) hcol
    refine ⟨b,(physicalT3_chainPlacementMatches_iff_realizes coord inj output a F v tag coords b hc).mp hb,
      fun b' h' => ?_⟩
    have hb' :=
      (physicalT3_chainPlacementMatches_iff_realizes coord inj output a F v tag coords b' hc).mpr h'
    exact physicalT3_chainPlacementMatches_unique _ output a v.2.2.2 v.2.1 tag hlen coords b' b hb' hb
  exact aux hq ht _ v hlen hz hcol

/-- A realized placement lies inside the section and has a
colour-preserving native matching. -/
theorem physicalT3_chainAddressSupport_of_realizes {ι : Type*} (coord : ι → JetLeg × Pt)
    (output : Fin 4 → ι) {F : PhysicalT3PlaneShellCutoff} {k : ℕ}
    (a : PhysicalT3TaggedCorrectionAddress F k)
    (b : PhysicalT3ChainPlacements (fun i => decide ((coord i).1.1.val % 2 = 0)) output (k+1))
    (h : PhysicalT3ChainRealizes coord a.1.property.2.2 a.1.val.family (F := F) a.2.2 a.2.1.val b)
    (hm : ∀ i, a.1.val.mask i (Prod.fst ∘ physicalT3PlaneChildWord
      (Prod.fst ∘ physicalT3_chainAddress_external coord output a)
      (Prod.snd ∘ physicalT3_chainAddress_external coord output a) a.2.2 i)) :
    PhysicalT3ChainAddressSupport coord output a := by
  refine ⟨?_,hm,?_⟩
  · obtain ⟨_,e,_,_,_,_,_,_,_,_,hfull⟩ := h
    intro j
    refine ⟨physicalT3ChainCoordinates b (e (Fin.castAdd a.1.val.external j)),?_⟩
    have h := congrFun hfull (Fin.castAdd a.1.val.external j)
    simpa only [physicalT3PlaneOccurrences, jetKernelOneStepOccurrences, Fin.append_left, Function.comp_apply] using h.symm
  · have aux {q t : ℕ} (ht : t = 4) (f : GaussianOccurrenceFamily (Fin (k+2)) (q+q+t))
        (v : PhysicalT3ProductionVertex f [] (F.internal q)) (tag : Fin (k+2))
        (h : PhysicalT3ChainRealizes coord ht f (F := F) v tag b) :
        physicalT3ChainColorSupportAt coord output ht v tag := by
      subst t
      exact physicalT3_chainRealizes_colorSupport coord f F v tag b h
    exact aux a.1.property.2.2 _ _ _ h

/-- A given placement has a unique preimage when the finite cut contains
its original branch and the complete internal section. -/
theorem physicalT3_chainPlacement_existsUnique_address_of_completeCut {ι : Type*} (coord : ι → JetLeg × Pt)
    (output : Fin 4 → ι) {F : PhysicalT3PlaneShellCutoff} {k : ℕ}
    (b : PhysicalT3ChainPlacements (fun i => decide ((coord i).1.1.val % 2 = 0)) output (k+1))
    (hD : (⟨k,(physicalT3ChainPlacementDatum coord b).val⟩ :
      Σ j : ℕ, JetKernelOneStepColorDatum (j+2)) ∈ F.branch)
    (hS : ∀ q (z : Fin (q+q) → ι), (coord ∘ z) ∈ F.internal q) :
    ∃! a : {a : PhysicalT3TaggedCorrectionAddress F k // PhysicalT3ChainAddressSupport coord output a},
      PhysicalT3ChainRealizes coord a.val.1.property.2.2 a.val.1.val.family
        (F := F) a.val.2.2 a.val.2.1.val b := by
  let D := physicalT3ChainPlacementDatum coord b
  let d : PhysicalT3ChainCutDatum F k := ⟨D.val,hD,D.property.1,D.property.2⟩
  have hlen (i : Fin (k+2)) :
      (D.val.family.words i).length = if i = b.2.2.1 none then 4 else 2 :=
    (D.val.length i).trans (physicalT3_chainChildDegree_add_two b.2.2.1 i)
  obtain ⟨v,hv,hm⟩ := physicalT3_chainPlacement_realizes_of_internalCut coord F b hS
  let a : PhysicalT3TaggedCorrectionAddress F k := ⟨d,⟨b.2.2.1 none,hlen⟩,v⟩
  refine ⟨⟨a,physicalT3_chainAddressSupport_of_realizes coord output a b hv hm⟩,hv,?_⟩
  rintro ⟨⟨d',tag',v'⟩,hs'⟩ hv'
  apply Subtype.ext
  have hd : d' = d := Subtype.ext
    (physicalT3_chainRealizes_eq_datum coord F d'.val d'.property.2.2 v' tag'.val b hv' hs'.2.1)
  subst d'
  have ht : tag' = ⟨b.2.2.1 none,hlen⟩ := Subtype.ext hv'.1.symm
  subst tag'
  have he := physicalT3_chainRealizes_unique_vertex coord d.property.2.1 d.property.2.2
    d.val.family F v' v (b.2.2.1 none) b hv' hv
  exact congrArg (fun v => (⟨d,⟨b.2.2.1 none,hlen⟩,v⟩ : PhysicalT3TaggedCorrectionAddress F k)) he

/-- On the complete finite section, the map following the native
selected pairs to the four receiving slots is a bijection onto the
section chain assignments with their labelled orbit. -/
theorem physicalT3_chainAddressEquiv_of_completeCut {ι : Type*} (coord : ι → JetLeg × Pt)
    (inj : Function.Injective coord) (output : Fin 4 → ι)
    (F : PhysicalT3PlaneShellCutoff) (k : ℕ)
    (hD : ∀ b : PhysicalT3ChainPlacements (fun i => decide ((coord i).1.1.val % 2 = 0)) output (k+1),
      (⟨k,(physicalT3ChainPlacementDatum coord b).val⟩ :
        Σ j : ℕ, JetKernelOneStepColorDatum (j+2)) ∈ F.branch)
    (hS : ∀ q (z : Fin (q+q) → ι), (coord ∘ z) ∈ F.internal q) :
    ∃ e : {a : PhysicalT3TaggedCorrectionAddress F k // PhysicalT3ChainAddressSupport coord output a}
        ≃ PhysicalT3ChainPlacements (fun i => decide ((coord i).1.1.val % 2 = 0)) output (k+1),
      ∀ a, PhysicalT3ChainRealizes coord a.val.1.property.2.2 a.val.1.val.family
        (F := F) a.val.2.2 a.val.2.1.val (e a) := by
  classical
  let A := {a : PhysicalT3TaggedCorrectionAddress F k // PhysicalT3ChainAddressSupport coord output a}
  let f (a : A) := (physicalT3_chainAddress_existsUnique_placement coord inj output a.val a.property).exists.choose
  have hf (a : A) := (physicalT3_chainAddress_existsUnique_placement coord inj output a.val a.property).exists.choose_spec
  let g b := (physicalT3_chainPlacement_existsUnique_address_of_completeCut coord output b (hD b) hS).exists.choose
  have hg b := (physicalT3_chainPlacement_existsUnique_address_of_completeCut coord output b (hD b) hS).exists.choose_spec
  have hl (a : A) : g (f a) = a := (physicalT3_chainPlacement_existsUnique_address_of_completeCut
    coord output (f a) (hD (f a)) hS).unique (hg (f a)) (hf a)
  have hr b : f (g b) = b := (physicalT3_chainAddress_existsUnique_placement
    coord inj output (g b).val (g b).property).unique (hf (g b)) (hg b)
  exact ⟨⟨f,g,hl,hr⟩,hf⟩

end TiltedIsing.Impl.RG.Packet3
