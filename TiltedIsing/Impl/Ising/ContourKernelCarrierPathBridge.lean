-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelProbabilityBridge
public import TiltedIsing.Impl.Ising.ContourKernelGenericPathWeight

import Mathlib.Tactic

/-! # Carrier-parametric switching paths

The finite alternating-path union bound uses only the hard-core gas graph and a root predicate.
This removes the matching-cylinder contour type from the switching step
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising.ContourGas

open TiltedIsing.Impl.Ising
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable
variable {G : ContourGasCarrier}

/-- The source simple-path predicate for an arbitrary finite hard-core carrier. -/
def IsSimpleCarrierPath {V : Type} (S : Finset G.Carrier) (A : Finset V)
    (hits : V → G.Carrier → Prop) (removed : Set {γ : G.Carrier // γ ∈ S})
    (n : ℕ) (color : Fin 2) (i : {γ : G.Carrier // γ ∈ S})
    (q : ContourContinuation {γ : G.Carrier // γ ∈ S} n) : Prop :=
  n < S.card ∧
    (i :: contourContinuationList n q).Nodup ∧
    (i :: contourContinuationList n q).IsChain
      (fun γ δ : {γ : G.Carrier // γ ∈ S} => ¬ Compatible G γ.val δ.val) ∧
    (∃ v ∈ A, hits v i.val) ∧
    contourContinuationLast n i q ∈ removed ∧
    ∀ j k : Fin (n + 1), j ≠ k →
      (color.val + j.val) % 2 = (color.val + k.val) % 2 →
      Compatible G (contourPathVertex n i q j).val (contourPathVertex n i q k).val

/-- Finite path records for an arbitrary finite contour carrier. -/
abbrev SimpleCarrierPathData {V : Type} (S : Finset G.Carrier) (A : Finset V)
    (hits : V → G.Carrier → Prop) (removed : Set {γ : G.Carrier // γ ∈ S}) :=
  Σ n : Fin S.card, Σ color : Fin 2, Σ i : {γ : G.Carrier // γ ∈ S},
    {q : ContourContinuation {γ : G.Carrier // γ ∈ S} n.val //
      IsSimpleCarrierPath S A hits removed n.val color i q}

@[instance_reducible] noncomputable def simpleCarrierPathDataFintype
    {V : Type} (S : Finset G.Carrier) (A : Finset V) (hits : V → G.Carrier → Prop)
    (removed : Set {γ : G.Carrier // γ ∈ S}) : Fintype (SimpleCarrierPathData S A hits removed) := by
  classical
  letI : Fintype {γ : G.Carrier // γ ∈ S} := Fintype.ofFinite _
  exact Fintype.ofFinite _

/-- First and second samples prescribed by the alternating path. -/
def simpleCarrierPathFirstTypes {V : Type} {S : Finset G.Carrier} {A : Finset V}
    {hits : V → G.Carrier → Prop} {removed : Set {γ : G.Carrier // γ ∈ S}}
    (d : SimpleCarrierPathData S A hits removed) : Finset G.Carrier :=
  simpleContourPathFirstCarrierTypes (G := G) Subtype.val
    d.1.val d.2.1 d.2.2.1 d.2.2.2.1

def simpleCarrierPathSecondTypes {V : Type} {S : Finset G.Carrier} {A : Finset V}
    {hits : V → G.Carrier → Prop} {removed : Set {γ : G.Carrier // γ ∈ S}}
    (d : SimpleCarrierPathData S A hits removed) : Finset G.Carrier :=
  simpleContourPathSecondCarrierTypes (G := G) Subtype.val
    d.1.val d.2.1 d.2.2.1 d.2.2.2.1

/-- A pair of samples contains a path when both of its prescribed color classes occur. -/
def simpleCarrierPathOccurs {V : Type} {S S' : Finset G.Carrier} {A : Finset V}
    {hits : V → G.Carrier → Prop}
    (d : SimpleCarrierPathData S A hits {γ : {γ : G.Carrier // γ ∈ S} | γ.val ∉ S'})
    (p : GasAllowedPair (G := G) (S : Set G.Carrier) (S' : Set G.Carrier)) : Prop :=
  simpleCarrierPathFirstTypes d ⊆ p.1.val.val ∧
    simpleCarrierPathSecondTypes d ⊆ p.2.val.val

/-- Every removed-component event contains an occurring simple alternating path. -/
theorem removedComponentEvent_exists_simpleCarrierPath
    {V : Type} (S S' : Finset G.Carrier) (hS' : S' ⊆ S)
    (A : Finset V) (hits : V → G.Carrier → Prop)
    (p : GasAllowedPair (G := G) (S : Set G.Carrier) (S' : Set G.Carrier))
    (he : removedComponentEvent (G := G) (S : Set G.Carrier) (S' : Set G.Carrier)
      {γ | ∃ v ∈ A, hits v γ} p) :
    ∃ d : SimpleCarrierPathData S A hits
      {γ : {γ : G.Carrier // γ ∈ S} | γ.val ∉ S'},
      simpleCarrierPathOccurs d p := by
  classical
  letI : DecidableEq G.Carrier := fun a b => Classical.propDecidable (a = b)
  obtain ⟨α, γ, w, first, hα, hγrem, hw, hsupport, hcolor, hlast, hsame⟩ :=
    removedComponentEvent_exists_coloredPath_pairwiseCompatible p he
  have hSupportS : ∀ x ∈ w.support, x ∈ S := by
    intro x hx
    rcases Finset.mem_union.mp (hsupport x hx) with hxF | hxH
    · exact p.1.property hxF
    · exact hS' (p.2.property hxH)
  have hαS : α ∈ S := hSupportS α w.start_mem_support
  have hγS : γ ∈ S := hSupportS γ w.end_mem_support
  let i : {x // x ∈ S} := ⟨α, hαS⟩
  let q := walkToContourContinuation (gasUnionGraph (G := G)
    (p.1.val.val ∪ p.2.val.val)) w hSupportS
  have hlist : (i :: contourContinuationList w.length q) = walkSupportLifted w hSupportS := by
    have hi : i = ⟨α, hSupportS α w.start_mem_support⟩ := Subtype.ext rfl
    rw [hi]
    exact walkToContourContinuation_support
      (gasUnionGraph (G := G) (p.1.val.val ∪ p.2.val.val)) w hSupportS
  have hnd : (i :: contourContinuationList w.length q).Nodup := by
    rw [hlist]
    exact walkSupportLifted_nodup w hSupportS hw
  have hchain : (i :: contourContinuationList w.length q).IsChain
      (fun a b : {x // x ∈ S} => ¬ Compatible G a.val b.val) := by
    rw [hlist]
    apply walkSupportLifted_isChain w hSupportS
      (fun x y => ¬ Compatible G x y)
    intro x y hadj
    exact hadj.2.2.2
  have hroot : ∃ v ∈ A, hits v i.val := by
    rcases hα with ⟨v, hv, hh⟩
    exact ⟨v, hv, hh⟩
  have hremoved : contourContinuationLast w.length i q ∈
      {δ : {x // x ∈ S} | δ.val ∉ S'} := by
    have hlast' : contourContinuationLast w.length i q = (⟨γ, hγS⟩ : {x // x ∈ S}) := by
      change contourContinuationLast w.length
        ⟨α, hSupportS α w.start_mem_support⟩
        (walkToContourContinuation (gasUnionGraph (G := G)
          (p.1.val.val ∪ p.2.val.val)) w hSupportS) = _
      exact walkToContourContinuation_last
        (gasUnionGraph (G := G) (p.1.val.val ∪ p.2.val.val)) w hSupportS
    change (contourContinuationLast w.length i q).val ∉ S'
    rw [hlast']
    exact hγrem.2
  have hsame' : ∀ j k : Fin (w.length + 1), j ≠ k →
      ((contourPathStartingColor first).val + j.val) % 2 =
        ((contourPathStartingColor first).val + k.val) % 2 →
      Compatible G (contourPathVertex w.length i q j).val
        (contourPathVertex w.length i q k).val := by
    intro j k hjk hpar
    have hpar' : j.val % 2 = k.val % 2 := by
      cases first <;> simp [contourPathStartingColor] at hpar ⊢ <;> omega
    have hcolorEq := contourPathColor_eq_of_mod_two_eq first hpar'
    have hmemj := hcolor j
    have hmemk := hcolor k
    have hpathj : w.getVert j.val = (contourPathVertex w.length i q j).val := by
      change w.getVert j.val = (contourPathVertex w.length
        ⟨α, hSupportS α w.start_mem_support⟩
        (walkToContourContinuation (gasUnionGraph (G := G)
          (p.1.val.val ∪ p.2.val.val)) w hSupportS) j).val
      exact (walkToContourContinuation_getVert
        (gasUnionGraph (G := G) (p.1.val.val ∪ p.2.val.val)) w hSupportS j).symm
    have hpathk : w.getVert k.val = (contourPathVertex w.length i q k).val := by
      change w.getVert k.val = (contourPathVertex w.length
        ⟨α, hSupportS α w.start_mem_support⟩
        (walkToContourContinuation (gasUnionGraph (G := G)
          (p.1.val.val ∪ p.2.val.val)) w hSupportS) k).val
      exact (walkToContourContinuation_getVert
        (gasUnionGraph (G := G) (p.1.val.val ∪ p.2.val.val)) w hSupportS k).symm
    have hne : w.getVert j.val ≠ w.getVert k.val := by
      intro heq
      exact hjk (walk_getVert_injective_of_isPath w hw heq)
    cases hcol : contourPathColor first j.val with
    | false =>
        have hcol' : contourPathColor first k.val = false := by
          simpa [hcol] using hcolorEq.symm
        simp only [hcol, hcol'] at hmemj hmemk
        have hp := p.2.val.property hmemj hmemk hne
        rw [hpathj, hpathk] at hp
        exact hp
    | true =>
        have hcol' : contourPathColor first k.val = true := by
          simpa [hcol] using hcolorEq.symm
        simp only [hcol, hcol'] at hmemj hmemk
        have hp := p.1.val.property hmemj hmemk hne
        rw [hpathj, hpathk] at hp
        exact hp
  have hcolorParity : ∀ j : Fin (w.length + 1),
      (((contourPathStartingColor first).val + j.val) % 2 = 0) ↔
        contourPathColor first j.val = true := by
    intro j
    have hformula : contourPathColor first j.val =
        if j.val % 2 = 0 then first else !first := by
      by_cases hj : j.val % 2 = 0
      · have heq : j.val % 2 = 0 % 2 := by simpa using hj
        have h := contourPathColor_eq_of_mod_two_eq first heq
        simpa [hj, contourPathColor] using h
      · have hj' : j.val % 2 = 1 := by omega
        have heq : j.val % 2 = 1 % 2 := by simpa using hj'
        have h := contourPathColor_eq_of_mod_two_eq first heq
        simpa [hj', contourPathColor] using h
    rw [hformula]
    cases first <;> simp [contourPathStartingColor] <;> omega
  have hocc : ∀ j : Fin (w.length + 1),
      if ((contourPathStartingColor first).val + j.val) % 2 = 0 then
        (contourPathVertex w.length i q j).val ∈ p.1.val.val else
        (contourPathVertex w.length i q j).val ∈ p.2.val.val := by
    intro j
    have hmem := hcolor j
    have hpathj : w.getVert j.val = (contourPathVertex w.length i q j).val := by
      change w.getVert j.val = (contourPathVertex w.length
        ⟨α, hSupportS α w.start_mem_support⟩
        (walkToContourContinuation (gasUnionGraph (G := G)
          (p.1.val.val ∪ p.2.val.val)) w hSupportS) j).val
      exact (walkToContourContinuation_getVert
        (gasUnionGraph (G := G) (p.1.val.val ∪ p.2.val.val)) w hSupportS j).symm
    by_cases hpar : ((contourPathStartingColor first).val + j.val) % 2 = 0
    · have hc : contourPathColor first j.val = true := (hcolorParity j).mp hpar
      simpa [hpar, hc, hpathj] using hmem
    · have hc : contourPathColor first j.val = false := by
        cases hcol : contourPathColor first j.val with
        | false => rfl
        | true => exact (hpar ((hcolorParity j).mpr hcol)).elim
      simpa [hpar, hc, hpathj] using hmem
  let color := contourPathStartingColor first
  let jn : Fin S.card := ⟨w.length, walk_length_lt_card_of_support_subset w hSupportS hw⟩
  let q' : {q : ContourContinuation {x // x ∈ S} w.length //
      IsSimpleCarrierPath S A hits {δ : {x // x ∈ S} | δ.val ∉ S'}
        w.length color i q} := ⟨q, ⟨walk_length_lt_card_of_support_subset w hSupportS hw,
          hnd, hchain, hroot, hremoved, hsame'⟩⟩
  let d : SimpleCarrierPathData S A hits
      {δ : {x // x ∈ S} | δ.val ∉ S'} := ⟨jn, color, i, q'⟩
  refine ⟨d, ?_⟩
  constructor
  · intro δ hδ
    rcases Finset.mem_image.mp hδ with ⟨j, hj, hval⟩
    have hpar : (color.val + j.val) % 2 = 0 := (Finset.mem_filter.mp hj).2
    have hm := hocc j
    rw [if_pos hpar] at hm
    exact hval ▸ hm
  · intro δ hδ
    rcases Finset.mem_image.mp hδ with ⟨j, hj, hval⟩
    have hpar : (color.val + j.val) % 2 = 1 := (Finset.mem_filter.mp hj).2
    have hnot : ¬ (color.val + j.val) % 2 = 0 := by omega
    have hm := hocc j
    rw [if_neg hnot] at hm
    exact hval ▸ hm

/-- The exceptional-pair mass is bounded by the sum of activities of its simple colored paths. -/
theorem removedComponentEvent_mass_le_simpleCarrierPathProducts
    {V : Type} {z : G.Carrier → NNReal}
    (S S' : Finset G.Carrier) (hS' : S' ⊆ S) (A : Finset V)
    (hits : V → G.Carrier → Prop)
    (π : Law (G := G) z (S : Set G.Carrier))
    (ρ : Law (G := G) z (S' : Set G.Carrier)) :
    (∑' p : GasAllowedPair (G := G) (S : Set G.Carrier) (S' : Set G.Carrier),
      if removedComponentEvent (G := G) (S : Set G.Carrier) (S' : Set G.Carrier)
          {γ | ∃ v ∈ A, hits v γ} p then lawPMF π p.1 * lawPMF ρ p.2 else 0) ≤
      ∑' d : SimpleCarrierPathData S A hits
          {γ : {γ : G.Carrier // γ ∈ S} | γ.val ∉ S'},
        (∏ γ ∈ simpleCarrierPathFirstTypes d, (z γ : ENNReal)) *
          (∏ γ ∈ simpleCarrierPathSecondTypes d, (z γ : ENNReal)) := by
  classical
  letI := gasAllowedFamilyFintype (G := G) S
  letI := gasAllowedFamilyFintype (G := G) S'
  letI : Fintype (GasAllowedPair (G := G) (S : Set G.Carrier) (S' : Set G.Carrier)) := inferInstance
  letI : Fintype (SimpleCarrierPathData S A hits
      {γ : {γ : G.Carrier // γ ∈ S} | γ.val ∉ S'}) :=
    simpleCarrierPathDataFintype S A hits _
  let event : GasAllowedPair (G := G) (S : Set G.Carrier) (S' : Set G.Carrier) → Prop :=
    fun p => removedComponentEvent (G := G) (S : Set G.Carrier) (S' : Set G.Carrier)
      {γ | ∃ v ∈ A, hits v γ} p
  let occurs : SimpleCarrierPathData S A hits
      {γ : {γ : G.Carrier // γ ∈ S} | γ.val ∉ S'} →
      GasAllowedPair (G := G) (S : Set G.Carrier) (S' : Set G.Carrier) → Prop :=
    fun d p => simpleCarrierPathOccurs d p
  let pairMass : GasAllowedPair (G := G) (S : Set G.Carrier) (S' : Set G.Carrier) → ENNReal :=
    fun p => lawPMF π p.1 * lawPMF ρ p.2
  let pathMass : SimpleCarrierPathData S A hits
      {γ : {γ : G.Carrier // γ ∈ S} | γ.val ∉ S'} → ENNReal := fun d =>
    gasPairColoredCollectionsEventMass π ρ
      (simpleCarrierPathFirstTypes d) (simpleCarrierPathSecondTypes d)
  have hcover : ∀ p ∈ (Finset.univ : Finset
      (GasAllowedPair (G := G) (S : Set G.Carrier) (S' : Set G.Carrier))), event p →
        ∃ d ∈ (Finset.univ : Finset (SimpleCarrierPathData S A hits
          {γ : {γ : G.Carrier // γ ∈ S} | γ.val ∉ S'})), occurs d p := by
    intro p hp he
    obtain ⟨d, hd⟩ := removedComponentEvent_exists_simpleCarrierPath
      S S' hS' A hits p he
    exact ⟨d, Finset.mem_univ _, hd⟩
  have hpath : ∀ d ∈ (Finset.univ : Finset (SimpleCarrierPathData S A hits
      {γ : {γ : G.Carrier // γ ∈ S} | γ.val ∉ S'})),
      (∑ p ∈ (Finset.univ : Finset
        (GasAllowedPair (G := G) (S : Set G.Carrier) (S' : Set G.Carrier))),
        if occurs d p then pairMass p else 0) ≤ pathMass d := by
    intro d hd
    change (∑ p : GasAllowedPair (G := G) (S : Set G.Carrier) (S' : Set G.Carrier),
        if simpleCarrierPathOccurs d p then lawPMF π p.1 * lawPMF ρ p.2 else 0) ≤
      ∑' p : GasAllowedPair (G := G) (S : Set G.Carrier) (S' : Set G.Carrier),
        if gasPairContainsColoredCollections
          (simpleCarrierPathFirstTypes d) (simpleCarrierPathSecondTypes d) p then
          lawPMF π p.1 * lawPMF ρ p.2 else 0
    rw [tsum_fintype]
    apply Finset.sum_le_sum
    intro p hp
    rfl
  have h := finiteEventMass_le_sumPathOccurrenceMass
    (samples := (Finset.univ : Finset
      (GasAllowedPair (G := G) (S : Set G.Carrier) (S' : Set G.Carrier))))
    (paths := (Finset.univ : Finset (SimpleCarrierPathData S A hits
      {γ : {γ : G.Carrier // γ ∈ S} | γ.val ∉ S'})))
    (mass := pairMass) (event := event) (occurs := occurs) (pathMass := pathMass) hcover hpath
  calc
    _ ≤ ∑' d : SimpleCarrierPathData S A hits
          {γ : {γ : G.Carrier // γ ∈ S} | γ.val ∉ S'}, pathMass d := by
      simp only [tsum_fintype]
      simpa [event, pairMass, pathMass] using h
    _ ≤ _ := by
      simp only [tsum_fintype]
      apply Finset.sum_le_sum
      intro d hd
      change gasPairColoredCollectionsEventMass π ρ
          (simpleCarrierPathFirstTypes d) (simpleCarrierPathSecondTypes d) ≤ _
      calc
        _ = gasPairColoredCollectionOccurrenceMass π ρ
            (simpleCarrierPathFirstTypes d) (simpleCarrierPathSecondTypes d) :=
          gasPairColoredCollectionsEventMass_eq_occurrenceMass π ρ _ _
        _ ≤ _ := gasPairColoredCollectionOccurrenceMass_le_activityProduct π ρ _ _

private theorem carrierContinuationList_length {C : Type} :
    ∀ (n : ℕ) (q : ContourContinuation C n),
      (contourContinuationList n q).length = n := by
  intro n
  induction n with
  | zero => intro q; cases q; rfl
  | succ n ih =>
      intro q
      cases q with
      | mk q₀ qtail => simp [contourContinuationList, ih qtail]

private def carrierPathListIndex {C : Type} {n : ℕ} (i : C)
    (q : ContourContinuation C n) (j : Fin (n + 1)) :
    Fin (i :: contourContinuationList n q).length :=
  ⟨j.val, by rw [List.length_cons, carrierContinuationList_length n q]; exact j.isLt⟩

private theorem carrierPathVertex_eq_listGet {C : Type} :
    ∀ (n : ℕ) (i : C) (q : ContourContinuation C n) (j : Fin (n + 1)),
      contourPathVertex n i q j =
        (i :: contourContinuationList n q).get (carrierPathListIndex i q j) := by
  intro n
  induction n with
  | zero =>
      intro i q j
      cases q
      fin_cases j
      rfl
  | succ n ih =>
      intro i q j
      cases q with
      | mk q₀ qtail =>
          cases j using Fin.cases with
          | zero => rfl
          | succ j =>
              simpa [contourPathVertex, contourContinuationTuple,
                contourContinuationList, carrierPathListIndex] using ih q₀ qtail j

private theorem carrierPathVertex_injective_of_nodup {C : Type} {n : ℕ}
    (i : C) (q : ContourContinuation C n)
    (h : (i :: contourContinuationList n q).Nodup) :
    Function.Injective (contourPathVertex n i q) := by
  have hget : Function.Injective (List.get (i :: contourContinuationList n q)) :=
    h.injective_get
  intro j k hjk
  apply Fin.ext
  have hidx : carrierPathListIndex i q j = carrierPathListIndex i q k := by
    apply hget
    rw [← carrierPathVertex_eq_listGet n i q j,
      ← carrierPathVertex_eq_listGet n i q k]
    exact hjk
  simpa [carrierPathListIndex] using congrArg Fin.val hidx

private theorem alternatingCarrierProducts_eq_allVertices
    {C : Type} [DecidableEq C] {n : ℕ} (color : Fin 2)
    (vertex : Fin (n + 1) → C) (hinj : Function.Injective vertex)
    (w : C → ENNReal) :
    (∏ γ ∈ ((Finset.univ : Finset (Fin (n + 1))).filter
        (fun j => (color.val + j.val) % 2 = 0)).image vertex, w γ) *
      (∏ γ ∈ ((Finset.univ : Finset (Fin (n + 1))).filter
        (fun j => (color.val + j.val) % 2 = 1)).image vertex, w γ) =
      ∏ j : Fin (n + 1), w (vertex j) := by
  have hzero (j : Fin (n + 1)) : (color.val + j.val) % 2 = 1 ↔
      ¬ (color.val + j.val) % 2 = 0 := by omega
  rw [Finset.prod_image (fun j hj k hk h => hinj h),
    Finset.prod_image (fun j hj k hk h => hinj h)]
  simp_rw [hzero]
  exact Finset.prod_filter_mul_prod_filter_not _ _ _

theorem carrierContinuationWeight_eq_tupleProduct
    (S : Finset G.Carrier) (T : {γ : G.Carrier // γ ∈ S} → {γ : G.Carrier // γ ∈ S} → ℝ)
    (w : G.Carrier → ℝ)
    (hstep : ∀ a b, ¬ Compatible G a.val b.val → T a b = w b.val) :
    ∀ {n : ℕ} (i : {γ : G.Carrier // γ ∈ S})
      (q : ContourContinuation {γ : G.Carrier // γ ∈ S} n),
      (i :: contourContinuationList n q).IsChain
        (fun a b => ¬ Compatible G a.val b.val) →
      contourContinuationWeight T n i q =
        ∏ j : Fin n, w (contourContinuationTuple n q j).val := by
  intro n
  induction n with
  | zero => intro i q h; simp [contourContinuationWeight]
  | succ n ih =>
      intro i q h
      cases q with
      | mk q₀ qtail =>
          have hc := List.isChain_cons_cons.mp h
          change T i q₀ * contourContinuationWeight T n q₀ qtail = _
          rw [hstep i q₀ hc.1, ih q₀ qtail hc.2]
          simp [contourContinuationTuple, Fin.prod_univ_succ]

/-- The product of activities on the two path colors is the transfer weight of the path. -/
theorem simpleCarrierPathActivityProducts_eq_transferWeight
    {V : Type} {S : Finset G.Carrier} {A : Finset V} {hits : V → G.Carrier → Prop}
    {removed : Set {γ : G.Carrier // γ ∈ S}}
    (w : G.Carrier → ℝ) (hw : ∀ γ, 0 ≤ w γ)
    (T : {γ : G.Carrier // γ ∈ S} → {γ : G.Carrier // γ ∈ S} → ℝ)
    (hstep : ∀ γ δ, ¬ Compatible G γ.val δ.val → T γ δ = w δ.val)
    (d : SimpleCarrierPathData S A hits removed) :
    (∏ γ ∈ simpleCarrierPathFirstTypes d, ENNReal.ofReal (w γ)) *
      (∏ γ ∈ simpleCarrierPathSecondTypes d, ENNReal.ofReal (w γ)) =
      ENNReal.ofReal (w d.2.2.1.val * contourContinuationWeight T
        d.1.val d.2.2.1 d.2.2.2.1) := by
  classical
  let n := d.1.val
  let color := d.2.1
  let i := d.2.2.1
  let q := d.2.2.2.1
  have hsimple := d.2.2.2.property
  have hnodup : (i :: contourContinuationList n q).Nodup := hsimple.2.1
  let vertex : Fin (n + 1) → G.Carrier := fun j => (contourPathVertex n i q j).val
  have hinj : Function.Injective vertex := by
    intro j k hjk
    exact carrierPathVertex_injective_of_nodup i q hnodup (Subtype.ext hjk)
  letI : DecidableEq G.Carrier := Classical.decEq _
  have hcolors := alternatingCarrierProducts_eq_allVertices color vertex hinj
    (fun γ => ENNReal.ofReal (w γ))
  have hchain : (i :: contourContinuationList n q).IsChain
      (fun a b => ¬ Compatible G a.val b.val) := hsimple.2.2.1
  have hcont := carrierContinuationWeight_eq_tupleProduct
    S T w hstep i q hchain
  have hreal : ∏ j : Fin (n + 1), w (vertex j) =
      w i.val * contourContinuationWeight T n i q := by
    rw [Fin.prod_univ_succ]
    change w i.val *
      (∏ j : Fin n, w (contourContinuationTuple n q j).val) = _
    rw [hcont]
  have hnonneg : ∀ j : Fin (n + 1), 0 ≤ w (vertex j) := fun j => hw _
  have hofreal : ENNReal.ofReal (∏ j : Fin (n + 1), w (vertex j)) =
      ∏ j : Fin (n + 1), ENNReal.ofReal (w (vertex j)) :=
    ENNReal.ofReal_prod_of_nonneg (fun j hj => hnonneg j)
  calc
    _ = ∏ j : Fin (n + 1), ENNReal.ofReal (w (vertex j)) := by
      simpa [simpleCarrierPathFirstTypes, simpleCarrierPathSecondTypes,
        simpleContourPathFirstCarrierTypes, simpleContourPathSecondCarrierTypes,
        vertex, n, color, i, q] using hcolors
    _ = ENNReal.ofReal (w i.val * contourContinuationWeight T n i q) := by
      rw [← hofreal, hreal]

/-- Real transfer weight for a path record, including its starting contour. -/
def simpleCarrierPathTransferWeight {V : Type} {S : Finset G.Carrier} {A : Finset V}
    {hits : V → G.Carrier → Prop} {removed : Set {γ : G.Carrier // γ ∈ S}}
    (w : {γ : G.Carrier // γ ∈ S} → ℝ)
    (T : {γ : G.Carrier // γ ∈ S} → {γ : G.Carrier // γ ∈ S} → ℝ)
    (d : SimpleCarrierPathData S A hits removed) : ℝ :=
  w d.2.2.1 * contourContinuationWeight T d.1.val d.2.2.1 d.2.2.2.1

/-- Total size of every contour vertex in a carrier path, including its starting type. -/
def simpleCarrierPathMass {V : Type} {S : Finset G.Carrier} {A : Finset V}
    {hits : V → G.Carrier → Prop} {removed : Set {γ : G.Carrier // γ ∈ S}}
    (mass : G.Carrier → ℝ) (d : SimpleCarrierPathData S A hits removed) : ℝ :=
  ∑ j : Fin (d.1.val + 1),
    mass ((contourPathVertex d.1.val d.2.2.1 d.2.2.2.1 j).val)

/-- If each activity is an exponential in carrier mass, a path transfer weight is the same
exponential in the sum of the masses of all its vertices. -/
theorem simpleCarrierPathTransferWeight_eq_exp_mass
    {V : Type} {S : Finset G.Carrier} {A : Finset V}
    {hits : V → G.Carrier → Prop} {removed : Set {γ : G.Carrier // γ ∈ S}}
    (mass : G.Carrier → ℝ) (a : ℝ)
    (w : G.Carrier → ℝ)
    (hw : ∀ γ, w γ = Real.exp (-a * mass γ))
    (T : {γ : G.Carrier // γ ∈ S} → {γ : G.Carrier // γ ∈ S} → ℝ)
    (hstep : ∀ γ δ, ¬ Compatible G γ.val δ.val → T γ δ = w δ.val)
    (d : SimpleCarrierPathData S A hits removed) :
    simpleCarrierPathTransferWeight (fun γ => w γ.val) T d =
      Real.exp (-a * simpleCarrierPathMass mass d) := by
  classical
  let n := d.1.val
  let i := d.2.2.1
  let q := d.2.2.2.1
  have hsimple := d.2.2.2.property
  have hchain : (i :: contourContinuationList n q).IsChain
      (fun γ δ => ¬ Compatible G γ.val δ.val) := hsimple.2.2.1
  have hcont := carrierContinuationWeight_eq_tupleProduct S T
    w hstep i q hchain
  have hprod : w i.val * contourContinuationWeight T n i q =
      ∏ j : Fin (n + 1), w ((contourPathVertex n i q j).val) := by
    have hreal : (∏ j : Fin (n + 1), w ((contourPathVertex n i q j).val)) =
        w i.val * contourContinuationWeight T n i q := by
      rw [Fin.prod_univ_succ]
      change w i.val *
        (∏ j : Fin n, w (contourContinuationTuple n q j).val) = _
      rw [hcont]
    exact hreal.symm
  rw [simpleCarrierPathTransferWeight, simpleCarrierPathMass]
  change w i.val * contourContinuationWeight T n i q =
    Real.exp (-a * ∑ j : Fin (n + 1),
      mass ((contourPathVertex n i q j).val))
  rw [hprod]
  calc
    _ = Real.exp (∑ j : Fin (n + 1),
        -a * mass ((contourPathVertex n i q j).val)) := by
      simp_rw [hw]
      rw [← Real.exp_sum]
    _ = Real.exp (-a * ∑ j : Fin (n + 1),
        mass ((contourPathVertex n i q j).val)) := by
      congr 1
      rw [Finset.mul_sum]

/-- Reindex finite simple carrier paths by length. -/
theorem simpleCarrierPathTransferWeight_sum_eq_levels
    {V : Type} (S : Finset G.Carrier) (A : Finset V)
    (hits : V → G.Carrier → Prop) (removed : Set {γ : G.Carrier // γ ∈ S})
    (w : {γ : G.Carrier // γ ∈ S} → ℝ)
    (T : {γ : G.Carrier // γ ∈ S} → {γ : G.Carrier // γ ∈ S} → ℝ) :
    (∑ d : SimpleCarrierPathData S A hits removed,
      simpleCarrierPathTransferWeight w T d) =
      ∑ n : Fin S.card, filteredContourPathLevel T w
        (IsSimpleCarrierPath S A hits removed) n.val := by
  classical
  unfold SimpleCarrierPathData
  simp only [Fintype.sum_sigma]
  unfold simpleCarrierPathTransferWeight filteredContourPathLevel
  congr 1
  ext n
  congr 1
  ext color
  congr 1
  ext i
  have hq {P : ContourContinuation {γ : G.Carrier // γ ∈ S} n.val → Prop}
      (f : ContourContinuation {γ : G.Carrier // γ ∈ S} n.val → ℝ) :
      (∑ q : {q : ContourContinuation {γ : G.Carrier // γ ∈ S} n.val // P q}, f q.val) =
        ∑ q, if P q then f q else 0 := by
    classical
    let g := fun q => if P q then f q else 0
    have hsplit := Fintype.sum_subtype_add_sum_subtype P g
    have hvalid : (∑ q : {q : ContourContinuation {γ : G.Carrier // γ ∈ S} n.val // P q},
        g q.val) = ∑ q : {q : ContourContinuation {γ : G.Carrier // γ ∈ S} n.val // P q},
          f q.val := by
      apply Fintype.sum_congr
      intro q
      simp [g, q.property]
    have hinvalid : (∑ q : {q : ContourContinuation {γ : G.Carrier // γ ∈ S} n.val // ¬ P q},
        g q.val) = 0 := by
      apply Fintype.sum_eq_zero
      intro q
      simp [g, q.property]
    calc
      _ = (∑ q : {q : ContourContinuation {γ : G.Carrier // γ ∈ S} n.val // P q},
          g q.val) +
          ∑ q : {q : ContourContinuation {γ : G.Carrier // γ ∈ S} n.val // ¬ P q},
            g q.val := by rw [hvalid, hinvalid]; simp
      _ = ∑ q, g q := hsplit
      _ = _ := rfl
  exact hq (P := IsSimpleCarrierPath S A hits removed n.val color i)
    (fun q => w i * contourContinuationWeight T n.val i q)

private theorem contourWalkSum_nonneg_carrier {C : Type} [Fintype C]
    (T : C → C → ℝ) (hT : ∀ i j, 0 ≤ T i j) :
    ∀ n i, 0 ≤ contourWalkSum T n i := by
  intro n
  induction n with
  | zero => intro i; simp [contourWalkSum]
  | succ n ih =>
      intro i
      simp only [contourWalkSum]
      apply Finset.sum_nonneg
      intro j hj
      exact mul_nonneg (hT i j) (ih j)

/-- A finite simple-path transfer sum is dominated by the carrier-parametric unrestricted
window path series. -/
theorem simpleCarrierPathTransferWeight_sum_le_windowTsum
    {V : Type} (S : Finset G.Carrier) (A : Finset V)
    (hits : V → G.Carrier → Prop) (removed : Set {γ : G.Carrier // γ ∈ S})
    (w : {γ : G.Carrier // γ ∈ S} → ℝ)
    (T : {γ : G.Carrier // γ ∈ S} → {γ : G.Carrier // γ ∈ S} → ℝ)
    (hw : ∀ γ, 0 ≤ w γ) (hT : ∀ γ δ, 0 ≤ T γ δ)
    (hlevel : Summable (contourWindowPathLevel T w
      (fun v γ => hits v γ.val) A)) :
    (∑ d : SimpleCarrierPathData S A hits removed,
      simpleCarrierPathTransferWeight w T d) ≤
      ∑' n, contourWindowPathLevel T w (fun v γ => hits v γ.val) A n := by
  rw [simpleCarrierPathTransferWeight_sum_eq_levels]
  have hlev (n : ℕ) : filteredContourPathLevel T w
      (IsSimpleCarrierPath S A hits removed) n ≤
      contourWindowPathLevel T w (fun v γ => hits v γ.val) A n :=
    (filteredContourPathLevel_le T w (fun v γ => hits v γ.val) A
      (IsSimpleCarrierPath S A hits removed) hT hw
      (fun n color i q hp => hp.2.2.2.1) n).2
  calc
    _ ≤ ∑ n : Fin S.card, contourWindowPathLevel T w
        (fun v γ => hits v γ.val) A n.val := Finset.sum_le_sum fun n hn => hlev n.val
    _ = ∑ n ∈ Finset.range S.card, contourWindowPathLevel T w
        (fun v γ => hits v γ.val) A n := by rw [← Fin.sum_univ_eq_sum_range]
    _ ≤ ∑' n, contourWindowPathLevel T w (fun v γ => hits v γ.val) A n :=
      hlevel.sum_le_tsum (Finset.range S.card) (fun n hn => by
        unfold contourWindowPathLevel
        apply mul_nonneg (by norm_num)
        apply Finset.sum_nonneg
        intro v hv
        apply Finset.sum_nonneg
        intro γ hγ
        split_ifs
        · exact mul_nonneg (hw γ) (contourWalkSum_nonneg_carrier T hT n γ)
        · exact le_rfl)

/-- A specified carrier path has occurrence mass at most its transfer weight whenever each
single-contour activity is bounded by the corresponding transfer activity. -/
theorem simpleCarrierPathPairMass_le_transferWeight
    {V : Type} {z : G.Carrier → NNReal} {S : Finset G.Carrier} {A : Finset V}
    {hits : V → G.Carrier → Prop} {removed : Set {γ : G.Carrier // γ ∈ S}}
    (w : G.Carrier → ℝ) (hw : ∀ γ, 0 ≤ w γ)
    (hz : ∀ γ, γ ∈ S → (z γ : ENNReal) ≤ ENNReal.ofReal (w γ))
    (T : {γ : G.Carrier // γ ∈ S} → {γ : G.Carrier // γ ∈ S} → ℝ)
    (hstep : ∀ γ δ, ¬ Compatible G γ.val δ.val → T γ δ = w δ.val)
    (d : SimpleCarrierPathData S A hits removed) :
    (∏ γ ∈ simpleCarrierPathFirstTypes d, (z γ : ENNReal)) *
      (∏ γ ∈ simpleCarrierPathSecondTypes d, (z γ : ENNReal)) ≤
      ENNReal.ofReal (simpleCarrierPathTransferWeight (fun γ : {γ // γ ∈ S} => w γ.val)
        T d) := by
  have hfirst : simpleCarrierPathFirstTypes d ⊆ S := by
    intro γ hγ
    have himage : γ ∈ ((Finset.univ : Finset (Fin (d.1.val + 1))).filter
        (fun j => (d.2.1.val + j.val) % 2 = 0)).image
        (fun j => (contourPathVertex d.1.val d.2.2.1 d.2.2.2.1 j).val) := by
      simpa [simpleCarrierPathFirstTypes, simpleContourPathFirstCarrierTypes] using hγ
    rcases Finset.mem_image.mp himage with ⟨j, hj, hval⟩
    subst γ
    exact (contourPathVertex d.1.val d.2.2.1 d.2.2.2.1 j).property
  have hsecond : simpleCarrierPathSecondTypes d ⊆ S := by
    intro γ hγ
    have himage : γ ∈ ((Finset.univ : Finset (Fin (d.1.val + 1))).filter
        (fun j => (d.2.1.val + j.val) % 2 = 1)).image
        (fun j => (contourPathVertex d.1.val d.2.2.1 d.2.2.2.1 j).val) := by
      simpa [simpleCarrierPathSecondTypes, simpleContourPathSecondCarrierTypes] using hγ
    rcases Finset.mem_image.mp himage with ⟨j, hj, hval⟩
    subst γ
    exact (contourPathVertex d.1.val d.2.2.1 d.2.2.2.1 j).property
  have hleft : (∏ γ ∈ simpleCarrierPathFirstTypes d, (z γ : ENNReal)) ≤
      ∏ γ ∈ simpleCarrierPathFirstTypes d, ENNReal.ofReal (w γ) := by
    apply Finset.prod_le_prod
    intro γ hγ
    exact hz γ (hfirst hγ)
  have hright : (∏ γ ∈ simpleCarrierPathSecondTypes d, (z γ : ENNReal)) ≤
      ∏ γ ∈ simpleCarrierPathSecondTypes d, ENNReal.ofReal (w γ) := by
    apply Finset.prod_le_prod
    intro γ hγ
    exact hz γ (hsecond hγ)
  have heq := simpleCarrierPathActivityProducts_eq_transferWeight
    (G := G) w hw T hstep d
  calc
    _ ≤ (∏ γ ∈ simpleCarrierPathFirstTypes d, ENNReal.ofReal (w γ)) *
        (∏ γ ∈ simpleCarrierPathSecondTypes d, ENNReal.ofReal (w γ)) :=
      mul_le_mul hleft hright (by positivity) (by positivity)
    _ = _ := by simpa [simpleCarrierPathTransferWeight] using heq

/-- Carrier-parametric switching and transfer estimate for the removed-component event. -/
theorem removedComponentEvent_mass_le_carrierPathWeightTsum
    {V : Type} {z : G.Carrier → NNReal}
    (S S' : Finset G.Carrier) (hS' : S' ⊆ S) (A : Finset V)
    (hits : V → G.Carrier → Prop)
    (π : Law (G := G) z (S : Set G.Carrier))
    (ρ : Law (G := G) z (S' : Set G.Carrier))
    (w : G.Carrier → ℝ) (hw : ∀ γ, 0 ≤ w γ)
    (T : {γ : G.Carrier // γ ∈ S} → {γ : G.Carrier // γ ∈ S} → ℝ)
    (hTform : ∀ γ δ, T γ δ = if ¬ Compatible G γ.val δ.val then w δ.val else 0)
    (hz : ∀ γ, γ ∈ S → (z γ : ENNReal) ≤ ENNReal.ofReal (w γ))
    (hlevel : Summable (contourWindowPathLevel T
      (fun γ : {γ : G.Carrier // γ ∈ S} => w γ.val)
      (fun (v : V) (γ : {γ : G.Carrier // γ ∈ S}) => hits v γ.val) A)) :
    (∑' p : GasAllowedPair (G := G) (S : Set G.Carrier) (S' : Set G.Carrier),
      if removedComponentEvent (G := G) (S : Set G.Carrier) (S' : Set G.Carrier)
          {γ | ∃ v ∈ A, hits v γ} p then lawPMF π p.1 * lawPMF ρ p.2 else 0) ≤
      ENNReal.ofReal (∑' n, contourWindowPathLevel T
        (fun γ : {γ : G.Carrier // γ ∈ S} => w γ.val)
        (fun (v : V) (γ : {γ : G.Carrier // γ ∈ S}) => hits v γ.val) A n) := by
  classical
  let removed : Set {γ : G.Carrier // γ ∈ S} := {γ | γ.val ∉ S'}
  have hraw := removedComponentEvent_mass_le_simpleCarrierPathProducts
    S S' hS' A hits π ρ
  have hstep (γ δ : {γ : G.Carrier // γ ∈ S})
      (h : ¬ Compatible G γ.val δ.val) : T γ δ = w δ.val := by
    rw [hTform]
    simp [h]
  have hsum :
      (∑ d : SimpleCarrierPathData S A hits removed,
        simpleCarrierPathTransferWeight (fun γ => w γ.val) T d) ≤
      ∑' n, contourWindowPathLevel T (fun γ => w γ.val)
        (fun (v : V) (γ : {γ : G.Carrier // γ ∈ S}) => hits v γ.val) A n :=
    simpleCarrierPathTransferWeight_sum_le_windowTsum S A
      hits removed (fun γ : {γ : G.Carrier // γ ∈ S} => w γ.val) T
      (fun γ => hw γ.val)
      (fun γ δ => by
        rw [hTform]
        split_ifs
        · exact le_rfl
        · exact hw δ.val) hlevel
  calc
    _ ≤ ∑' d : SimpleCarrierPathData S A hits removed,
        (∏ γ ∈ simpleCarrierPathFirstTypes d, (z γ : ENNReal)) *
          (∏ γ ∈ simpleCarrierPathSecondTypes d, (z γ : ENNReal)) := hraw
    _ ≤ ENNReal.ofReal (∑ d : SimpleCarrierPathData S A hits removed,
        simpleCarrierPathTransferWeight (fun γ => w γ.val) T d) := by
      simp only [tsum_fintype]
      rw [ENNReal.ofReal_sum_of_nonneg]
      · apply Finset.sum_le_sum
        intro d hd
        exact simpleCarrierPathPairMass_le_transferWeight
          w hw hz T hstep d
      · intro d hd
        exact mul_nonneg (hw d.2.2.1.val) (contourContinuationWeight_nonneg T
          (fun γ δ => by
            rw [hTform]
            split_ifs
            · exact le_rfl
            · exact hw δ.val)
          d.1.val d.2.2.1 d.2.2.2.1)
    _ ≤ _ := ENNReal.ofReal_le_ofReal hsum

/-- The exceptional-pair mass is bounded directly by transfer weights of the simple paths
whose endpoints are removed. This form retains the endpoint restriction for geometric decay
arguments on any contour carrier. -/
theorem removedComponentEvent_mass_le_simpleCarrierPathTransferSum
    {V : Type} {z : G.Carrier → NNReal}
    (S S' : Finset G.Carrier) (hS' : S' ⊆ S) (A : Finset V)
    (hits : V → G.Carrier → Prop)
    (π : Law (G := G) z (S : Set G.Carrier))
    (ρ : Law (G := G) z (S' : Set G.Carrier))
    (w : G.Carrier → ℝ) (hw : ∀ γ, 0 ≤ w γ)
    (T : {γ : G.Carrier // γ ∈ S} → {γ : G.Carrier // γ ∈ S} → ℝ)
    (hTform : ∀ γ δ, T γ δ = if ¬ Compatible G γ.val δ.val then w δ.val else 0)
    (hz : ∀ γ, γ ∈ S → (z γ : ENNReal) ≤ ENNReal.ofReal (w γ)) :
    (∑' p : GasAllowedPair (G := G) (S : Set G.Carrier) (S' : Set G.Carrier),
      if removedComponentEvent (G := G) (S : Set G.Carrier) (S' : Set G.Carrier)
          {γ | ∃ v ∈ A, hits v γ} p then lawPMF π p.1 * lawPMF ρ p.2 else 0) ≤
      ∑' d : SimpleCarrierPathData S A hits
        {γ : {γ : G.Carrier // γ ∈ S} | γ.val ∉ S'},
        ENNReal.ofReal (simpleCarrierPathTransferWeight (fun γ => w γ.val) T d) := by
  classical
  let removed : Set {γ : G.Carrier // γ ∈ S} := {γ | γ.val ∉ S'}
  letI := gasAllowedFamilyFintype (G := G) S
  letI := gasAllowedFamilyFintype (G := G) S'
  letI : Fintype (GasAllowedPair (G := G) (S : Set G.Carrier)
      (S' : Set G.Carrier)) := inferInstance
  letI : Fintype (SimpleCarrierPathData S A hits removed) :=
    simpleCarrierPathDataFintype S A hits removed
  have hraw := removedComponentEvent_mass_le_simpleCarrierPathProducts
    S S' hS' A hits π ρ
  have hstep (γ δ : {γ : G.Carrier // γ ∈ S})
      (h : ¬ Compatible G γ.val δ.val) : T γ δ = w δ.val := by
    rw [hTform]
    simp [h]
  have hPath :
      (∑' d : SimpleCarrierPathData S A hits removed,
        (∏ γ ∈ simpleCarrierPathFirstTypes d, (z γ : ENNReal)) *
          (∏ γ ∈ simpleCarrierPathSecondTypes d, (z γ : ENNReal))) ≤
      ∑' d : SimpleCarrierPathData S A hits removed,
        ENNReal.ofReal (simpleCarrierPathTransferWeight
          (fun γ => w γ.val) T d) := by
    simp only [tsum_fintype]
    apply Finset.sum_le_sum
    intro d hd
    exact simpleCarrierPathPairMass_le_transferWeight
      w hw hz T hstep d
  exact hraw.trans (by simpa only [removed] using hPath)

end TiltedIsing.Impl.Ising.ContourGas
end

