-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedCarrySymbol
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedPureReadout
import all TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneCarry
import TiltedIsing.Impl.Reference.PositionTorusUnaryReadout

/-! # The untrimmed pure symbol on the actual grouped cut labels -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters

/-- The derivative-labelled words used in the untrimmed ordinary plane integration. -/
@[expose] noncomputable def finiteWindowSelectedOrdinaryWordLabels :
    NativePositionWordLabels (fun _ => SelectedScalarInputWord) :=
  ⟨fun _ p => p.1.val, fun _ p => Prod.fst ∘ p.2, fun _ p => selectedPlaneDirections ∘ p.2,
    fun _ p => p.1.property.1, fun _ p => p.1.property.2⟩

/-- The ordinary components of the selected plane table. -/
@[expose] noncomputable def finiteWindowSelectedOrdinaryWordRows (U : SelectedPlaneWords) :
    NativePositionWords finiteWindowSelectedOrdinaryWordLabels :=
  Fin.cases (motive := fun m => ∀ p : SelectedScalarInputWord, VM p.1.val m.val)
    (fun p => U p.1.val 0 p.2 Fin.elim0) (fun _ _ => 0)

private abbrev Cut := Σ r, FiniteWindowGroupedCutIndex r
private abbrev Pairless := {p : FiniteWindowGroupedCutIndex 0 //
  (finiteWindowGroupedCut p.1 p.2).pairs = 0}

private noncomputable def pairlessOfWord (q : SelectedScalarInputWord) : Pairless := by
  let p (_ : Fin 1) := q
  let u : FiniteWindowPositiveCut p :=
    ⟨fun _ => Finset.univ,by
      rw [Fin.sum_univ_one,Finset.card_univ,Fintype.card_fin]
      exact q.1.property.2,
      nativePositionSlotsBalanced_univ _⟩
  let K := finiteWindowGroupedCut p u
  have hDegree : K.degree = q.1.val := by
    rw [K.degree_eq]
    simp [K,finiteWindowGroupedCut,nativePositionRetainedSubsetOfSlots,u,p]
  have hSlots := Fintype.card_congr K.pick
  have hCount : K.pairs + (K.pairs + K.degree) = q.1.val := by
    simpa only [Fintype.card_sum,Fintype.card_fin,Fintype.card_sigma,Finset.sum_const,Finset.card_univ,Fintype.card_fin,zero_add,one_nsmul,p] using hSlots
  exact ⟨⟨p,u⟩,by
    change K.pairs = 0
    omega⟩

private abbrev WickIndex := NativePositionOrdinaryWickIndex
  (finiteWindowSelectedOrdinaryWordLabels.degree 0) (finiteWindowSelectedOrdinaryWordLabels.colors 0)

private noncomputable def contractedSlots {r : ℕ} (p : Fin (r+1) → SelectedScalarInputWord) :
    {b : FiniteWindowPositiveCut p // 0 < (finiteWindowGroupedCut p b).pairs} ≃
      {K : NativePositionRetainedSubset (fun k => (p k).1.val) (fun k => Prod.fst ∘ (p k).2) // 0 < K.pairs} :=
  Equiv.subtypeEquiv (nativePositionRetainedSubsetSlotsEquiv
    (fun k => (p k).1.property.1) (fun k => Prod.fst ∘ (p k).2)) (fun _ => Iff.rfl)

private noncomputable def embedOrdinaryCut : SelectedScalarInputWord ⊕ WickIndex → Cut
  | .inl q => ⟨0,(pairlessOfWord q).val⟩
  | .inr a => ⟨a.1.1,a.1.2,((contractedSlots a.1.2).symm a.2).val⟩

private theorem embedOrdinaryCut_pairs_pos (a : WickIndex) :
    let p := embedOrdinaryCut (.inr a)
    0 < (finiteWindowGroupedCut p.2.1 p.2.2).pairs :=
  ((contractedSlots a.1.2).symm a.2).property

private theorem embedOrdinaryCut_injective : Function.Injective embedOrdinaryCut := by
  intro a b h
  cases a with
  | inl p =>
    cases b with
    | inl q =>
      have h' : (pairlessOfWord p).val = (pairlessOfWord q).val := by
        exact (Sigma.mk.inj_iff.mp h).2.eq
      exact congrArg Sum.inl (congrArg (fun l : FiniteWindowGroupedCutIndex 0 => l.1 0) h')
    | inr q =>
      have hz : (finiteWindowGroupedCut (embedOrdinaryCut (.inl p)).2.1 (embedOrdinaryCut (.inl p)).2.2).pairs = 0 :=
        (pairlessOfWord p).property
      rw [h] at hz
      exact ((embedOrdinaryCut_pairs_pos q).ne' hz).elim
  | inr p =>
    cases b with
    | inl q =>
      have hz : (finiteWindowGroupedCut (embedOrdinaryCut (.inl q)).2.1 (embedOrdinaryCut (.inl q)).2.2).pairs = 0 :=
        (pairlessOfWord q).property
      rw [← h] at hz
      exact ((embedOrdinaryCut_pairs_pos p).ne' hz).elim
    | inr q =>
      obtain ⟨⟨r,a⟩,s⟩ := p
      obtain ⟨⟨r',a'⟩,s'⟩ := q
      have hr : r = r' := congrArg Sigma.fst h
      subst r'
      have hp := (Sigma.mk.inj_iff.mp h).2.eq
      have ha : a = a' := congrArg Sigma.fst hp
      subst a'
      have hs := (Sigma.mk.inj_iff.mp hp).2.eq
      exact congrArg (fun x => Sum.inr (⟨⟨r,a⟩,x⟩ : WickIndex))
        ((contractedSlots a).symm.injective (Subtype.ext hs))

private theorem mem_range_embedOrdinaryCut (p : Cut)
    (h : p.1 = 0 ∨ 0 < (finiteWindowGroupedCut p.2.1 p.2.2).pairs) :
    p ∈ range embedOrdinaryCut := by
  rcases p with ⟨r,p,b⟩
  by_cases hp : 0 < (finiteWindowGroupedCut p b).pairs
  · exact ⟨.inr ⟨⟨r,p⟩,(contractedSlots p) ⟨b,hp⟩⟩,by simp [embedOrdinaryCut]⟩
  · have hr : r = 0 := h.resolve_right hp
    subst r
    let a : Pairless := ⟨⟨p,b⟩,Nat.eq_zero_of_not_pos hp⟩
    have ha : pairlessOfWord (p 0) = a := by
      apply pairlessInput_injective
      rfl
    exact ⟨.inl (p 0),by simp only [embedOrdinaryCut,ha,a]⟩

private noncomputable def cutLabelTerm (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ)
    (U : SelectedPlaneWords) (N : ℕ) (β : Fin N → Fin 4) (p : Fin N → ℝ × ℝ) (l : Cut) : ℂ :=
  let K (p : Cut) := finiteWindowGroupedCut p.2.1 p.2.2
  planeLabelTerm D (fun p => (K p).degree) (fun p => (K p).colors)
    (fun p => (K p).directions (fun i => selectedPlaneDirections ∘ (p.2.1 i).2))
    (fun p => finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j z) U p.2) N l β p

private noncomputable def nativeLabelTerm (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ)
    (U : SelectedPlaneWords) (N : ℕ) (β : Fin N → Fin 4) (p : Fin N → ℝ × ℝ)
    (l : SelectedScalarInputWord ⊕ WickIndex) : ℂ :=
  let labels := finiteWindowSelectedOrdinaryWordLabels
  planeLabelTerm D (nativePositionOrdinaryUntrimmedDegree (labels.degree 0) (labels.colors 0))
    (nativePositionOrdinaryUntrimmedColors (labels.degree 0) (labels.colors 0))
    (nativePositionOrdinaryUntrimmedDirections (labels.degree 0) (labels.colors 0) (labels.directions 0))
    (nativePositionOrdinaryUntrimmedRowsAtGeometry labels (nativePositionShellGeometryPAtRatio D j z)
      (finiteWindowSelectedOrdinaryWordRows U)) N l β p

private theorem cutLabelTerm_inl (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ)
    (U : SelectedPlaneWords) (N : ℕ) (β : Fin N → Fin 4) (p : Fin N → ℝ × ℝ)
    (q : SelectedScalarInputWord) (hFin : IsFiniteMeasure (U q.1.val 0 q.2 Fin.elim0).variation)
    (hNeutral : PlaneFlavourNeutral D (Prod.fst ∘ q.2) ∨ U q.1.val 0 q.2 Fin.elim0 = 0)
    (hCons : ∑ l, infraredPhysicalMomenta D.shell.p β p l = 0) :
    cutLabelTerm D z j U N β p (embedOrdinaryCut (.inl q)) = nativeLabelTerm D z j U N β p (.inl q) :=
  finiteWindowGroupedOrdinaryPlaneCarry_symbol_eq_of_neutral_or_zero D z j U (pairlessOfWord q).val
    (pairlessOfWord q).property hFin hNeutral N β p hCons

private theorem cutLabelTerm_inr (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ)
    (U : SelectedPlaneWords) (N : ℕ) (β : Fin N → Fin 4) (p : Fin N → ℝ × ℝ) (a : WickIndex) :
    cutLabelTerm D z j U N β p (embedOrdinaryCut (.inr a)) = nativeLabelTerm D z j U N β p (.inr a) := by
  obtain ⟨⟨r,t⟩,b⟩ := a
  let s := (contractedSlots t).symm b
  have he : finiteWindowGroupedCut t s.val = b.val :=
    congrArg Subtype.val ((contractedSlots t).apply_symm_apply b)
  let F (K : NativePositionRetainedSubset (fun k => (t k).1.val) (fun k => Prod.fst ∘ (t k).2)) :=
    planeLabelTerm D (fun _ : Unit => K.degree) (fun _ => K.colors)
      (fun _ => K.directions (fun i => selectedPlaneDirections ∘ (t i).2))
      (fun _ => K.coefficient (nativePositionShellGeometryPAtRatio D j z) 0
        (fun i => selectedPlaneDirections ∘ (t i).2)
        (noSource r) (fun i => U (t i).1.val 0 (t i).2 Fin.elim0) (fun _ => 1)
        ((r+1 : ℕ) : ℂ)⁻¹) N () β p
  have hk : (noSource r : Fin 0 → Σ i : Fin (r+1), Fin 0) = Fin.elim0 := Subsingleton.elim _ _
  have hLeft : cutLabelTerm D z j U N β p (embedOrdinaryCut (.inr ⟨⟨r,t⟩,b⟩)) =
      F (finiteWindowGroupedCut t s.val) := by
    simp only [F,hk,Nat.cast_add,Nat.cast_one]
    rfl
  exact hLeft.trans (congrArg F he)

/-- At the same prescribed ratio the actual grouped cuts have the pure
untrimmed symbol. The pairless singleton preserves the conserving symbol
after signed reanchoring. The contracted rows retain their signed logarithmic
factor, and pairless tuples with several vertices have zero coefficient. -/
theorem planeLeafSymbolInv_groupedOrdinaryCuts_of_untrimmed
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) (U : SelectedPlaneWords)
    (hFin : ∀ q : SelectedScalarInputWord, IsFiniteMeasure (U q.1.val 0 q.2 Fin.elim0).variation)
    (hNeutral : ∀ q : SelectedScalarInputWord, PlaneFlavourNeutral D (Prod.fst ∘ q.2) ∨
      U q.1.val 0 q.2 Fin.elim0 = 0) (c : ℕ → ℂ) (K : JetKernel D.shell.p) :
    let Cut := Σ r, FiniteWindowGroupedCutIndex r
    let labels := finiteWindowSelectedOrdinaryWordLabels
    let geom := nativePositionShellGeometryPAtRatio D j z
    let Y := finiteWindowSelectedOrdinaryWordRows U
    let cuts (p : Cut) := finiteWindowGroupedCut p.2.1 p.2.2
    let dirs (p : Cut) := (cuts p).directions (fun i => selectedPlaneDirections ∘ (p.2.1 i).2)
    let row (p : Cut) := finiteWindowGroupedOrdinaryCutAt geom U p.2
    PlaneLeafSymbolInv D (nativePositionOrdinaryUntrimmedDegree (labels.degree 0) (labels.colors 0))
      (nativePositionOrdinaryUntrimmedColors (labels.degree 0) (labels.colors 0))
      (nativePositionOrdinaryUntrimmedDirections (labels.degree 0) (labels.colors 0) (labels.directions 0))
      (nativePositionOrdinaryUntrimmedRowsAtGeometry labels geom Y) j c K →
    PlaneLeafSymbolInv D (fun p => (cuts p).degree) (fun p => (cuts p).colors) dirs row j c K := by
  classical
  intro Cut labels geom Y cuts dirs row hInv N β p hReg hCons
  let F (l : Cut) := c (N+2) * planeLabelTerm D (fun p => (cuts p).degree) (fun p => (cuts p).colors)
    dirs row (N+2) l β p
  have hTerms (l : SelectedScalarInputWord ⊕ WickIndex) :
      F (embedOrdinaryCut l) = c (N+2) * nativeLabelTerm D z j U (N+2) β p l := by
    change c (N+2) * cutLabelTerm D z j U (N+2) β p (embedOrdinaryCut l) = _
    apply congrArg (c (N+2) * ·)
    cases l with
    | inl q => exact cutLabelTerm_inl D z j U (N+2) β p q (hFin q) (hNeutral q) hCons
    | inr a => exact cutLabelTerm_inr D z j U (N+2) β p a
  have hSupport : Function.support F ⊆ range embedOrdinaryCut := by
    intro l hl
    apply mem_range_embedOrdinaryCut
    by_contra h
    have hr : 0 < l.1 := Nat.pos_of_ne_zero (not_or.mp h).1
    have hz : (cuts l).pairs = 0 := Nat.eq_zero_of_not_pos (not_or.mp h).2
    have hZero : row l = 0 := by
      unfold row finiteWindowGroupedOrdinaryCutAt
      exact (cuts l).coefficient_eq_zero_of_pairs_lt (hz.symm ▸ hr) _ _ _ _ _ _ _
    exact hl ((congrArg (c (N+2) * ·) (planeLabelTerm_of_zero D (fun p => (cuts p).degree)
      (fun p => (cuts p).colors) dirs row (N+2) l hZero β p)).trans (mul_zero _))
  let e := Equiv.ofInjective embedOrdinaryCut embedOrdinaryCut_injective
  have hSum := (hInv N β p hReg hCons).congr_fun hTerms
  exact (hasSum_subtype_iff_of_support_subset hSupport).mp (e.hasSum_iff.mp hSum)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
