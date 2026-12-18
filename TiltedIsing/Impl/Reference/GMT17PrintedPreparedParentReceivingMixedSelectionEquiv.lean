-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedDatumOrder
import Mathlib.Tactic

/-! # The balanced printed selections on the complete chart masks -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- Each balanced ordered printed retention of the fixed complete words
has exactly one chart datum and one packet permutation with the fixed
complete colour mask. This equivalence holds before taking any spatial
sum or applying a bound to a signed coefficient. -/
@[expose] noncomputable def printedPreparedBranch_selectionEquiv {r d : ℕ} (hr : 0 < r)
    (degree : Fin r → ℕ) (black : PlaneSlot degree → Bool) :
    {p : (Σ S : PrintedPreparedBranchSector degree d, Equiv.Perm (Fin S.val.external)) //
      p.1.originalBlack = black} ≃
    {R : Fin (2 * (d + 1)) ↪ PlaneSlot degree //
      let P : PlaneWickDatum r d := ⟨degree, R, fun _ => (0, 0)⟩
      ((planeInternalSlots P).filter (fun i => black i == false)).length =
        ((planeInternalSlots P).filter (fun i => black i == true)).length} := by
  classical
  let C := {p : (Σ S : PrintedPreparedBranchSector degree d, Equiv.Perm (Fin S.val.external)) //
    p.1.originalBlack = black}
  let B := {R : Fin (2 * (d + 1)) ↪ PlaneSlot degree //
    let P : PlaneWickDatum r d := ⟨degree, R, fun _ => (0, 0)⟩
    ((planeInternalSlots P).filter (fun i => black i == false)).length =
      ((planeInternalSlots P).filter (fun i => black i == true)).length}
  let embed (p : C) := p.val.1.retainedEmbedding p.val.2
  have balanced (p : C) :
      let P : PlaneWickDatum r d := ⟨degree, embed p, fun _ => (0, 0)⟩
      ((planeInternalSlots P).filter (fun i => black i == false)).length =
        ((planeInternalSlots P).filter (fun i => black i == true)).length := by
    rcases p with ⟨⟨S, π⟩, hS⟩
    dsimp only [embed]
    let A := S.val
    let E := printedPreparedBranchSlots S
    let f := A.pairs + A.pairs
    let F (k : Fin f) := E.symm (Fin.castAdd A.external k)
    let b (k : Fin A.pairs) := F (Fin.castAdd A.pairs k)
    let w (k : Fin A.pairs) := F (Fin.natAdd A.pairs k)
    obtain ⟨hf, τ, hτ⟩ :=
      printedPreparedBranch_fastOrdering S (fun _ => Equiv.refl _) π
    let P : PlaneWickDatum r d := ⟨degree, S.retainedEmbedding π, fun _ => (0, 0)⟩
    let fast := planeInternalSlots P
    have hl : List.ofFn (fast.get ∘ τ) = List.ofFn b ++ List.ofFn w := by
      rw [List.ofFn_congr hf (fast.get ∘ τ)]
      have he : (fun k : Fin f => (fast.get ∘ τ) (Fin.cast hf.symm k)) = F :=
        funext fun k => (hτ k).symm
      rw [he, List.ofFn_add]
      rfl
    have hp : (List.ofFn b ++ List.ofFn w).Perm fast := by
      rw [← hl]
      have h : (List.ofFn (fast.get ∘ τ)).Perm (List.ofFn fast.get) :=
        τ.ofFn_comp_perm fast.get
      exact h.trans (List.Perm.of_eq (List.ofFn_get fast))
    have hb (i : Fin A.pairs) : black (b i) = true :=
      (congrFun hS _).symm.trans (S.originalBlack_fast.1 i)
    have hw (i : Fin A.pairs) : black (w i) = false :=
      (congrFun hS _).symm.trans (S.originalBlack_fast.2 i)
    have h₁ : (List.ofFn b).filter (fun i => black i == true) = List.ofFn b := by
      apply List.filter_eq_self.mpr
      intro v hv
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
      simp [hb]
    have h₂ : (List.ofFn w).filter (fun i => black i == true) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro v hv
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
      simp [hw]
    have h₃ : (List.ofFn b).filter (fun i => black i == false) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro v hv
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
      simp [hb]
    have h₄ : (List.ofFn w).filter (fun i => black i == false) = List.ofFn w := by
      apply List.filter_eq_self.mpr
      intro v hv
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
      simp [hw]
    have hblack := (hp.filter (fun i => black i == true)).length_eq
    have hwhite := (hp.filter (fun i => black i == false)).length_eq
    simp only [List.filter_append, h₁, h₂, h₃, h₄, List.append_nil, List.nil_append,
      List.length_ofFn] at hblack hwhite
    exact hwhite.symm.trans hblack
  let select (p : C) : B := ⟨embed p, balanced p⟩
  apply Equiv.ofBijective select
  constructor
  · intro x y h
    exact printedPreparedBranch_retainedEmbedding_injective black (congrArg Subtype.val h)
  · rintro ⟨R, hR⟩
    obtain ⟨S, π, hS, hπ⟩ := printedPreparedBranch_retainedEmbedding_exists hr degree black R hR
    exact ⟨⟨⟨S, π⟩, hS⟩, Subtype.ext hπ⟩

/-- Reordering the input slots carries exactly the complementary fast
occurrences to the complement of the transported retention. -/
theorem printedPreparedBranch_fastComplement_perm {r d : ℕ} {degree : Fin r → ℕ}
    (R : Fin (2 * (d + 1)) ↪ PlaneSlot degree) (T : Equiv.Perm (PlaneSlot degree)) :
    let P (R' : Fin (2 * (d + 1)) ↪ PlaneSlot degree) : PlaneWickDatum r d :=
      ⟨degree, R', fun _ => (0, 0)⟩
    ((planeInternalSlots (P R)).map T).Perm (planeInternalSlots (P (R.trans T.toEmbedding))) := by
  classical
  intro P
  apply (List.perm_ext_iff_of_nodup ((planeInternalSlots_nodup (P R)).map T.injective)
    (planeInternalSlots_nodup (P (R.trans T.toEmbedding)))).mpr
  intro v
  obtain ⟨b, rfl⟩ := T.surjective v
  simp only [List.mem_map, planeInternalSlots_mem, Equiv.apply_eq_iff_eq]
  constructor
  · rintro ⟨i, hi, rfl⟩ ⟨j, hj⟩
    exact hi ⟨j, T.injective hj⟩
  · intro h
    refine ⟨b, ?_, rfl⟩
    rintro ⟨i, hi⟩
    exact h ⟨i, congrArg T hi⟩

/-- Reordering the complete input words transports the retained embedding
and its complementary charge balance together. This is the index
change at the input antisymmetrization in a tested chart datum. -/
@[expose] noncomputable def printedPreparedBranch_permutedSelectionEquiv {r d : ℕ} (hr : 0 < r)
    (degree : Fin r → ℕ) (black : PlaneSlot degree → Bool)
    (T : Equiv.Perm (PlaneSlot degree)) :
    {p : (Σ S : PrintedPreparedBranchSector degree d, Equiv.Perm (Fin S.val.external)) //
      p.1.originalBlack = black ∘ T} ≃
    {R : Fin (2 * (d + 1)) ↪ PlaneSlot degree //
      let P : PlaneWickDatum r d := ⟨degree, R, fun _ => (0, 0)⟩
      ((planeInternalSlots P).filter (fun i => black i == false)).length =
        ((planeInternalSlots P).filter (fun i => black i == true)).length} := by
  classical
  let E : Equiv.Perm (Fin (2 * (d + 1)) ↪ PlaneSlot degree) :=
    ⟨fun R => R.trans T.toEmbedding, fun R => R.trans T.symm.toEmbedding,
      fun R => Function.Embedding.ext fun i => T.symm_apply_apply (R i),
      fun R => Function.Embedding.ext fun i => T.apply_symm_apply (R i)⟩
  refine (printedPreparedBranch_selectionEquiv hr degree (black ∘ T)).trans
    (E.subtypeEquiv ?_)
  intro R
  let P (R' : Fin (2 * (d + 1)) ↪ PlaneSlot degree) : PlaneWickDatum r d :=
    ⟨degree, R', fun _ => (0, 0)⟩
  have h (a : Bool) :
      ((planeInternalSlots (P R)).filter (fun i => (black ∘ T) i == a)).length =
        ((planeInternalSlots (P (E R))).filter (fun i => black i == a)).length := by
    have hp := ((printedPreparedBranch_fastComplement_perm R T).filter (fun i => black i == a)).length_eq
    rw [List.filter_map, List.length_map] at hp
    exact hp
  change _ ↔ ((planeInternalSlots (P (E R))).filter (fun i => black i == false)).length =
    ((planeInternalSlots (P (E R))).filter (fun i => black i == true)).length
  rw [← h false, ← h true]

/-- On the ordered slots, the selection equivalence acts by the complete
word permutation after the retained packet is ordered. -/
theorem printedPreparedBranch_permutedSelectionEquiv_apply {r d : ℕ} (hr : 0 < r)
    (degree : Fin r → ℕ) (black : PlaneSlot degree → Bool)
    (T : Equiv.Perm (PlaneSlot degree))
    (p : {p : (Σ S : PrintedPreparedBranchSector degree d, Equiv.Perm (Fin S.val.external)) //
      p.1.originalBlack = black ∘ T}) :
    ((printedPreparedBranch_permutedSelectionEquiv hr degree black T p).val) =
      (p.val.1.retainedEmbedding p.val.2).trans T.toEmbedding := rfl

end TiltedIsing.Impl.Reference.GMT17Printed
