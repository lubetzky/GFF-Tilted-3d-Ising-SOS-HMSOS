-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshBinarySector
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareBranchPlacement
import Mathlib.Tactic

/-! # Retained occurrence reindexing for a pair of fresh quartics -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- The original slots of the two complete quartic words. -/
abbrev PrintedFreshBinarySlot := PlaneSlot (fun _ : Fin 2 => BareEndpoint.plaquette.degree)

/-- Ordered physical retained embeddings with equal numbers of black
and white fast occurrences in their complements. -/
abbrev PrintedPreparedFreshBinaryRetained (d : ℕ) (black : PrintedFreshBinarySlot → Bool) :=
  {r : Fin (2 * (d + 1)) ↪ PrintedFreshBinarySlot //
    let A : PlaneWickDatum 2 d := ⟨fun _ => BareEndpoint.plaquette.degree, r, fun _ => 0⟩
    ((planeInternalSlots A).filter (fun i => black i == false)).length =
      ((planeInternalSlots A).filter (fun i => black i == true)).length}

/-- The fast complement remains balanced after the complete-word permutations. -/
theorem printedPreparedFreshBinary_retained_balanced {d : ℕ} {black : PrintedFreshBinarySlot → Bool}
    (S : PrintedPreparedFreshBinarySector d) (π : Equiv.Perm (Fin S.val.external))
    (ρ : Fin 2 → Equiv.Perm (Fin 4))
    (hm : S.originalBlack = black ∘ Equiv.sigmaCongrRight ρ) :
    let T : Equiv.Perm PrintedFreshBinarySlot := Equiv.sigmaCongrRight ρ
    let r := (S.retainedEmbedding π).trans T.toEmbedding
    let P : PlaneWickDatum 2 d := ⟨fun _ => BareEndpoint.plaquette.degree, r, fun _ => 0⟩
    ((planeInternalSlots P).filter (fun i => black i == false)).length =
      ((planeInternalSlots P).filter (fun i => black i == true)).length := by
  intro T r P
  let A := S.val
  let E := printedPreparedBareBranchSlots S
  let fast : List PrintedFreshBinarySlot := planeInternalSlots P
  let b (i : Fin A.pairs) : PrintedFreshBinarySlot := T (E.symm (Fin.castAdd A.external (Fin.castAdd A.pairs i)))
  let w (i : Fin A.pairs) : PrintedFreshBinarySlot := T (E.symm (Fin.castAdd A.external (Fin.natAdd A.pairs i)))
  have hcolors := S.originalBlack_fast
  have hb (i : Fin A.pairs) : black (b i) = true :=
    (congrFun hm _).symm.trans (hcolors.1 i)
  have hw (i : Fin A.pairs) : black (w i) = false :=
    (congrFun hm _).symm.trans (hcolors.2 i)
  obtain ⟨hf, τ, hτ⟩ := printedPreparedBareBranch_fastOrdering S ρ π
  change ∀ i : Fin (A.pairs + A.pairs),
    T (E.symm (Fin.castAdd A.external i)) = fast.get (τ (Fin.cast hf.symm i)) at hτ
  have hl : List.ofFn (fast.get ∘ τ) = List.ofFn b ++ List.ofFn w := by
    let F : Fin (A.pairs + A.pairs) → PrintedFreshBinarySlot :=
      fun i => T (E.symm (Fin.castAdd A.external i))
    have he := List.ofFn_congr hf (fast.get ∘ τ)
    change List.ofFn (fast.get ∘ τ) =
      List.ofFn (fun i : Fin (A.pairs + A.pairs) => fast.get (τ (Fin.cast hf.symm i))) at he
    rw [he, show (fun i : Fin (A.pairs + A.pairs) => fast.get (τ (Fin.cast hf.symm i))) = F
      from funext fun i => (hτ i).symm, List.ofFn_add]
    rfl
  have hp : (List.ofFn b ++ List.ofFn w).Perm fast := by
    rw [← hl]
    have hh : (List.ofFn (fast.get ∘ τ)).Perm (List.ofFn fast.get) :=
      τ.ofFn_comp_perm fast.get
    exact hh.trans (List.Perm.of_eq (List.ofFn_get fast))
  have hB (c : Bool) : (List.ofFn b).filter (fun i => black i == c) =
      if c then List.ofFn b else [] := by
    cases c
    · refine List.filter_eq_nil_iff.mpr ?_
      intro i hi
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hi
      simp [hb k]
    · refine List.filter_eq_self.mpr ?_
      intro i hi
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hi
      simp [hb k]
  have hW (c : Bool) : (List.ofFn w).filter (fun i => black i == c) =
      if c then [] else List.ofFn w := by
    cases c
    · refine List.filter_eq_self.mpr ?_
      intro i hi
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hi
      simp [hw k]
    · refine List.filter_eq_nil_iff.mpr ?_
      intro i hi
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hi
      simp [hw k]
  have hlen (c : Bool) : (fast.filter (fun i => black i == c)).length = A.pairs := by
    have hlen' := (hp.filter (fun i => black i == c)).length_eq
    change ((List.ofFn b ++ List.ofFn w).filter (fun i => black i == c)).length =
      (fast.filter (fun i => black i == c)).length at hlen'
    rw [← hlen']
    simp only [List.filter_append, hB c, hW c]
    cases c <;> simp
  exact (hlen false).trans (hlen true).symm

/-- For each fixed pair of complete-word permutations, the compatible
canonical sectors and their exterior permutations count each balanced
physical retained embedding exactly once. The inverse uses the original
slots prior to the two complete-word permutations. -/
@[expose] noncomputable def printedPreparedFreshBinary_retainedEquiv (d : ℕ)
    (black : PrintedFreshBinarySlot → Bool) (ρ : Fin 2 → Equiv.Perm (Fin 4)) :
    {p : (Σ S : PrintedPreparedFreshBinarySector d, Equiv.Perm (Fin S.val.external)) //
      p.1.originalBlack = black ∘ Equiv.sigmaCongrRight ρ} ≃
      PrintedPreparedFreshBinaryRetained d black := by
  classical
  let T : Equiv.Perm PrintedFreshBinarySlot := Equiv.sigmaCongrRight ρ
  let I := {p : (Σ S : PrintedPreparedFreshBinarySector d, Equiv.Perm (Fin S.val.external)) //
    p.1.originalBlack = black ∘ T}
  let J := PrintedPreparedFreshBinaryRetained d black
  let P (r : Fin (2 * (d + 1)) ↪ PrintedFreshBinarySlot) : PlaneWickDatum 2 d :=
    ⟨fun _ => BareEndpoint.plaquette.degree, r, fun _ => 0⟩
  let e (p : I) : J :=
    ⟨(p.val.1.retainedEmbedding p.val.2).trans T.toEmbedding,
      printedPreparedFreshBinary_retained_balanced p.val.1 p.val.2 ρ p.property⟩
  refine Equiv.ofBijective e ⟨?_, ?_⟩
  · intro p v hv
    apply printedPreparedBareBranch_retainedEmbedding_injective
      (children := fun _ : Fin 2 => BareEndpoint.plaquette) (black ∘ T)
    apply Function.Embedding.ext
    intro i
    apply T.injective
    exact congrArg (fun r : J => r.val i) hv
  · rintro ⟨r, hr⟩
    let v := r.trans T.symm.toEmbedding
    have hv : v.trans T.toEmbedding = r := Function.Embedding.ext fun i => T.apply_symm_apply (r i)
    have hcomp := printedPreparedBareBranch_complement_perm v T
    change ((planeInternalSlots (P v)).map T).Perm
      (planeInternalSlots (P (v.trans T.toEmbedding))) at hcomp
    rw [hv] at hcomp
    have h₀ := (hcomp.filter (fun i => black i == false)).length_eq
    have h₁ := (hcomp.filter (fun i => black i == true)).length_eq
    simp only [List.filter_map, List.length_map] at h₀ h₁
    have hb := h₀.trans (hr.trans h₁.symm)
    obtain ⟨S, π, hm, he⟩ := printedPreparedBareBranch_retainedEmbedding_exists
      (by decide : 0 < 2) (fun _ => BareEndpoint.plaquette) (black ∘ T) v hb
    refine ⟨⟨⟨S, π⟩, hm⟩, Subtype.ext ?_⟩
    change (S.retainedEmbedding π).trans T.toEmbedding = r
    rw [he, hv]

/-- The retained equivalence sends a canonical packet position to its
original physical slot after the two complete-word permutations. -/
theorem printedPreparedFreshBinary_retainedEquiv_apply (d : ℕ)
    (black : PrintedFreshBinarySlot → Bool) (ρ : Fin 2 → Equiv.Perm (Fin 4))
    (p : {p : (Σ S : PrintedPreparedFreshBinarySector d, Equiv.Perm (Fin S.val.external)) //
      p.1.originalBlack = black ∘ Equiv.sigmaCongrRight ρ}) :
    (printedPreparedFreshBinary_retainedEquiv d black ρ p).val =
      (p.val.1.retainedEmbedding p.val.2).trans (Equiv.sigmaCongrRight ρ).toEmbedding := rfl

end TiltedIsing.Impl.Reference.GMT17Printed
