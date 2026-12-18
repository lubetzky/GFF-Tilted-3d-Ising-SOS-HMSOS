-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopShuffleSign
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.Tactic

/-! # The shuffle sign when only the outgoing order changes

The ordered retained word changes by the signature of its permutation.
The fast word stays in occurrence order. Comparing the two factorizations
of the exterior word of independent slot generators gives the sign.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Classical TiltedIsing.Impl.Grassmann

private theorem planeOutputPermutation_range {α : Type*} {n : ℕ} (e : Fin n ↪ α)
    (σ : Equiv.Perm (Fin n)) :
    Set.range (e ∘ σ) = Set.range e := by
  ext a
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨σ j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨σ.symm j, by simp⟩

/-- Reorder only the retained occurrences, leaving the value on each
fast slot at its original position. -/
noncomputable abbrev planeWickDatumPermuteOutput {s m : ℕ} (D : PlaneWickDatum s m)
    (σ : Equiv.Perm (Fin (2 * (m + 1)))) : PlaneWickDatum s m :=
  { degree := D.degree
    external := σ.toEmbedding.trans D.external
    internal := fun i => D.internal
      ⟨i.val, fun ⟨j, h⟩ => i.property ⟨σ.symm j, by
        simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.apply_symm_apply, h]⟩⟩ }

/-- The fast list is insensitive to the order of the retained slots. -/
theorem planeInternalSlots_permute_output {s m : ℕ} (D : PlaneWickDatum s m)
    (σ : Equiv.Perm (Fin (2 * (m + 1)))) :
    planeInternalSlots (planeWickDatumPermuteOutput D σ) = planeInternalSlots D := by
  have h : Set.range (planeWickDatumPermuteOutput D σ).external = Set.range D.external :=
    planeOutputPermutation_range D.external σ
  simp only [planeInternalSlots, h]

private theorem exteriorWord_perm {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (v : Fin n → M) (σ : Equiv.Perm (Fin n)) :
    exteriorWord (List.ofFn (v ∘ σ)) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) • exteriorWord (List.ofFn v) := by
  have h := (ExteriorAlgebra.ιMulti ℂ n).map_perm v σ
  simpa only [ExteriorAlgebra.ιMulti_apply, exteriorWord, List.map_ofFn,
    Units.smul_def, Int.cast_smul_eq_zsmul, Function.comp_def] using h

private theorem basisExteriorWord_top_ne_zero (n : ℕ) :
    exteriorWord (List.ofFn (Pi.basisFun ℂ (Fin n))) ≠ 0 := by
  let b := Pi.basisFun ℂ (Fin n)
  have hO : (Finset.univ : Finset (Fin n)).orderEmbOfFin (by simp) =
      OrderEmbedding.ofStrictMono id strictMono_id := by
    exact (Finset.orderEmbOfFin_unique' (s := Finset.univ) (k := n) (by simp)
      (f := OrderEmbedding.ofStrictMono id strictMono_id) (by simp)).symm
  have hE : Set.powersetCard.ofFinEmbEquiv.symm
      (Set.powersetCard.ofCard (s := (Finset.univ : Finset (Fin n))) (by simp)) =
      OrderEmbedding.ofStrictMono id strictMono_id := by
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
    exact hO
  have h : b.ExteriorAlgebra Finset.univ = exteriorWord (List.ofFn b) := by
    rw [ExteriorAlgebra.basis_apply_ofCard (b := b) (n := n) (by simp),
      ExteriorAlgebra.ιMulti_family, hE, ExteriorAlgebra.ιMulti_apply]
    simp only [exteriorWord, List.map_ofFn]
    rfl
  rw [← h]
  exact b.ExteriorAlgebra.ne_zero _

/-- Reordering the outgoing slots multiplies the external shuffle
sign by the same signature as their exterior product. -/
theorem planeExternalSign_permute_output {s m : ℕ} (D : PlaneWickDatum s m)
    (σ : Equiv.Perm (Fin (2 * (m + 1)))) :
    planeExternalSign (planeWickDatumPermuteOutput D σ) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * planeExternalSign D := by
  let E := planeWickDatumPermuteOutput D σ
  let l := planeSlots D.degree
  let idx := List.Nodup.getEquivOfForallMemList l (planeSlots_nodup D.degree)
    (fun _ => planeSlots_mem _)
  let b := Pi.basisFun ℂ (Fin l.length)
  let v : PlaneSlot D.degree → (Fin l.length → ℂ) := fun i => b (idx.symm i)
  have hl : l.map v = List.ofFn b := by
    calc
      _ = (List.ofFn l.get).map v := congrArg (List.map v) (List.ofFn_get l).symm
      _ = _ := by
        rw [List.map_ofFn]
        apply congrArg List.ofFn
        funext i
        exact congrArg b (idx.symm_apply_apply i)
  have hne : exteriorWord (l.map v) ≠ 0 := by
    rw [hl]
    exact basisExteriorWord_top_ne_zero l.length
  let extD := exteriorWord ((List.ofFn D.external).map v)
  let extE := exteriorWord ((List.ofFn E.external).map v)
  let fast := exteriorWord ((planeInternalSlots D).map v)
  let z : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)
  have hd := planeSlots_exteriorWord_selected_signed D v
  change exteriorWord (l.map v) = planeExternalSign D • (extD * fast) at hd
  have he := planeSlots_exteriorWord_selected_signed E v
  rw [planeInternalSlots_permute_output D σ] at he
  change exteriorWord (l.map v) = planeExternalSign E • (extE * fast) at he
  have hperm : extE = z • extD := by
    dsimp only [extE, extD]
    rw [List.map_ofFn, List.map_ofFn]
    exact exteriorWord_perm (v ∘ D.external) σ
  rw [hperm, smul_mul_assoc, smul_smul] at he
  have hp : extD * fast ≠ 0 := by
    intro h
    exact hne (hd.trans (by rw [h, smul_zero]))
  have hsign := smul_left_injective ℂ hp (hd.symm.trans he)
  have hz : z * z = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [z, h]
  change planeExternalSign E = z * planeExternalSign D
  rw [hsign, mul_left_comm, hz, mul_one]

end TiltedIsing.Impl.Reference.GMT17Native
