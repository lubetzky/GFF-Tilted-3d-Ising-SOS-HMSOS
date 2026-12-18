-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopOccurrence
public import TiltedIsing.Impl.Reference.GMT17NativeMajoranaDoubling
import Mathlib.Data.List.Nodup
import Mathlib.Tactic

/-! # Distinguishable retained occurrences in the top-shell Wick sum

A choice of retained occurrences can be isolated before any spatial
summation. The partition mask acts only on the fast occurrence labels.
The sign of the exterior reordering is a single unit, independent of
the partition. This is needed for an absolute bound that keeps the
connected contraction intact.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The raw input list uses each distinguishable field slot once. -/
theorem planeSlots_nodup {s : ℕ} (degree : Fin s → ℕ) :
    (planeSlots degree).Nodup := by
  exact List.Nodup.sigma (List.nodup_finRange _) (fun _ => List.nodup_finRange _)

@[simp] theorem planeSlots_mem {s : ℕ} {degree : Fin s → ℕ} (i : PlaneSlot degree) :
    i ∈ planeSlots degree := by
  rcases i with ⟨a, b⟩
  simp [planeSlots]

@[simp] theorem planeInternalSlots_mem {s m : ℕ} (D : PlaneWickDatum s m)
    (i : PlaneSlot D.degree) :
    i ∈ planeInternalSlots D ↔ i ∉ Set.range D.external := by
  classical
  simp [planeInternalSlots]

/-- Splitting a Wick datum into its retained word and its fast word
is a permutation of the original occurrences. -/
theorem planeSlots_perm_selected {s m : ℕ} (D : PlaneWickDatum s m) :
    (planeSlots D.degree).Perm
      (List.ofFn (fun i => D.external i) ++ planeInternalSlots D) := by
  classical
  have hfast : (planeInternalSlots D).Nodup :=
    (planeSlots_nodup D.degree).filter _
  have hslow : (List.ofFn (fun i => D.external i)).Nodup :=
    List.nodup_ofFn.mpr D.external.injective
  have hdis : List.Disjoint (List.ofFn (fun i => D.external i)) (planeInternalSlots D) := by
    intro u hu hv
    exact (planeInternalSlots_mem D u).mp hv (List.mem_ofFn.mp hu)
  have hall := List.nodup_append'.mpr ⟨hslow, hfast, hdis⟩
  apply (List.perm_ext_iff_of_nodup (planeSlots_nodup D.degree) hall).mpr
  intro u
  simp only [planeSlots_mem, true_iff, List.mem_append, planeInternalSlots_mem, List.mem_ofFn]
  exact em (u ∈ Set.range D.external)

private theorem exteriorWord_perm_unit {α M : Type*} [AddCommGroup M] [Module ℂ M]
    (v : α → M) {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ ε : ℂ, ‖ε‖ = 1 ∧ exteriorWord (l₁.map v) = ε • exteriorWord (l₂.map v) := by
  induction h with
  | nil => exact ⟨1, norm_one, by simp⟩
  | cons a h ih =>
    obtain ⟨ε, hε, he⟩ := ih
    refine ⟨ε, hε, ?_⟩
    simp only [List.map_cons, exteriorWord, List.prod_cons] at he ⊢
    rw [he, Algebra.mul_smul_comm]
  | swap a b l =>
    refine ⟨-1, by simp, ?_⟩
    simp only [List.map_cons, exteriorWord, List.prod_cons, neg_smul, one_smul]
    rw [← mul_assoc, ← mul_assoc, ← neg_mul]
    congr 1
    exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := ℂ) (v b) (v a))
  | trans h₁ h₂ ih₁ ih₂ =>
    obtain ⟨ε, hε, he⟩ := ih₁
    obtain ⟨δ, hδ, hd⟩ := ih₂
    exact ⟨ε * δ, by rw [norm_mul, hε, hδ, mul_one], by rw [he, hd, smul_smul]⟩

/-- The signs introduced by moving all external occurrences to the
front can be held fixed for every masked line. -/
theorem planeSlots_exteriorWord_selected_unit {s m : ℕ} (D : PlaneWickDatum s m)
    {M : Type*} [AddCommGroup M] [Module ℂ M] (v : PlaneSlot D.degree → M) :
    ∃ ε : ℂ, ‖ε‖ = 1 ∧
      exteriorWord ((planeSlots D.degree).map v) =
        ε • (exteriorWord ((List.ofFn (fun i => D.external i)).map v) *
          exteriorWord ((planeInternalSlots D).map v)) := by
  obtain ⟨ε, hε, he⟩ := exteriorWord_perm_unit v (planeSlots_perm_selected D)
  refine ⟨ε, hε, ?_⟩
  simpa only [List.map_append, exteriorWord, List.prod_append] using he

/-- A masked moment with fixed fast and external occurrences factors
into the ordered Pfaffian and its exact external word. -/
theorem planeTop_selected_maskedMoment {α : Type*} {d e : ℕ}
    (C : Matrix (Fin d) (Fin d) ℂ) (v : α → GeneratorSpace d × GeneratorSpace e)
    (fast slow : List α) (K : α → α → ℂ)
    (hfast : ∀ i ∈ fast, (v i).2 = 0)
    (hslow : ∀ i ∈ slow, (v i).1 = 0)
    (hpair : ∀ i ∈ fast, ∀ j ∈ fast, chargedJointPairing C (v i) (v j) = K i j) :
    externalCovarianceFunctional C (exteriorWord (slow.map v) * exteriorWord (fast.map v)) =
      planePfaffian K fast.length fast • exteriorWord (slow.map (fun i => (v i).2)) := by
  let F := ExteriorAlgebra.map (LinearMap.snd ℂ (GeneratorSpace d) (GeneratorSpace e))
  have hslowB : ∀ x ∈ slow.map v, chargedJointPairing C x = 0 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    apply LinearMap.ext
    intro y
    change chargedPairing C (v i).1 y.1 = 0
    simp [hslow i hi]
  have hfastF : ∀ i ∈ fast, F (ExteriorAlgebra.ι ℂ (v i)) = 0 := by
    intro i hi
    dsimp only [F]
    rw [ExteriorAlgebra.map_apply_ι, LinearMap.snd_apply, hfast i hi, map_zero]
  have hslowF : F (exteriorWord (slow.map v)) =
      exteriorWord (slow.map (fun i => (v i).2)) := by
    simp only [F, exteriorWord, map_list_prod, List.map_map, Function.comp_def,
      ExteriorAlgebra.map_apply_ι, LinearMap.snd_apply]
  rw [externalCovarianceFunctional_eq_exteriorWick,
    exteriorWick_spectators_of_pairing_zero _ _ _ hslowB]
  change F (_ * _) = _
  rw [map_mul, hslowF, planePfaffian_exteriorWick_project _ _ _ _ _ _ hfastF hpair,
    Algebra.smul_def, Algebra.commutes]

end TiltedIsing.Impl.Reference.GMT17Native
