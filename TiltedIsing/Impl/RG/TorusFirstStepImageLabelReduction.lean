-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageBBFCoordinates
public import TiltedIsing.Impl.RG.FirstTreesExternalWords
import Mathlib.Tactic

/-! # Output label assignments of a BBF summand (part of step (e3))

The BBF coordinate sum (`torusFirstStepBBFCoordinateSum`) runs over all
assignments `label : Fin t → Fin (2d)` of output generators to the external slots;
each summand carries the exterior coordinate of `label` on the output support `U`.
When `U` is the support of distinct generators `v : Fin m → Fin (2d)` (the legs of
a row), only the assignments `v ∘ σ` with `σ : Fin t ≃ Fin m` survive. On the torus
side `v` are the row generators, on the planar side the window labels of the lifted
legs; the two sums are then indexed by the same permutations `σ` (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]: the lines of one summand are matched leg by leg).

* `torusFirstStepBBFCoordinateSummand_eq_zero_of_coord`: a summand vanishes when its
  exterior coordinate does.
* `sum_labels_eq_sum_perm`: the sum over label assignments of a family vanishing off
  nonzero coordinates is the sum over the bijections of the external slots with the
  legs.

These are proof-structure lemmas, not source statements.
-/

public section
open scoped BigOperators Classical

namespace TiltedIsing.Impl.RG

open Grassmann

/-- A BBF summand vanishes when the exterior coordinate of its labels does. -/
theorem torusFirstStepBBFCoordinateSummand_eq_zero_of_coord
    {V : Type*} [Fintype V] [LinearOrder V] {q d t : ℕ}
    (a : GaussianOccurrenceFamily V (q + q + t)) (C : Matrix (Fin q) (Fin q) ℂ)
    (e : Fin t → GeneratorSpace d) (U : Finset (Fin (2 * d)))
    (S : Finset (ForestPair V)) (h : ContractionHistory q S.toList.length)
    (label : Fin t → Fin (2 * d))
    (hc : (monomialBasis d).coord U
      (ExteriorAlgebra.ιMulti ℂ t (fun j => Pi.single (label j) 1)) = 0) :
    torusFirstStepBBFCoordinateSummand a C e U S h label = 0 := by
  unfold torusFirstStepBBFCoordinateSummand
  rw [hc, mul_zero]

/-- An injective assignment with the support of distinct generators `v` factors
through `v`. -/
theorem exists_perm_of_image_eq {m t D : ℕ} (v : Fin m → Fin D) (hv : Function.Injective v)
    (label : Fin t → Fin D) (hl : Function.Injective label)
    (himage : Finset.univ.image v = Finset.univ.image label) :
    ∃ σ : Fin t ≃ Fin m, label = v ∘ σ := by
  have hmem (j : Fin t) : ∃ i, v i = label j := by
    have : label j ∈ Finset.univ.image v := by
      rw [himage]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp this
    exact ⟨i, hi⟩
  choose f hf using hmem
  have hfinj : Function.Injective f := by
    intro j k hjk
    apply hl
    rw [← hf j, ← hf k, hjk]
  have hfsurj : Function.Surjective f := by
    intro i
    have : v i ∈ Finset.univ.image label := by
      rw [← himage]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp this
    exact ⟨j, hv ((hf j).trans hj)⟩
  refine ⟨Equiv.ofBijective f ⟨hfinj, hfsurj⟩, ?_⟩
  funext j
  exact (hf j).symm

/-- **Label assignments reduce to permutations.** If `G` vanishes on every label
assignment whose exterior coordinate on the support `U = image v` of distinct
generators `v` vanishes, the sum of `G` over all label assignments is its sum over
the bijections `σ` of the external slots with the generators of `v`. -/
theorem sum_labels_eq_sum_perm {d t m : ℕ} (v : Fin m → Fin (2 * d))
    (hv : Function.Injective v) (G : (Fin t → Fin (2 * d)) → ℂ)
    (hG : ∀ label, (monomialBasis d).coord (Finset.univ.image v)
      (ExteriorAlgebra.ιMulti ℂ t (fun j => Pi.single (label j) 1)) = 0 → G label = 0) :
    ∑ label, G label = ∑ σ : Fin t ≃ Fin m, G (v ∘ σ) := by
  have hinj : Function.Injective (fun σ : Fin t ≃ Fin m => v ∘ σ) := by
    intro σ τ h
    ext j
    exact congrArg Fin.val (hv (congrFun h j))
  rw [← Finset.sum_image (fun σ _ τ _ h => hinj h)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro label _ hnot
  apply hG
  by_contra hc
  have hb : (fun j => (Pi.single (label j) 1 : Fin (2 * d) → ℂ)) =
      (Pi.basisFun ℂ (Fin (2 * d))) ∘ label := by
    funext j
    simp [Pi.basisFun_apply]
  by_cases hl : Function.Injective label
  · have hn := firstTreeExternalBasisWord_coord_norm label (Finset.univ.image v)
    rw [← hb] at hn
    by_cases hU : Finset.univ.image v = Finset.univ.image label
    · obtain ⟨σ, hσ⟩ := exists_perm_of_image_eq v hv label hl hU
      exact hnot (Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, hσ.symm⟩)
    · rw [ite_eq_right hU, norm_le_zero_iff] at hn
      exact hc hn
  · have hz : ExteriorAlgebra.ιMulti ℂ t
        (fun j => (Pi.single (label j) 1 : Fin (2 * d) → ℂ)) = 0 := by
      rw [hb]
      exact AlternatingMap.map_eq_zero_of_not_injective _ _
        (fun h => hl (Function.Injective.of_comp h))
    rw [hz, map_zero] at hc
    exact hc rfl

end TiltedIsing.Impl.RG

/-! ## Statements

Proof structure for the matching of the BBF summands of the torus and planar
expansions in `lem:finite-size-source-kernels` (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; used by
Theorem 5.15 [`thm:torus-first-step`]). None is a source node; no premise of a source
statement is involved.

* `torusFirstStepBBFCoordinateSummand_eq_zero_of_coord` — a summand is a multiple of
  its exterior coordinate.
* `exists_perm_of_image_eq` — an injective `label` with the same image as an
  injective `v` is `v ∘ σ` for a bijection `σ`.
* `sum_labels_eq_sum_perm` — `Σ_label G(label) = Σ_{σ : Fin t ≃ Fin m} G(v ∘ σ)` when `G`
  vanishes wherever the exterior coordinate of `label` on `image v` vanishes
  (noninjective labels, or a different support). Applied with `G` a BBF summand
  (`torusFirstStepBBFCoordinateSummand_eq_zero_of_coord`), on the torus side with `v`
  the row generators and on the planar side with `v` the window labels of the lifted
  legs; both sums are then indexed by the same `σ`.
-/
