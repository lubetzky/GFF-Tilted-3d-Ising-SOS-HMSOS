-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationColourBalance
import Mathlib.Tactic

/-!
# A spanning family retaining arbitrary colour imbalance

The block-factorization argument in the proof of Theorem 5.10 [`thm:truncated_expectation_bound`] is linear in insertions.
Black-then-white words span the actual integrated exterior algebra, including
odd and unbalanced words. This module supplies that reduction and its exact
fermionic multiplication sign.
-/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- Concatenation of colour-ordered words with the sign from moving the
first word's white generators past the second word's black generators. -/
theorem gaussianColourWord_mul {n r s u v : ℕ}
    (b : Fin r → Fin n) (w : Fin s → Fin n)
    (b' : Fin u → Fin n) (w' : Fin v → Fin n) :
    gaussianColourWord b w * gaussianColourWord b' w' =
      ((-1 : ℤˣ) ^ (u * s)) •
        gaussianColourWord (Fin.append b b') (Fin.append w w') := by
  unfold gaussianColourWord
  have h := ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm ℂ
    (whiteVector ∘ w) (blackVector ∘ b')
  calc
    _ = ExteriorAlgebra.ιMulti ℂ r (blackVector ∘ b) *
        ((ExteriorAlgebra.ιMulti ℂ s (whiteVector ∘ w) *
          ExteriorAlgebra.ιMulti ℂ u (blackVector ∘ b')) *
          ExteriorAlgebra.ιMulti ℂ v (whiteVector ∘ w')) := by simp only [mul_assoc]
    _ = ((-1 : ℤˣ) ^ (u * s)) •
        ((ExteriorAlgebra.ιMulti ℂ r (blackVector ∘ b) *
          ExteriorAlgebra.ιMulti ℂ u (blackVector ∘ b')) *
         (ExteriorAlgebra.ιMulti ℂ s (whiteVector ∘ w) *
          ExteriorAlgebra.ιMulti ℂ v (whiteVector ∘ w'))) := by
      rw [h, smul_mul_assoc, mul_smul_comm]
      simp only [mul_assoc]
    _ = _ := by
      rw [ExteriorAlgebra.ιMulti_mul_ιMulti, ExteriorAlgebra.ιMulti_mul_ιMulti]
      have hb : Fin.append (blackVector ∘ b) (blackVector ∘ b') =
          blackVector ∘ Fin.append b b' := by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Function.comp_def]
      have hw : Fin.append (whiteVector ∘ w) (whiteVector ∘ w') =
          whiteVector ∘ Fin.append w w' := by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Function.comp_def]
      rw [hb, hw]

/-- The colour-word spanning carrier, with independently quantified black
and white lengths (Theorem 5.10 [`thm:truncated_expectation_bound`]). -/
@[expose] def gaussianColourWords (n : ℕ) : Set (Algebra n) :=
  Set.range fun t : Σ r s, (Fin r → Fin n) × (Fin s → Fin n) =>
    gaussianColourWord t.2.2.1 t.2.2.2

private theorem gaussianColourWords_span_mul {n : ℕ} {F G : Algebra n}
    (hF : F ∈ Submodule.span ℂ (gaussianColourWords n))
    (hG : G ∈ Submodule.span ℂ (gaussianColourWords n)) :
    F * G ∈ Submodule.span ℂ (gaussianColourWords n) := by
  induction hF, hG using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨⟨r, s, b, w⟩, rfl⟩ := hx
    obtain ⟨⟨u, v, b', w'⟩, rfl⟩ := hy
    rw [gaussianColourWord_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨r + u, s + v, Fin.append b b', Fin.append w w'⟩, rfl⟩)
  | zero_left => simp
  | zero_right => simp
  | add_left x y z _ _ _ hx hy => simpa only [add_mul] using Submodule.add_mem _ hx hy
  | add_right x y z _ _ _ hx hy => simpa only [mul_add] using Submodule.add_mem _ hx hy
  | smul_left c x y _ _ h => simpa only [smul_mul_assoc] using Submodule.smul_mem _ c h
  | smul_right c x y _ _ h => simpa only [mul_smul_comm] using Submodule.smul_mem _ c h

/-- Colour-ordered monomials span the actual exterior algebra; no parity
or balance assumption is imposed by this reduction. -/
theorem gaussianColourWords_span (n : ℕ) :
    Submodule.span ℂ (gaussianColourWords n) = ⊤ := by
  apply top_unique
  intro F hFtop
  clear hFtop
  have h1 : (1 : Algebra n) ∈ Submodule.span ℂ (gaussianColourWords n) := by
    have h := Submodule.subset_span (R := ℂ)
      (s := gaussianColourWords n) ⟨⟨0, 0, Fin.elim0, Fin.elim0⟩, rfl⟩
    simpa [gaussianColourWord] using h
  induction F using ExteriorAlgebra.induction with
  | algebraMap c => simpa only [Algebra.smul_def, mul_one] using Submodule.smul_mem _ c h1
  | ι z =>
    have hz : z = ∑ i : Fin (2 * n), z i • Pi.single i (1 : ℂ) := by
      ext j
      simp [Pi.single_apply]
    rw [hz, map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    apply Submodule.smul_mem
    by_cases hi : i.val < n
    · let j : Fin n := ⟨i.val, hi⟩
      have he : i = j.castLE (by omega) := by ext; rfl
      rw [he]
      have h := Submodule.subset_span (R := ℂ) (s := gaussianColourWords n)
        ⟨⟨1, 0, fun _ => j, Fin.elim0⟩, rfl⟩
      simpa [gaussianColourWord, ExteriorAlgebra.ιMulti_succ_apply,
        blackVector, Function.comp_def] using h
    · let j : Fin n := ⟨i.val - n, by omega⟩
      have he : i = (⟨n + j.val, by omega⟩ : Fin (2 * n)) := by ext; dsimp [j]; omega
      rw [he]
      have h := Submodule.subset_span (R := ℂ) (s := gaussianColourWords n)
        ⟨⟨0, 1, Fin.elim0, fun _ => j⟩, rfl⟩
      simpa [gaussianColourWord, ExteriorAlgebra.ιMulti_succ_apply,
        whiteVector, Function.comp_def] using h
  | mul F G hF hG => exact gaussianColourWords_span_mul hF hG
  | add F G hF hG => exact Submodule.add_mem _ hF hG

end TiltedIsing.Impl.RG
