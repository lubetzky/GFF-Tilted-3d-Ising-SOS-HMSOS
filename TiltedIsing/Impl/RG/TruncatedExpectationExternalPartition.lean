-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationExternalBlocks
public import TiltedIsing.Impl.RG.TruncatedExpectationCumulantBridge
import Mathlib.Tactic

/-! # Actual external-valued partition moments

See the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]: complete even vertices are grouped without a sign in the
joint exterior algebra, and Gaussian independence then factors the actual
external-valued moment. Odd integrated parts and singular masks are allowed.
-/

public section

open Classical

namespace TiltedIsing.Impl.RG

open Grassmann

/-- A supported joint insertion depends only on its block covariance. -/
theorem externalCovarianceFunctional_eq_of_supported {N d : ℕ}
    (C D : Matrix (Fin N) (Fin N) ℂ) (S : Set (Fin N))
    (hCD : ∀ i ∈ S, ∀ j ∈ S, C i j = D i j)
    {F : GaussianExternalAlgebra N d}
    (hF : F ∈ Submodule.span ℂ (gaussianExternalWordsOn S)) :
    externalCovarianceFunctional C F = externalCovarianceFunctional D F := by
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, s, t, b, w, e, hb, hw, rfl⟩ := hx
    rw [externalCovarianceFunctional_word, externalCovarianceFunctional_word,
      gaussianCovarianceFunctional_eq_of_supported C D S hCD
        (Submodule.subset_span ⟨r, s, b, w, hb, hw, rfl⟩)]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul c x _ hx => simp only [map_smul, hx]

/-- Actual moments of arbitrary even complete integrated vertices factor
over arbitrary labelled partition blocks after replica masking. Field
labels are occurrence labels; repeated physical labels may subsequently
be identified by the proved colour-preserving naturality theorem.

The support premise describes which occurrence belongs to which vertex;
it is not a Gaussian factorization assumption. The full source theorem
also needs external-word assembly and the ordered-partition/Möbius identity. -/
theorem externalCovarianceFunctional_partition_moments_of_supported
    {V : Type*} [Fintype V] [LinearOrder V] {N d k : ℕ}
    (C : Matrix (Fin N) (Fin N) ℂ) (vertex : Fin N → V)
    (r : V → ℕ) (v : (i : V) → Fin (r i) → (GeneratorSpace N × GeneratorSpace d))
    (heven : ∀ i, Even (r i)) (f : V → Fin k)
    (hsupport : ∀ i, ExteriorAlgebra.ιMulti ℂ (r i) (v i) ∈
      Submodule.span ℂ (gaussianExternalWordsOn {a | vertex a = i})) :
    externalCovarianceFunctional (gaussianBlockMatrix (f ∘ vertex) (f ∘ vertex) C)
      (((Finset.univ.sort (· ≤ ·)).map
        (fun i => ExteriorAlgebra.ιMulti ℂ (r i) (v i))).prod) =
      (List.ofFn fun j : Fin k => externalCovarianceFunctional C
        ((((Finset.univ.filter fun i => f i = j).sort (· ≤ ·)).map
          (fun i => ExteriorAlgebra.ιMulti ℂ (r i) (v i))).prod)).prod := by
  let X := fun i => ExteriorAlgebra.ιMulti ℂ (r i) (v i)
  let S := fun j : Fin k => {a : Fin N | f (vertex a) = j}
  let Y := fun j : Fin k =>
    ((((Finset.univ.filter fun i => f i = j).sort (· ≤ ·)).map X).prod)
  let D := gaussianBlockMatrix (f ∘ vertex) (f ∘ vertex) C
  have hY (j : Fin k) : Y j ∈ Submodule.span ℂ (gaussianExternalWordsOn (S j)) := by
    apply gaussianExternalWordsOn_list_prod
    intro i hi
    have hi0 : i ∈ Finset.univ.filter (fun i => f i = j) := by simpa using hi
    have hi' : f i = j := (Finset.mem_filter.mp hi0).2
    apply Submodule.span_mono (gaussianExternalWordsOn_mono (S := {a | vertex a = i}) _) (hsupport i)
    intro a ha
    change f (vertex a) = j
    rw [ha, hi']
  have hcross : (List.ofFn (fun j : Fin k => j)).Pairwise
      (fun i j => ∀ a ∈ S i, ∀ b ∈ S j, D a b = 0 ∧ D b a = 0) := by
    apply List.pairwise_ofFn.mpr
    intro i j hij a ha b hb
    have hne : f (vertex a) ≠ f (vertex b) := by
      change f (vertex a) = i at ha
      change f (vertex b) = j at hb
      rw [ha, hb]
      exact ne_of_lt hij
    simp [D, gaussianBlockMatrix, hne, Ne.symm hne]
  have hfac := externalCovarianceFunctional_independent_family D S Y
    (List.ofFn (fun j : Fin k => j)) (fun j _ => hY j) hcross
  simp only [List.map_ofFn, Function.comp_def] at hfac
  have hgroup := completeEvenVertex_partition_product r v heven f
  change externalCovarianceFunctional D _ = _
  rw [← hgroup]
  change externalCovarianceFunctional D (List.ofFn Y).prod = _
  rw [hfac]
  congr 1
  apply List.ofFn_inj.mpr
  funext j
  exact externalCovarianceFunctional_eq_of_supported D C (S j) (by
    intro a ha b hb
    change f (vertex a) = j at ha
    change f (vertex b) = j at hb
    simp [D, gaussianBlockMatrix, Function.comp_def, ha, hb]) (hY j)


/-- The actual Berezin cumulant is its covariance-mask Möbius projection
for supported even complete vertices. Block factorization is proved above,
not assumed here. Support merely records the occurrence-to-vertex map. -/
theorem gaussianJointCumulant_eq_externalReplica_of_supported
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {N d : ℕ}
    (K : Matrix (Fin N) (Fin N) ℂ) (hK : K.det ≠ 0)
    (vertex : Fin N → V) (r : V → ℕ)
    (v : (i : V) → Fin (r i) → (GeneratorSpace N × GeneratorSpace d))
    (heven : ∀ i, Even (r i))
    (hsupport : ∀ i, ExteriorAlgebra.ιMulti ℂ (r i) (v i) ∈
      Submodule.span ℂ (gaussianExternalWordsOn {a | vertex a = i})) :
    gaussianJointCumulant K hK (fun i => ExteriorAlgebra.ιMulti ℂ (r i) (v i)) =
      ∑ P : Setoid V, (wickPartitionCoefficient P : ℂ) •
        externalCovarianceFunctional
          (gaussianBlockMatrix (fun a => Quotient.mk P (vertex a))
            (fun a => Quotient.mk P (vertex a)) K⁻¹.transpose)
          (((Finset.univ.sort (· ≤ ·)).map
            (fun i => ExteriorAlgebra.ιMulti ℂ (r i) (v i))).prod) := by
  apply gaussianJointCumulant_eq_mobius_of_partition_moments
  intro P k e
  have hf := externalCovarianceFunctional_partition_moments_of_supported
    K⁻¹.transpose vertex r v heven (fun i => e (Quotient.mk P i)) hsupport
  have hmask : gaussianBlockMatrix
      ((fun i => e (Quotient.mk P i)) ∘ vertex)
      ((fun i => e (Quotient.mk P i)) ∘ vertex) K⁻¹.transpose =
      gaussianBlockMatrix (fun a => Quotient.mk P (vertex a))
        (fun a => Quotient.mk P (vertex a)) K⁻¹.transpose := by
    ext a b
    simp only [gaussianBlockMatrix, Function.comp_apply, Equiv.apply_eq_iff_eq]
    split_ifs <;> rfl
  rw [hmask] at hf
  rw [hf]
  congr 1
  apply List.ofFn_inj.mpr
  funext j
  rw [externalCovarianceFunctional_eq K hK]
  rfl

end TiltedIsing.Impl.RG
