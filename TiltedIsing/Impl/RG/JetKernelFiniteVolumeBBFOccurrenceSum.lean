-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridOrder
public import TiltedIsing.Impl.RG.JetKernelOneStepWickFormExpansion
import TiltedIsing.Impl.RG.JetKernelOneStepCoordinates
import Mathlib.Tactic

/-! # Regrouping complete finite occurrence sums into signed output rows

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. The selected internal labels and
the retained labels partition the complete occurrence coordinates.
The finite regrouping retains the original signed BBF polynomial
and permits the vacuum index.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Regroup a complete finite sum by its retained labels and positions.
The entire internal sum at each output is precisely the selected
contraction used. The external test can be any assignment
of quotient site and jet labels to surviving field vectors. -/
theorem finiteVolumeJet_completeCumulantSum_eq_selectedRows
    {L X : Type*} [Fintype L] [Fintype X] {r q n m d : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (C : Matrix (Fin m) (Fin m) ℂ) (b w : L × X → Fin m)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (ψ : L × X → GeneratorSpace d) :
    let g := fun l r => C (b l) (w r)
    (∑ y : Fin (q + q + n) → L × X, gaussianCovarianceJointCumulant C
      (fun i => K i (fun j => (y ((a.words i).get j)).1)
        (fun j => (y ((a.words i).get j)).2) •
        a.insertion (gaussianPhysicalSourceVectors
          (fun j => b (y (Fin.castAdd n (Fin.castAdd q j))))
          (fun j => w (y (Fin.castAdd n (Fin.natAdd q j))))
          (fun j => ψ (y (Fin.natAdd (q + q) j)))) i)) =
    ∑ α : Fin n → L, ∑ x : Fin n → X,
      jetKernelOneStepContraction a g K α x •
        ExteriorAlgebra.ιMulti ℂ n (fun j => ψ (α j, x j)) := by
  intro g
  let T (y : Fin (q + q + n) → L × X) := gaussianCovarianceJointCumulant C
    (fun i => K i (fun j => (y ((a.words i).get j)).1)
      (fun j => (y ((a.words i).get j)).2) •
      a.insertion (gaussianPhysicalSourceVectors
        (fun j => b (y (Fin.castAdd n (Fin.castAdd q j))))
        (fun j => w (y (Fin.castAdd n (Fin.natAdd q j))))
        (fun j => ψ (y (Fin.natAdd (q + q) j)))) i)
  change (∑ y, T y) = _
  rw [← (jetWickExternalEquiv (q := q) (n := n)).sum_comp T, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro x _
  have hh := finiteVolumeJet_selectedCumulant_eq_contraction a heven C b w K α x
    (fun j => ψ (α j, x j))
  dsimp only at hh
  rw [← hh]
  apply Finset.sum_congr rfl
  intro z _
  simp only [T, jetWickExternalEquiv, Equiv.coe_fn_mk, jetKernelOneStepOccurrences,
    Fin.append_left, Fin.append_right]

/-- The same reindexing carries any finite linear readout, including
the prescribed output subtraction. The logarithm's arity
factorial can be absorbed into this map. -/
theorem finiteVolumeJet_selectedRows_map
    {L X E : Type*} [Fintype L] [Fintype X] [AddCommGroup E] [Module ℂ E]
    {r q n d : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (g : L × X → L × X → ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (ψ : L × X → GeneratorSpace d) (P : Algebra d →ₗ[ℂ] E) :
    P (∑ α : Fin n → L, ∑ x : Fin n → X,
      jetKernelOneStepContraction a g K α x •
        ExteriorAlgebra.ιMulti ℂ n (fun j => ψ (α j, x j))) =
    ∑ α : Fin n → L, ∑ x : Fin n → X,
      jetKernelOneStepContraction a g K α x •
        P (ExteriorAlgebra.ιMulti ℂ n (fun j => ψ (α j, x j))) := by
  simp only [map_sum, map_smul]

/-- A tested finite contraction can be written on anchored quotient
rows. The test is averaged over the choice of origin with exactly
the retained phase furnished by the covariance's translation law. -/
theorem finiteVolumeJet_selectedRows_anchor
    {L X E : Type*} [Fintype L] [Fintype X] [AddCommGroup X]
    [AddCommGroup E] [Module ℂ E] {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g : L × X → L × X → ℂ) (phase : X → L → ℂ)
    (hg : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (hphase : ∀ t l m, g l m ≠ 0 → phase t l.1 * phase t m.1 = 1)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (hK : ∀ t i α x, K i α (fun j => x j + t) = K i α x * ∏ j, phase t (α j))
    (pin : Fin n) (T : (Fin n → L) → (Fin n → X) → E) :
    (∑ α : Fin n → L, ∑ x : Fin n → X, jetKernelOneStepContraction a g K α x • T α x) =
      ∑ α : Fin n → L, ∑ x : {x : Fin n → X // x pin = 0},
        jetKernelOneStepContraction a g K α x.val •
          ∑ t : X, (∏ j, phase t (α j)) • T α (fun j => x.val j + t) := by
  let e : ({x : Fin n → X // x pin = 0} × X) ≃ (Fin n → X) :=
    { toFun := fun (x, t) j => x.val j + t
      invFun := fun x => (⟨fun j => x j - x pin, sub_self _⟩, x pin)
      left_inv := by
        rintro ⟨x, t⟩
        apply Prod.ext
        · apply Subtype.ext
          funext j
          change x.val j + t - (x.val pin + t) = x.val j
          rw [x.property, zero_add, add_sub_cancel_right]
        · change x.val pin + t = t
          rw [x.property, zero_add]
      right_inv := by
        intro x
        funext j
        exact sub_add_cancel _ _ }
  apply Finset.sum_congr rfl
  intro α _
  rw [← e.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro t _
  change jetKernelOneStepContraction a g K α (fun j => x.val j + t) • _ = _
  rw [jetKernelOneStepContraction_translate a heven g t (phase t)
    (hg t) (hphase t) K (hK t), mul_smul]
  rfl

/-- Translating the external test and its input phases produces exactly
the total character. The origin sum gives the volume on conserved
momenta and vanishes on every nonconserved momentum. -/
theorem finiteVolumeJet_anchor_character_sum
    {X E : Type*} [Fintype X] [AddCommGroup X]
    [AddCommGroup E] [Module ℂ E] {n : ℕ}
    (χ phase : Fin n → AddChar X ℂ) (x : Fin n → X) (v : E) :
    (∑ t : X, ((∏ j, phase j t) * ∏ j, χ j (x j + t)) • v) =
      if (∏ j, phase j * χ j) = 1 then
        ((Fintype.card X : ℂ) * ∏ j, χ j (x j)) • v
      else 0 := by
  rw [← Finset.sum_smul]
  let total : AddChar X ℂ := ∏ j, phase j * χ j
  have hterm (t : X) :
      (∏ j, phase j t) * (∏ j, χ j (x j + t)) =
        total t * ∏ j, χ j (x j) := by
    simp only [total, AddChar.prod_apply, AddChar.mul_apply,
      AddChar.map_add_eq_mul, Finset.prod_mul_distrib]
    ring
  simp_rw [hterm]
  rw [← Finset.sum_mul]
  change ((∑ t : X, total t) * ∏ j, χ j (x j)) • v = if total = 1 then _ else _
  by_cases h : total = 1
  · simp [h]
  · simp [h, AddChar.sum_eq_zero_of_ne_one h]

/-- Expand all finite coordinate sums of the input vertices and group
them as one assignment of the original occurrence slots. The original
order and all field roles are preserved by the bijection. -/
theorem finiteVolumeJetCumulant_sum_inputCoordinates
    {Y : Type*} [Fintype Y] {r N m d : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) N)
    (C : Matrix (Fin m) (Fin m) ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → Y) → ℂ)
    (v : Fin N → Y → GeneratorSpace m × GeneratorSpace d) :
    gaussianCovarianceJointCumulant C
      (fun i => ∑ y : Fin (a.words i).length → Y, K i y •
        ExteriorAlgebra.ιMulti ℂ (a.words i).length (fun j => v ((a.words i).get j) (y j))) =
      ∑ y : Fin N → Y, gaussianCovarianceJointCumulant C
        (fun i => K i (fun j => y ((a.words i).get j)) • a.insertion (fun j => v j (y j)) i) := by
  let E := externalCovarianceFunctional (d := d) C
  let f := firstSourceCumulantMultilinear (V := Fin (r + 1)) E
  simp only [← firstSourceCumulantMultilinear_gaussian]
  change f (fun i => ∑ y : Fin (a.words i).length → Y, K i y •
    ExteriorAlgebra.ιMulti ℂ (a.words i).length (fun j => v ((a.words i).get j) (y j))) = _
  rw [f.map_sum, ← (jetKernelOneStepWordEquiv a Y).sum_comp]
  apply Finset.sum_congr rfl
  intro y _
  congr 1
  funext i
  rw [a.insertion_eq]
  rfl

end TiltedIsing.Impl.RG
