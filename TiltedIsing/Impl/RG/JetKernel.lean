-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeCovariantKernels
import Mathlib.Tactic

/-!
# Unpinned jet kernels for the induction

Carrier for the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. Derivatives are labels on individual legs.
The carrier has neither a distinguished position nor a test nor an external
cutoff. Finiteness of the scale norm is stated separately from the algebraic
carrier, so it can be established for each constructed output.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The six two-dimensional derivative multi-indices of order at most two. -/
abbrev JetMultiIndex := {m : Fin 2 → ℕ // ∑ a, m a ≤ 2}

/-- Order of one derivative label. -/
@[expose] def JetMultiIndex.order (m : JetMultiIndex) : ℕ := ∑ a, m.val a

/-- A field label contains its color/Fermi label and its derivative label. -/
abbrev JetLeg := Fin 4 × JetMultiIndex

/-- Total derivative order of an occurrence word. -/
@[expose] def jetWordOrder {n : ℕ} (a : Fin n → JetLeg) : ℕ :=
  ∑ i, (a i).2.order

/-- The total Fermi momentum of a jet word ignores its derivative labels. -/
@[expose] noncomputable def jetWordMomentum (p : Fin 2 → ℝ × ℝ)
    {n : ℕ} (a : Fin n → JetLeg) : ℝ × ℝ :=
  ∑ i, infraredSignedMomentum (a i).1 (p (infraredLabelFlavor (a i).1))

/-- Algebraic jet carrier. The support condition includes evenness and
balance; the translation law retains the full Fermi character. -/
structure JetKernel (p : Fin 2 → ℝ × ℝ) where
  value : (n : ℕ) → (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ
  antisymmetric : ∀ n a x (π : Equiv.Perm (Fin n)),
    value n (a ∘ π) (x ∘ π) = (Equiv.Perm.sign π : ℂ) * value n a x
  support : ∀ n a, ¬ (2 ≤ n ∧ Even n ∧ InfraredBalancedLabels (fun i => (a i).1)) →
    ∀ x, value n a x = 0
  translate : ∀ n a x z, value n a (fun i => x i + z) =
    value n a x * renormalizedLatticeCharacter (jetWordMomentum p a) z

/-- Each fixed jet sector is an ordinary unpinned covariant kernel. -/
@[expose] def JetKernel.sector {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (n : ℕ) (a : Fin n → JetLeg) : RenormalizedCovariantKernel n (jetWordMomentum p a) where
  value := K.value n a
  translate := K.translate n a

/-- Reduction deletes only cross-flavor quadratic sectors. It does not
impose flavor conservation at higher degrees. -/
@[expose] def JetKernel.IsReduced {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) : Prop :=
  ∀ (a : Fin 2 → JetLeg),
    infraredLabelFlavor (a 0).1 ≠ infraredLabelFlavor (a 1).1 →
      ∀ x, K.value 2 a x = 0

/-- The derivative support encoding the quadratic and quartic Taylor gains. -/
@[expose] def JetKernel.IsIrrelevant {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) : Prop :=
  K.IsReduced ∧
    (∀ (a : Fin 2 → JetLeg), jetWordOrder a < 2 → ∀ x, K.value 2 a x = 0) ∧
    (∀ (a : Fin 4 → JetLeg), jetWordOrder a < 1 → ∀ x, K.value 4 a x = 0)

/-- The zero interaction belongs to the carrier without any analytic premise. -/
@[expose] def JetKernel.zero (p : Fin 2 → ℝ × ℝ) : JetKernel p where
  value _ _ _ := 0
  antisymmetric _ _ _ _ := by simp
  support _ _ _ _ := rfl
  translate _ _ _ _ := by simp

/-- Pointwise addition is addition of full kernels. -/
@[expose] def JetKernel.add {p : Fin 2 → ℝ × ℝ} (K L : JetKernel p) : JetKernel p where
  value n a x := K.value n a x + L.value n a x
  antisymmetric n a x π := by rw [K.antisymmetric, L.antisymmetric, mul_add]
  support n a h x := by rw [K.support n a h x, L.support n a h x, add_zero]
  translate n a x z := by rw [K.translate, L.translate, add_mul]

/-- Multiplication by a scalar preserves the full algebraic carrier. -/
@[expose] def JetKernel.smul {p : Fin 2 → ℝ × ℝ} (c : ℂ) (K : JetKernel p) : JetKernel p where
  value n a x := c * K.value n a x
  antisymmetric n a x π := by rw [K.antisymmetric]; ring
  support n a h x := by rw [K.support n a h x, mul_zero]
  translate n a x z := by rw [K.translate]; ring

/-- Field normalization acts once on each output sector. -/
@[expose] noncomputable def JetKernel.normalize {p : Fin 2 → ℝ × ℝ}
    (ζ : ℂ) (K : JetKernel p) : JetKernel p where
  value n a x := ζ⁻¹ ^ (n / 2) * K.value n a x
  antisymmetric n a x π := by rw [K.antisymmetric]; ring
  support n a h x := by rw [K.support n a h x, mul_zero]
  translate n a x z := by rw [K.translate]; ring

/-- Every nonzero irrelevant sector has strictly negative engineering
dimension. This is a consequence of support, not a new assumption. -/
theorem JetKernel.IsIrrelevant.dimension {p : Fin 2 → ℝ × ℝ}
    {K : JetKernel p} (hK : K.IsIrrelevant) {n : ℕ} {a : Fin n → JetLeg}
    {x : Fin n → ℤ × ℤ} (hx : K.value n a x ≠ 0) :
    1 ≤ (n : ℝ) / 2 + jetWordOrder a - 2 := by
  have hs : 2 ≤ n ∧ Even n ∧ InfraredBalancedLabels (fun i => (a i).1) := by
    by_contra h
    exact hx (K.support n a h x)
  by_cases h2 : n = 2
  · subst n
    have hm : 2 ≤ jetWordOrder a := by
      by_contra h
      exact hx (hK.2.1 a (by omega) x)
    have : (2 : ℝ) ≤ jetWordOrder a := by exact_mod_cast hm
    norm_num
    linarith
  by_cases h4 : n = 4
  · subst n
    have hm : 1 ≤ jetWordOrder a := by
      by_contra h
      exact hx (hK.2.2 a (by omega) x)
    have : (1 : ℝ) ≤ jetWordOrder a := by exact_mod_cast hm
    norm_num
    linarith
  have hn : 6 ≤ n := by obtain ⟨k, hk⟩ := hs.2.1; omega
  have hnr : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hmr : (0 : ℝ) ≤ jetWordOrder a := Nat.cast_nonneg _
  linarith

/-- Translation changes only the phase, before any norm is introduced. -/
theorem JetKernel.norm_translate {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) (z : ℤ × ℤ) :
    ‖K.value n a (fun i => x i + z)‖ = ‖K.value n a x‖ :=
  (K.sector n a).norm_translate x z

end TiltedIsing.Impl.RG
