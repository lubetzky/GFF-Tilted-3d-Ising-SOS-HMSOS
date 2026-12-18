-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelNormSummability
public import TiltedIsing.Impl.RG.JetKernelTrimAssembly
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-!
# Degree and spatial-range truncations on unpinned jet kernels

The proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. Truncation is a symmetric
translation-invariant coefficient restriction. This module concerns
convergence in the actual kernel norm, before propagation by the flow.
-/

public section
open Classical Filter
open scoped BigOperators ENNReal Topology
namespace TiltedIsing.Impl.RG

/-- Occurrence permutations preserve the full diameter. -/
theorem jetPositionDiameter_permute {n : ℕ} (x : Fin n → ℤ × ℤ)
    (π : Equiv.Perm (Fin n)) : jetPositionDiameter (x ∘ π) = jetPositionDiameter x := by
  apply le_antisymm (jetPositionDiameter_comap_le x π)
  simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using
    jetPositionDiameter_comap_le (x ∘ π) π.symm

/-- Joint degree and range truncation; positions remain unpinned. -/
@[expose] noncomputable def JetKernel.truncate {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (N : ℕ) : JetKernel p where
  value n a x := if n ≤ N ∧ (jetPositionDiameter x : ℝ) ≤ N then K.value n a x else 0
  antisymmetric n a x π := by
    simp only [jetPositionDiameter_permute]
    split_ifs <;> simp [K.antisymmetric]
  support n a h x := by split_ifs <;> simp [K.support n a h x]
  translate n a x z := by
    simp only [jetPositionDiameter_translate]
    split_ifs <;> simp [K.translate]

/-- The discarded tail is a genuine kernel with the complementary
coefficient support, including all exterior signs and Fermi phases. -/
@[expose] noncomputable def JetKernel.truncationTail {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (N : ℕ) : JetKernel p where
  value n a x := if n ≤ N ∧ (jetPositionDiameter x : ℝ) ≤ N then 0 else K.value n a x
  antisymmetric n a x π := by
    simp only [jetPositionDiameter_permute]
    split_ifs <;> simp [K.antisymmetric]
  support n a h x := by split_ifs <;> simp [K.support n a h x]
  translate n a x z := by
    simp only [jetPositionDiameter_translate]
    split_ifs <;> simp [K.translate]

/-- The original kernel is exactly its truncation plus its tail. -/
theorem JetKernel.truncate_add_tail {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (N : ℕ) :
    (K.truncate N).add (K.truncationTail N) = K := by
  apply JetKernel.ext_value
  funext n a x
  change (if _ then _ else _) + (if _ then _ else _) = _
  split_ifs <;> simp

/-- A single weighted coefficient of the pinned norm, with the full
engineering, jet, degree and factorial factors. -/
@[expose] noncomputable def JetKernel.coefficientNormMass {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ ρ s : ℝ)
    (j : Σ n : ℕ, (Fin (n + 2) → JetLeg) × RGAnchoredPositionTuple (n + 1)) : ENNReal :=
  ENNReal.ofReal (ρ ^ (j.1 + 2) * s ^ ((j.1 + 2 : ℝ) / 2 - 2)) *
    (Nat.factorial (j.1 + 2) : ENNReal)⁻¹ *
    ENNReal.ofReal (‖K.value (j.1 + 2) j.2.1 j.2.2.val‖ *
      (s ^ jetWordOrder j.2.1 * jetPositionWeight κ s j.2.2.val))

/-- The norm is the sum of its actual weighted coefficient masses. -/
theorem JetKernel.normAt_eq_coefficientMass {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ ρ s : ℝ) :
    K.normAt κ ρ s = ∑' j, K.coefficientNormMass κ ρ s j := by
  unfold normAt
  rw [ENNReal.tsum_sigma']
  apply tsum_congr
  intro n
  rw [ENNReal.tsum_prod']
  rw [degreeNorm, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro a
  rw [K.sectorNorm_eq_at κ s (n + 1) a 0,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro z
  simp only [add_zero, coefficientNormMass, mul_assoc]

/-- Truncation tail mass is bounded coefficient by coefficient, with
constant one. -/
theorem JetKernel.tail_coefficientMass_le {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (N : ℕ) (κ ρ s : ℝ) (j) :
    (K.truncationTail N).coefficientNormMass κ ρ s j ≤ K.coefficientNormMass κ ρ s j := by
  simp only [coefficientNormMass, truncationTail]
  split_ifs <;> simp

/-- Degree and range truncations converge in the full weighted norm
of every finite-norm kernel. No finite range assumption is used. -/
theorem JetKernel.FiniteAt.truncationTail_tendsto_zero {p : Fin 2 → ℝ × ℝ}
    {K : JetKernel p} {κ ρ s : ℝ} (hK : K.FiniteAt κ ρ s) :
    Tendsto (fun N : ℕ => (K.truncationTail N).normAt κ ρ s) atTop (𝓝 0) := by
  let J := Σ n : ℕ, (Fin (n + 2) → JetLeg) × RGAnchoredPositionTuple (n + 1)
  let b : J → ENNReal := K.coefficientNormMass κ ρ s
  have hb : (∑' j, b j) ≠ ⊤ := by
    rw [← K.normAt_eq_coefficientMass κ ρ s]
    exact ne_of_lt hK
  let f : ℕ → J → ENNReal := fun N => (K.truncationTail N).coefficientNormMass κ ρ s
  have hfb (N : ℕ) (j : J) : f N j ≤ b j := K.tail_coefficientMass_le N κ ρ s j
  have hbn (j : J) : b j ≠ ⊤ := ENNReal.ne_top_of_tsum_ne_top hb j
  have hfn (N : ℕ) (j : J) : f N j ≠ ⊤ := ne_top_of_le_ne_top (hbn j) (hfb N j)
  have hft (N : ℕ) : (∑' j, f N j) ≠ ⊤ :=
    ne_top_of_le_ne_top hb (ENNReal.tsum_le_tsum (hfb N))
  have ht (j : J) : Tendsto (fun N => (f N j).toReal) atTop (𝓝 0) := by
    have he : ∀ᶠ N : ℕ in atTop, (f N j).toReal = 0 := by
      filter_upwards [eventually_ge_atTop (max (j.1 + 2)
        (Nat.ceil (jetPositionDiameter j.2.2.val : ℝ)))] with N hN
      have hd : (jetPositionDiameter j.2.2.val : ℝ) ≤ N :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
      simp [f, coefficientNormMass, truncationTail, (le_max_left _ _).trans hN, hd]
    exact tendsto_const_nhds.congr' (he.mono (fun _ h => h.symm))
  have hh := tendsto_tsum_of_dominated_convergence (ENNReal.summable_toReal hb) ht
    (Filter.Eventually.of_forall (fun N j => by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono (hbn j) (hfb N j)))
  simp only [tsum_zero] at hh
  have he (N : ℕ) : (K.truncationTail N).normAt κ ρ s = ENNReal.ofReal (∑' j, (f N j).toReal) := by
    rw [(K.truncationTail N).normAt_eq_coefficientMass κ ρ s]
    rw [← ENNReal.tsum_toReal_eq (fun j => hfn N j), ENNReal.ofReal_toReal (hft N)]
  simp_rw [he]
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hh

end TiltedIsing.Impl.RG
