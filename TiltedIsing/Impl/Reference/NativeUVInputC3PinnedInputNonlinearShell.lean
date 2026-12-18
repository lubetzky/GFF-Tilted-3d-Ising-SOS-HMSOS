-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputShellArity
import all TiltedIsing.Impl.RG.ReferenceUVTorusNonlinearShellDifferenceNorm
import Mathlib.Tactic

/-! # The nonlinear C.3 shell with changed pinned inputs -/

public section

open MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The nonlinear part of the native shell, with the same occupied-family
range as the native lower coefficient. -/
@[expose] noncomputable def nativeUVC3PinnedInputNonlinearShell
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M h : ℕ) (K : NativeUVC3PinnedCoefficients)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool)
    (j : Fin u.card ⊕ Fin q) : VectorMeasure ((Fin u.card ⊕ Fin q) → ℝ × ℝ) ℂ :=
  ∑ k ∈ Finset.range (r+q-1),
    nativeUVC3PinnedInputShellArity (r := r) L hL M ((h : ℤ)-1) h (k+2) K χ u α j

/-- Summing over all nonlinear arities bounds the signed difference by the
incoming defect times the branching parameter and an absolute incoming cap. -/
theorem nativeUVC3PinnedInputNonlinearShell_summedNorm_le
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M h : ℕ) (hM : h ≤ M)
    (K J : NativeUVC3PinnedCoefficients)
    (hK : ∀ r q f χ β, IsFiniteMeasure (K r q f χ β).variation)
    (hJ : ∀ r q f χ β, IsFiniteMeasure (J r q f χ β).variation)
    (δ μ a A : ℝ) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) (ha : 0 ≤ a)
    (hreserve : a + 4 * Real.sqrt (1000 * (2 : ℝ)^h) ≤ A)
    (hμbound : ∀ ω, (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M+1) h ω δ z ∂volume) ≤ ENNReal.ofReal μ)
    (γ ζ : ℝ≥0∞) (d : ℕ → ℕ → ℕ)
    (U : ∀ r q, Finset (Finset (Fin (2*d r q))))
    (hU : ∀ r q, Set.InjOn (Finset.card : Finset (Fin (2*d r q)) → ℕ)
      (↑(U r q) : Set (Finset (Fin (2*d r q)))))
    (j : ∀ r q, ∀ u : U r q, Fin u.val.card ⊕ Fin q)
    (B : ℝ≥0∞) :
    let Γ := 1000 * (2 : ℝ)^h
    let eta := ENNReal.ofReal (μ/Γ)
    let S := ∑' r, ∑' q, ∑' f, γ^r * ζ^q *
      (nativeUVC3PinnedInputMass L δ A K r q f + nativeUVC3PinnedInputMass L δ A J r q f)
    let D := ∑' r, ∑' q, ∑' f, γ^r * ζ^q *
      nativeUVC3PinnedInputMass L δ A (fun r q f χ β => K r q f χ β - J r q f χ β) r q f
    eta*B ≤ 1 → S ≤ 2*B →
    (∑' r, ∑' q, γ^r * ζ^q *
      ∑ u : U r q, ENNReal.ofReal (a^u.val.card) *
        (∑ χ : Fin q → Bool, ∑ α : Fin u.val.card → Bool × Bool,
          ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
            (nativeUVC3PinnedInputNonlinearShell (r := r) L hL M h K χ u.val α (j r q u) -
              nativeUVC3PinnedInputNonlinearShell (r := r) L hL M h J χ u.val α (j r q u)).variation))
      ≤ eta*B*D := by
  classical
  intro Γ eta S D hsmall hS
  let W (k r q : ℕ) :=
    ∑ u : U r q, ENNReal.ofReal (a^u.val.card) *
      (∑ χ : Fin q → Bool, ∑ α : Fin u.val.card → Bool × Bool,
        ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
          (nativeUVC3PinnedInputShellArity (r := r) L hL M ((h : ℤ)-1) h (k+2) K χ u.val α (j r q u) -
              nativeUVC3PinnedInputShellArity (r := r) L hL M ((h : ℤ)-1) h (k+2) J χ u.val α (j r q u)).variation)
  have hΓ : 0 < Γ := by unfold Γ; positivity
  have harity (k : ℕ) : (∑' r, ∑' q, γ^r * ζ^q * W k r q) ≤
      (eta*B*D) * (1/2 : ℝ≥0∞)^(k+2) := by
    have ht := nativeUVC3PinnedInputShellArity_summedNorm_le (k+2) (by omega) L hL hL₁
      M h hM K J hK hJ δ μ a A hδ hμ ha hreserve hμbound γ ζ d U hU j
    dsimp only at ht
    have hf : ((k+2).factorial : ℝ≥0∞) ≠ 0 := by simp [Nat.factorial_ne_zero]
    calc
      _ = ((k+2).factorial : ℝ≥0∞)⁻¹ *
          (((k+2).factorial : ℝ≥0∞) * (∑' r, ∑' q, γ^r * ζ^q * W k r q)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hf (ENNReal.natCast_ne_top _), one_mul]
      _ ≤ ((k+2).factorial : ℝ≥0∞)⁻¹ *
          (ENNReal.ofReal ((k.factorial : ℝ) / (4 : ℝ)^(k+2) * (μ/Γ)^(k+1)) * (((k+2 : ℕ) : ℝ≥0∞) * (D*S^(k+1)))) :=
        mul_le_mul' le_rfl (by simpa only [W, Γ, S, D, Nat.add_sub_cancel, show k+2-1 = k+1 by omega] using ht)
      _ = ((k+2).factorial : ℝ≥0∞)⁻¹ *
          (((k.factorial : ℝ≥0∞) / (4 : ℝ≥0∞)^(k+2) * eta^(k+1)) * (((k+2 : ℕ) : ℝ≥0∞) * (D*S^(k+1)))) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (div_nonneg hμ hΓ.le),
          ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num)]
        norm_cast
      _ ≤ _ := branchingDifferenceArity_factor_le k eta B S D hsmall hS
  have hpoint (r q : ℕ) :
      (∑ u : U r q, ENNReal.ofReal (a^u.val.card) *
        (∑ χ : Fin q → Bool, ∑ α : Fin u.val.card → Bool × Bool,
          ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
            (nativeUVC3PinnedInputNonlinearShell (r := r) L hL M h K χ u.val α (j r q u) -
              nativeUVC3PinnedInputNonlinearShell (r := r) L hL M h J χ u.val α (j r q u)).variation)) ≤
        ∑' k, W k r q := by
    refine le_trans ?_ (ENNReal.sum_le_tsum (Finset.range (r+q-1)))
    unfold nativeUVC3PinnedInputNonlinearShell W
    simp only [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ u : U r q, ENNReal.ofReal (a^u.val.card) *
          ∑ χ : Fin q → Bool, ∑ α : Fin u.val.card → Bool × Bool,
            ∑ k ∈ Finset.range (r+q-1),
              ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
                (nativeUVC3PinnedInputShellArity (r := r) L hL M ((h : ℤ)-1) h (k+2) K χ u.val α (j r q u) -
            nativeUVC3PinnedInputShellArity (r := r) L hL M ((h : ℤ)-1) h (k+2) J χ u.val α (j r q u)).variation := by
        refine Finset.sum_le_sum fun u _ => mul_le_mul' le_rfl
          (Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun α _ => ?_)
        exact referenceUV_weightedVariation_finsetSum_le _ _ _
      _ = _ := by
        let F (u : U r q) (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) (k : ℕ) :=
          ENNReal.ofReal (a^u.val.card) *
            ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
              (nativeUVC3PinnedInputShellArity (r := r) L hL M ((h : ℤ)-1) h (k+2) K χ u.val α (j r q u) -
                  nativeUVC3PinnedInputShellArity (r := r) L hL M ((h : ℤ)-1) h (k+2) J χ u.val α (j r q u)).variation
        simp_rw [Finset.mul_sum]
        change (∑ u, ∑ χ, ∑ α, ∑ k ∈ Finset.range (r+q-1), F u χ α k) =
          ∑ k ∈ Finset.range (r+q-1), ∑ u, ∑ χ, ∑ α, F u χ α k
        have hs (u : U r q) (χ : Fin q → Bool) :
            (∑ α, ∑ k ∈ Finset.range (r+q-1), F u χ α k) =
              ∑ k ∈ Finset.range (r+q-1), ∑ α, F u χ α k := Finset.sum_comm
        simp_rw [hs]
        have hs' (u : U r q) :
            (∑ χ, ∑ k ∈ Finset.range (r+q-1), ∑ α, F u χ α k) =
              ∑ k ∈ Finset.range (r+q-1), ∑ χ, ∑ α, F u χ α k := Finset.sum_comm
        simp_rw [hs']
        exact Finset.sum_comm
  calc
    _ ≤ ∑' r, ∑' q, γ^r * ζ^q * ∑' k, W k r q :=
      ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun q => mul_le_mul' le_rfl (hpoint r q)
    _ = ∑' k, ∑' r, ∑' q, γ^r * ζ^q * W k r q := by
      simp_rw [← ENNReal.tsum_mul_left]
      calc
        _ = ∑' r, ∑' k, ∑' q, γ^r * ζ^q * W k r q :=
          tsum_congr fun r => ENNReal.tsum_comm
        _ = _ := ENNReal.tsum_comm
    _ ≤ ∑' k : ℕ, (eta*B*D) * (1/2 : ℝ≥0∞)^(k+2) := ENNReal.tsum_le_tsum harity
    _ ≤ _ := by
      simp_rw [pow_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
      norm_num
      have half : (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 2 = (2 : ℝ≥0∞)⁻¹ := by
        rw [pow_two, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      exact mul_le_of_le_one_right' (by rw [half]; exact ENNReal.inv_le_one.mpr (by norm_num))

end TiltedIsing.Impl.Reference
