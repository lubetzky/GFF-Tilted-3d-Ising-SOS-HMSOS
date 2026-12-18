-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledSignedQuadratic
import Mathlib.Tactic

/-! # The quadratic defect with both outgoing colour orders -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- A quadratic retained selection has zero readout when its two
external slots have the same colour. -/
theorem witnessEndpoint_sampledOrderedPair_eq_zero_of_sameColor
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (p₀ p₁ : FiniteVolumeBBFGrid Γ)
    (l : Fin 2 → JetLeg × Q[Γ])
    (h : (l 0).1.1.val % 2 = 0 ↔ (l 1).1.1.val % 2 = 0) :
    witnessEndpointSampledOrderedPair Γ τ p₀ p₁ l = 0 := by
  unfold witnessEndpointSampledOrderedPair
  by_cases h₀ : (l 0).1.1.val % 2 = 0
  · simp [h₀, h.mp h₀]
  · simp [h₀, mt h.mpr h₀]

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. In a mixed-colour selection, the signed pairing
of the two probes is the black-then-white Fourier product with the
sign of that permutation of the original retained slots. -/
theorem witnessEndpoint_sampledOrderedPair_eq_of_colors
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (p₀ p₁ : FiniteVolumeBBFGrid Γ)
    (l : Fin 2 → JetLeg × Q[Γ]) (order : Equiv.Perm (Fin 2))
    (hb : (l (order 0)).1.1.val % 2 = 0) (hw : (l (order 1)).1.1.val % 2 ≠ 0) :
    witnessEndpointSampledOrderedPair Γ τ p₀ p₁ l =
      (if order 0 = 0 then 1 else -1) *
        (finiteVolumeBBFGridBlack Γ τ (finiteVolumeBBFSiteLeg Γ (l (order 0))) p₀ *
          finiteVolumeBBFGridWhite Γ τ (finiteVolumeBBFSiteLeg Γ (l (order 1))) p₁) := by
  unfold witnessEndpointSampledOrderedPair
  have hne : order 0 ≠ order 1 := order.injective.ne (by decide)
  have hcases (i : Fin 2) : i = 0 ∨ i = 1 := by
    have hi := i.isLt
    rcases (show i.val = 0 ∨ i.val = 1 by omega) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  rcases hcases (order 0) with h₀ | h₀ <;>
    rcases hcases (order 1) with h₁ | h₁ <;>
    simp_all

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. At fixed ordered occurrences the signed
quadratic summand and its anchor-local comparison differ by the
same physical defect used in the shell estimate. Here the two
coordinate assignments have identical field labels. The coefficient
is the original product of marked and ordinary word coefficients,
and the rephasing uses only the character of the chosen shifts. -/
theorem witnessEndpoint_sampledSignedQuadraticDefect_norm
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (p₀ p₁ : FiniteVolumeBBFGrid Γ)
    {r q : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + 2))
    (M M₀ : Matrix (Fin q) (Fin q) ℂ)
    (l l₀ : Fin 2 → JetLeg × Q[Γ]) (hl : ∀ i, (l i).1 = (l₀ i).1)
    (order : Equiv.Perm (Fin 2))
    (hb : (l (order 0)).1.1.val % 2 = 0) (hw : (l (order 1)).1.1.val % 2 ≠ 0)
    (coef t : ℂ) (u v : Fin q → ℂ) (z₀ z₁ : ℂ) :
    let phase := ((∏ i, u i) * ∏ i, v i) * (z₀ * z₁)
    let E (l : Fin 2 → JetLeg × Q[Γ]) :=
      finiteVolumeBBFGridBlack Γ τ (finiteVolumeBBFSiteLeg Γ (l (order 0))) p₀ *
        finiteVolumeBBFGridWhite Γ τ (finiteVolumeBBFSiteLeg Γ (l (order 1))) p₁
    let pair := witnessEndpointSampledOrderedPair Γ τ p₀ p₁
    ‖coef * (t ^ 2 * (renormalizedVertexCumulant a M * pair l)) -
        coef * (t ^ 2 * (phase⁻¹ * (renormalizedVertexCumulant a M₀ * pair l₀)))‖ =
      ‖t‖ ^ 2 * ‖coef * (E l * renormalizedVertexCumulant a M -
        phase⁻¹ * (E l₀ * renormalizedVertexCumulant a M₀))‖ := by
  intro phase E pair
  have hb₀ : (l₀ (order 0)).1.1.val % 2 = 0 := by rwa [← hl]
  have hw₀ : (l₀ (order 1)).1.1.val % 2 ≠ 0 := by rwa [← hl]
  let sign : ℂ := if order 0 = 0 then 1 else -1
  have hsign : ‖sign‖ = 1 := by unfold sign; split_ifs <;> simp
  rw [show pair l = sign * E l from
        witnessEndpoint_sampledOrderedPair_eq_of_colors Γ τ p₀ p₁ l order hb hw,
      show pair l₀ = sign * E l₀ from
        witnessEndpoint_sampledOrderedPair_eq_of_colors Γ τ p₀ p₁ l₀ order hb₀ hw₀]
  rw [show coef * (t ^ 2 * (renormalizedVertexCumulant a M * (sign * E l))) -
        coef * (t ^ 2 * (phase⁻¹ * (renormalizedVertexCumulant a M₀ * (sign * E l₀)))) =
      (t ^ 2 * sign) * (coef * (E l * renormalizedVertexCumulant a M -
        phase⁻¹ * (E l₀ * renormalizedVertexCumulant a M₀))) by ring]
  simp only [norm_mul, norm_pow, hsign, mul_one]

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The inverse black and direct white gauges
multiply over the complete input occurrences. Splitting into fast
and retained slots preserves that product for either outgoing order. -/
theorem witnessEndpoint_sampledQuadraticPhase_eq_slotProduct
    {q : ℕ} (label : Fin (q + q + 2) → JetLeg) (order : Equiv.Perm (Fin 2))
    (u v : Fin (q + q + 2) → ℂ) :
    let b (i : Fin q) := Fin.castAdd 2 (Fin.castAdd q i)
    let w (i : Fin q) := Fin.castAdd 2 (Fin.natAdd q i)
    let e (i : Fin 2) := Fin.natAdd (q + q) (order i)
    (∀ i, (label (b i)).1.val % 2 = 0) →
    (∀ i, (label (w i)).1.val % 2 = 1) →
    (label (e 0)).1.val % 2 = 0 →
    (label (e 1)).1.val % 2 ≠ 0 →
    (∏ k, if (label k).1.val % 2 = 0 then u k else v k) =
      ((∏ i, u (b i)) * ∏ i, v (w i)) * (u (e 0) * v (e 1)) := by
  intro b w e hb hw hbe hwe
  let G (k : Fin (q + q + 2)) := if (label k).1.val % 2 = 0 then u k else v k
  change (∏ k, G k) = _
  rw [Fin.prod_univ_add, Fin.prod_univ_add]
  have hb' (i : Fin q) : G (b i) = u (b i) := ite_eq_left (hb i)
  have hw' (i : Fin q) : G (w i) = v (w i) := by
    have h := hw i
    exact ite_eq_right (by omega)
  change ((∏ i, G (b i)) * ∏ i, G (w i)) * (∏ i : Fin 2, G (Fin.natAdd (q + q) i)) = _
  simp only [hb', hw']
  rw [← Equiv.prod_comp order (fun i : Fin 2 => G (Fin.natAdd (q + q) i)), Fin.prod_univ_two]
  change _ * (G (e 0) * G (e 1)) = _
  rw [show G (e 0) = u (e 0) from ite_eq_left hbe, show G (e 1) = v (e 1) from ite_eq_right hwe]

end TiltedIsing.Impl.Transfer
