-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellArityDifferenceNorm
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellOrderSum
import Mathlib.Tactic

/-! # Positive-order summation of the torus shell cutoff difference -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG

/-- The actual cutoff difference at one nonlinear arity, summed
at all coupling and source orders. -/
theorem referenceUV_torusShellArityDifference_summedNorm_le
    (b : ℕ) (hb : 2 ≤ b) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (hh : 0 ≤ h) (hM : h ≤ M) (n n' : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (δ μ a A : ℝ) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) (ha : 0 ≤ a)
    (hreserve : a + 4 * Real.sqrt (1000 * (2 : ℝ)^h) ≤ A)
    (hμbound : ∀ ω, (∫⁻ z, referenceUV_torusShellEdgeMass L hL M h ω δ z ∂volume) ≤ ENNReal.ofReal μ)
    (γ ζ : ℝ≥0∞) (d : ℕ → ℕ → ℕ)
    (U : ∀ r q, Finset (Finset (Fin (2*d r q))))
    (hU : ∀ r q, Set.InjOn (Finset.card : Finset (Fin (2*d r q)) → ℕ)
      (↑(U r q) : Set (Finset (Fin (2*d r q)))))
    (j : ∀ r q, ∀ u : U r q, Fin u.val.card ⊕ Fin q) :
    let Γ := 1000 * (2 : ℝ)^h
    let V := fun r q => if 0 < r+q then
      ∑ u : U r q, ENNReal.ofReal (a^u.val.card) *
        (∑ χ : Fin q → Bool, ∑ α : Fin u.val.card → Bool × Bool,
          ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
            (referenceUV_torusShellArityCoefficient (r := r) L hL M (h-1) 1 n b v χ u.val α (j r q u) -
             referenceUV_torusShellArityCoefficient (r := r) L hL M (h-1) 1 n' b v χ u.val α (j r q u)).variation)
      else 0
    let N := ∑' r, ∑' q, ∑' f, γ^r * ζ^q *
      (referenceUV_torusSteinerInputMass L hL v M h n δ A r q f +
       referenceUV_torusSteinerInputMass L hL v M h n' δ A r q f)
    let D := ∑' r, ∑' q, ∑' f, γ^r * ζ^q *
      referenceUV_torusSteinerInputDifferenceMass L hL v M h n n' δ A r q f
    (b.factorial : ℝ≥0∞) * (∑' r, ∑' q, γ^r * ζ^q * V r q) ≤
      ENNReal.ofReal (((b-2).factorial : ℝ) / (4 : ℝ)^b * (μ/Γ)^(b-1)) * ((b : ℝ≥0∞) * (D * N^(b-1))) := by
  classical
  intro Γ V N D
  let R := fun r => (Fintype.piFinset (fun _ : Fin b => Finset.range (r+1))).filter (fun e => (∑ i, e i) = r)
  let Q := fun q => (Fintype.piFinset (fun _ : Fin b => Finset.range (q+1))).filter (fun e => (∑ i, e i) = q)
  let B := fun r q => 2*(r+q)
  let W (r q f : ℕ) := referenceUV_torusSteinerInputMass L hL v M h n δ A r q f +
    referenceUV_torusSteinerInputMass L hL v M h n' δ A r q f
  let D₀ := referenceUV_torusSteinerInputDifferenceMass L hL v M h n n' δ A
  let Γ₁ := ENNReal.ofReal (((b-2).factorial : ℝ) / (4 : ℝ)^b * (μ/Γ)^(b-1))
  let G (r q : ℕ) := ∑ e ∈ R r, ∑ s ∈ Q q, ∑ f : Fin b → Fin (2*B r q+1),
    referenceUV_markedAllocationProduct (fun i => W (e i) (s i) (f i).val)
      (fun i => D₀ (e i) (s i) (f i).val)
  have hi (r q : ℕ) : (b.factorial : ℝ≥0∞) * V r q ≤ Γ₁ * G r q := by
    unfold V
    split_ifs with hp
    · have : Nonempty (Fin (r+q)) := ⟨⟨0,hp⟩⟩
      exact referenceUV_torusShellArity_difference_steinerNorm_le hb L hL hL₁ M h hh hM n n' v hv
        δ μ a A hδ hμ ha hreserve hμbound (U r q) (hU r q) (j r q)
    · simp
  calc
    _ = ∑' r, ∑' q, (γ^r * ζ^q) * ((b.factorial : ℝ≥0∞) * V r q) := by
      simp_rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun _ => tsum_congr fun _ => by ac_rfl
    _ ≤ ∑' r, ∑' q, (γ^r * ζ^q) * (Γ₁ * G r q) :=
      ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun q => mul_le_mul' le_rfl (hi r q)
    _ = Γ₁ * ∑' r, ∑' q, γ^r * ζ^q * G r q := by
      simp_rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun _ => tsum_congr fun _ => by ac_rfl
    _ ≤ _ := mul_le_mul' le_rfl (referenceUV_shellArity_markedOrderSum_le b B γ ζ W D₀)

end TiltedIsing.Impl.RG
