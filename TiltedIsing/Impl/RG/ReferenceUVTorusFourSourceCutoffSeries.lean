-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarIncrementReadout
public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarDifferenceSeries
public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarOrderRecurrence
import TiltedIsing.Impl.RG.ReferenceUVTorusBareEndpoint
import TiltedIsing.Impl.RG.ReferenceUVTorusCarryNorm
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-! # Cutoff memory in the actual four-source trace input -/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace TiltedIsing.Impl.RG

/-- The signed four-source cutoff difference before the labeled trace. -/
@[expose] noncomputable def referenceUV_torusFourSourceDifferenceOrderMass
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ)
    (n p : ℕ) (v : ReferenceUVSquareTorus L → ℂ) (κ : ℝ) : ℝ≥0∞ :=
  ∑ χ : Fin 4 → Bool, ∫⁻ x, referenceUV_torusSteinerWeight L κ x
    ∂(referenceUV_torusCoefficient (r := r) L hL v χ (Fin.elim0 : Fin 0 → Bool × Bool) M h n (.inr 1) -
      referenceUV_torusCoefficient (r := r) L hL v χ (Fin.elim0 : Fin 0 → Bool × Bool) M h p (.inr 1)).variation

/-- The labeled trace input uses a subset of the four-source moments
up to the finite multidegree and chirality factors. -/
theorem referenceUV_torusScalarTraceDifferenceOrderMass_le
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ)
    (n p : ℕ) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (κ : ℝ) :
    referenceUV_torusScalarTraceDifferenceOrderMass r L hL M h n p v κ ≤
      64 * referenceUV_torusFourSourceDifferenceOrderMass r L hL M h n p v κ := by
  classical
  let α : Fin 0 → Bool × Bool := Fin.elim0
  let j : Fin 0 ⊕ Fin 2 := .inr 1
  let a : Fin 0 ⊕ Fin 4 := .inr 1
  let D := referenceUV_torusFourSourceDifferenceOrderMass r L hL M h n p v κ
  let W (χ : Fin 4 → Bool) (i : ℕ) (a : Fin 0 ⊕ Fin 4) :=
    referenceUV_torusCoefficient (r := r) L hL v χ α M h i a
  let m (S : VectorMeasure ((Fin 0 ⊕ Fin 4) → ℝ × ℝ) ℂ) :=
    ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂S.variation
  unfold referenceUV_torusScalarTraceDifferenceOrderMass
  calc
    _ ≤ ∑ _χ : Fin 2 → Bool, 16*D := by
      refine Finset.sum_le_sum fun χ _ => ?_
      let χ' : Fin 4 → Bool := fun i => Fin.addCases χ (fun u : Fin 2 => decide (u = 0)) i
      let b := (4 : ℕ).choose (Finset.univ.filter fun i => χ' i = true).card
      let j' := referenceUV_keepSourcePair j
      change m ((b : ℂ) • W χ' n j'-(b : ℂ) • W χ' p j') ≤ _
      rw [← smul_sub]
      have hmul : m ((b : ℂ) • (W χ' n j'-W χ' p j')) = (b : ℝ≥0∞)*m (W χ' n j'-W χ' p j') := by
        unfold m
        rw [VectorMeasure.variation_smul, lintegral_smul_measure, Complex.nnnorm_natCast]
        rfl
      rw [hmul]
      haveI : Nonempty (Fin (r+4)) := ⟨⟨0, by omega⟩⟩
      have hframe := referenceUV_torusCoefficientDifference_steinerMass_reanchor (r := r)
        L hL v hv χ' α M h n p κ j' a
      change m (W χ' n j'-W χ' p j') = m (W χ' n a-W χ' p a) at hframe
      rw [hframe]
      refine mul_le_mul' (by exact_mod_cast (show b ≤ 16 from Nat.choose_le_two_pow _ _)) ?_
      exact Finset.single_le_sum (f := fun c => m (W c n a-W c p a)) (fun _ _ => zero_le) (Finset.mem_univ χ')
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul, Nat.reducePow, Nat.cast_ofNat, D]
      rw [← mul_assoc]
      norm_num

/-- Telescope the four-source cutoff differences over the common
scales, with the upper-cutoff tail supplied at the matching scale. -/
theorem referenceUV_torusFourSourceDifferenceSeries_le_of_shellHistory
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (lo hi : ℤ) (p : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (κ ρ : ℝ) (hρ : 0 < ρ)
    (γ B : ℝ≥0∞) (Δ : ℤ → ℝ≥0∞)
    (hbase : (∑' r, γ^r*referenceUV_torusFourSourceOrderMass r L hL M hi p v κ) ≤
      referenceUV_uvNormScale hi*B)
    (hstep : ∀ k : ℤ, ∀ m : ℕ, lo < k → k+(m : ℤ) = hi →
      referenceUV_uvScalarMass L κ γ (referenceUV_sourceFugacity ρ k) k (fun r (χ : Fin 4 → Bool) α =>
        (referenceUV_torusCoefficient (r := r) L hL v χ α M (k-1) (1+(m+p)) (.inr 1) -
          referenceUV_torusCoefficient (r := r) L hL v χ α M k (m+p) (.inr 1)) -
        (referenceUV_torusCoefficient (r := r) L hL v χ α M (k-1) (1+m) (.inr 1) -
          referenceUV_torusCoefficient (r := r) L hL v χ α M k m (.inr 1))) ≤ Δ k) :
    ∀ (n : ℕ) (h : ℤ), lo ≤ h → h+(n : ℤ) = hi →
      (∑' r, γ^r*referenceUV_torusFourSourceDifferenceOrderMass r L hL M h (n+p) n v κ) ≤
        referenceUV_uvNormScale hi*B +
        ENNReal.ofReal (ρ⁻¹^4)*∑ k ∈ Finset.range n,
          referenceUV_uvNormScale (h+(k : ℤ)+1)*Δ (h+(k : ℤ)+1) := by
  classical
  let α : Fin 0 → Bool × Bool := Fin.elim0
  let a : Fin 0 ⊕ Fin 4 := .inr 1
  let w := referenceUV_torusSteinerWeight (I := Fin 0 ⊕ Fin 4) L κ
  let W (h : ℤ) (n r : ℕ) (χ : Fin 4 → Bool) := referenceUV_torusCoefficient (r := r) L hL v χ α M h n a
  let m (S : VectorMeasure ((Fin 0 ⊕ Fin 4) → ℝ × ℝ) ℂ) := ∫⁻ x, w x ∂S.variation
  let D (h : ℤ) (n : ℕ) := ∑' r, γ^r*∑ χ, m (W h (n+p) r χ-W h n r χ)
  let b := ENNReal.ofReal (ρ⁻¹^4)
  have hMass (U V : VectorMeasure ((Fin 0 ⊕ Fin 4) → ℝ × ℝ) ℂ) :
      m (U+V) ≤ m U+m V :=
    (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans_eq (lintegral_add_measure _ _ _)
  change ∀ (n : ℕ) (h : ℤ), lo ≤ h → h+(n : ℤ) = hi → D h n ≤ _
  intro n
  induction n with
  | zero =>
    intro h _ he
    have hh : h = hi := by simpa using he
    subst h
    have hz (r : ℕ) (χ : Fin 4 → Bool) : W hi 0 r χ = 0 :=
      referenceUV_torusCoefficient_emptyBand_zero_of_two_vertices (by omega) L hL v hv χ α M hi a
    simpa only [D, m, W, w, a, α, referenceUV_torusFourSourceOrderMass, Nat.zero_add, hz, sub_zero, Finset.range_zero, Finset.sum_empty,
      mul_zero, add_zero] using hbase
  | succ n ih =>
    intro h hh hn
    let k := h+1
    have he : k+(n : ℤ) = hi := by dsimp [k]; omega
    let Z (r : ℕ) (χ : Fin 4 → Bool) :=
      (W h (n+1+p) r χ-W k (n+p) r χ)-(W h (n+1) r χ-W k n r χ)
    have hz : (∑' r, γ^r*∑ χ, m (Z r χ)) ≤ b*(referenceUV_uvNormScale k*Δ k) := by
      have H := referenceUV_uvScalarSeries_le_of_normalizedMass L κ γ k ρ hρ (Δ k) _
        (hstep k n (by dsimp [k]; omega) he)
      have hh' : k-1 = h := by dsimp [k]; omega
      rw [hh', show 1+(n+p) = n+1+p by omega, show 1+n = n+1 by omega] at H
      simp only [Fintype.sum_unique] at H
      have hpow : (2 : ℝ)^((2-((4:ℕ):ℤ))*k) = (2 : ℝ)^(-2*k) := by norm_num
      rw [hpow, ENNReal.ofReal_mul (by positivity), mul_assoc] at H
      exact H
    have hsplit : D h (n+1) ≤ (∑' r, γ^r*∑ χ, m (Z r χ)) + D k n := by
      unfold D
      rw [← ENNReal.tsum_add]
      apply ENNReal.tsum_le_tsum
      intro r
      rw [← mul_add, ← Finset.sum_add_distrib]
      apply mul_le_mul' le_rfl
      refine Finset.sum_le_sum fun χ _ => ?_
      have hh' : W h (n+1+p) r χ-W h (n+1) r χ =
          Z r χ+(W k (n+p) r χ-W k n r χ) := by unfold Z; abel
      rw [hh']
      exact hMass _ _
    refine (hsplit.trans (add_le_add hz (ih k (by dsimp [k]; omega) he))).trans_eq ?_
    rw [Finset.sum_range_succ', mul_add, Nat.cast_zero, add_zero]
    have hh' (j : ℕ) : h+((j+1 : ℕ) : ℤ)+1 = k+(j : ℤ)+1 := by dsimp [k]; omega
    simp only [hh']
    dsimp only [b, k]
    ac_rfl

end TiltedIsing.Impl.RG
