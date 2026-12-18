-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusNoSourceTraceMass
import Mathlib.Tactic

/-! # Extracting the no-source trace difference -/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace TiltedIsing.Impl.RG

/-- The actual no-source difference in a fixed fermion frame. -/
@[expose] noncomputable def referenceUV_torusNoSourceDifferenceOrderMass
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n p : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (κ : ℝ) {f : ℕ} (j : Fin f) : ℝ≥0∞ :=
  ∑ α : Fin f → Bool × Bool, ∫⁻ x, referenceUV_torusSteinerWeight L κ x
    ∂(referenceUV_torusCoefficient (r := r) L hL v (Fin.elim0 : Fin 0 → Bool) α M h n (.inl j) -
      referenceUV_torusCoefficient (r := r) L hL v (Fin.elim0 : Fin 0 → Bool) α M h p (.inl j)).variation

/-- The signed degree-two-in-sources cutoff comparison before the trace. -/
@[expose] noncomputable def referenceUV_torusTwoSourceFermionDifferenceOrderMass
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n p : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (κ : ℝ) {f : ℕ} (j : Fin f) : ℝ≥0∞ :=
  ∑ χ : Fin 2 → Bool, ∑ α : Fin f → Bool × Bool,
    ∫⁻ x, referenceUV_torusSteinerWeight L κ x
      ∂(referenceUV_torusCoefficient (r := r) L hL v χ α M h n (.inl j) -
        referenceUV_torusCoefficient (r := r) L hL v χ α M h p (.inl j)).variation

private theorem noSourceTrace_difference_eq
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n p : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    {f : ℕ} (j : Fin f) (α : Fin f → Bool × Bool) :
    let χ₀ : Fin 0 → Bool := Fin.elim0
    let χ : Fin 2 → Bool := fun i => decide (i = 0)
    let W (n : ℕ) := referenceUV_torusCoefficient (r := r) L hL v χ α M h n (.inl j)
    referenceUV_torusCoefficientTrace (r := r) L hL v χ₀ α M h n (.inl j) -
      referenceUV_torusCoefficientTrace (r := r) L hL v χ₀ α M h p (.inl j) =
      referenceUV_torusSourcePairTrace L v χ₀ (.inl j) ((2 : ℂ) • (W n-W p)) := by
  intro χ₀ χ W
  have hc : Fin.addCases (motive := fun _ => Bool) χ₀ χ = χ := by decide
  have hchoose : (2 : ℕ).choose (Finset.univ.filter fun i => χ i = true).card = 2 := by decide
  have ht (n : ℕ) : referenceUV_torusCoefficientTrace (r := r) L hL v χ₀ α M h n (.inl j) =
      referenceUV_torusSourcePairTrace L v χ₀ (.inl j) ((2 : ℂ) • W n) := by
    unfold referenceUV_torusCoefficientTrace referenceUV_torusCoefficientMultidegree
    rw [hc,hchoose]
    rfl
  have hf (n : ℕ) : IsFiniteMeasure (((2 : ℂ) • W n).variation) := by
    rw [VectorMeasure.variation_smul]
    have := referenceUV_torusCoefficient_finiteVariation (r := r) L hL v χ α M h n (.inl j)
    infer_instance
  have := hf n
  have := hf p
  rw [ht, ht, smul_sub, referenceUV_torusSourcePairTrace_sub L v hv]

/-- The weighted trace comparison, summed over all fermion labels. -/
theorem referenceUV_torusNoSourceTrace_difference_sumMass_le
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n p : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖v z‖ ≤ C)
    (κ : ℝ) (hκ : 0 ≤ κ) {f : ℕ} (j : Fin f) :
    (∑ α : Fin f → Bool × Bool, ∫⁻ x, referenceUV_torusSteinerWeight L κ x
      ∂(referenceUV_torusCoefficientTrace (r := r) L hL v (Fin.elim0 : Fin 0 → Bool) α M h n (.inl j) -
        referenceUV_torusCoefficientTrace (r := r) L hL v (Fin.elim0 : Fin 0 → Bool) α M h p (.inl j)).variation) ≤
      2*ENNReal.ofReal C*referenceUV_torusTwoSourceFermionDifferenceOrderMass r L hL M h n p v κ j := by
  classical
  let χ₀ : Fin 0 → Bool := Fin.elim0
  let χ : Fin 2 → Bool := fun i => decide (i = 0)
  let W (c : Fin 2 → Bool) (α : Fin f → Bool × Bool) (i : ℕ) :=
    referenceUV_torusCoefficient (r := r) L hL v c α M h i (.inl j)
  let m (Q : VectorMeasure ((Fin f ⊕ Fin 2) → ℝ × ℝ) ℂ) :=
    ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂Q.variation
  have H (α : Fin f → Bool × Bool) :
      (∫⁻ x, referenceUV_torusSteinerWeight L κ x
        ∂(referenceUV_torusCoefficientTrace (r := r) L hL v χ₀ α M h n (.inl j) -
          referenceUV_torusCoefficientTrace (r := r) L hL v χ₀ α M h p (.inl j)).variation) ≤
        (2*ENNReal.ofReal C)*m (W χ α n-W χ α p) := by
    have := referenceUV_torusCoefficient_finiteVariation (r := r) L hL v χ α M h n (.inl j)
    have := referenceUV_torusCoefficient_finiteVariation (r := r) L hL v χ α M h p (.inl j)
    have : IsFiniteMeasure (W χ α n-W χ α p).variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
    have : IsFiniteMeasure (((2 : ℂ) • (W χ α n-W χ α p)).variation) := by
      rw [VectorMeasure.variation_smul]
      infer_instance
    have ht := noSourceTrace_difference_eq r L hL M h n p v hv j α
    dsimp only at ht
    rw [ht]
    have H := referenceUV_torusSourcePairTrace_steinerVariation_le L v hv C hC hbound χ₀
      (.inl j) κ hκ ((2 : ℂ) • (W χ α n-W χ α p))
    dsimp only at H
    have hpos : (Finset.univ.filter fun i => χ₀ i = true).card = 0 := by decide
    have hneg : (Finset.univ.filter fun i => χ₀ i = false).card = 0 := by decide
    simp only [hpos, hneg, Nat.cast_zero, zero_add, one_mul, VectorMeasure.variation_smul,
      lintegral_smul_measure, show ‖(2 : ℂ)‖₊ = 2 from Complex.nnnorm_natCast 2] at H
    exact H.trans_eq (by change ENNReal.ofReal C * (2*m (W χ α n-W χ α p)) = _; ac_rfl)
  have hsubset : (∑ α, m (W χ α n-W χ α p)) ≤
      referenceUV_torusTwoSourceFermionDifferenceOrderMass r L hL M h n p v κ j :=
    Finset.single_le_sum (f := fun c => ∑ α, m (W c α n-W c α p)) (fun _ _ => zero_le)
      (Finset.mem_univ χ)
  exact (Finset.sum_le_sum fun α _ => H α).trans
    ((Finset.mul_sum _ _ _).ge.trans (mul_le_mul' le_rfl hsubset))

end TiltedIsing.Impl.RG
