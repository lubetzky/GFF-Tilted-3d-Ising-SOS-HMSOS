-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusQuadraticTraceIdentity
public import TiltedIsing.Impl.RG.ReferenceUVTorusQuarticTraceProductPinned
public import TiltedIsing.Impl.RG.ReferenceUVTorusSteinerTrace
import Mathlib.Tactic

/-! # Reading the no-source coupling equation in weighted variation -/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace TiltedIsing.Impl.RG

/-- Sum the no-source fermionic weights in the given fermion frame. -/
@[expose] noncomputable def referenceUV_torusNoSourceOrderMass
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (κ : ℝ) {f : ℕ} (j : Fin f) : ℝ≥0∞ :=
  ∑ α : Fin f → Bool × Bool, ∫⁻ x, referenceUV_torusSteinerWeight L κ x
    ∂(referenceUV_torusCoefficient (r := r) L hL v (Fin.elim0 : Fin 0 → Bool) α M h n (.inl j)).variation

/-- The degree-two-in-sources trace inputs of the mass and quartic equations. -/
@[expose] noncomputable def referenceUV_torusTwoSourceFermionOrderMass
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (κ : ℝ) {f : ℕ} (j : Fin f) : ℝ≥0∞ :=
  ∑ χ : Fin 2 → Bool, ∑ α : Fin f → Bool × Bool,
    ∫⁻ x, referenceUV_torusSteinerWeight L κ x
      ∂(referenceUV_torusCoefficient (r := r) L hL v χ α M h n (.inl j)).variation

set_option backward.isDefEq.respectTransparency false in
/-- The zero-source opposite-chirality trace costs a factor of two
for the chirality multidegree, and the potential supremum. -/
theorem referenceUV_torusNoSourceTrace_sumMass_le
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖v z‖ ≤ C)
    (κ : ℝ) (hκ : 0 ≤ κ) {f : ℕ} (j : Fin f) :
    (∑ α : Fin f → Bool × Bool, ∫⁻ x, referenceUV_torusSteinerWeight L κ x
      ∂(referenceUV_torusCoefficientTrace (r := r) L hL v (Fin.elim0 : Fin 0 → Bool)
        α M h n (.inl j)).variation) ≤
      2*ENNReal.ofReal C*referenceUV_torusTwoSourceFermionOrderMass r L hL M h n v κ j := by
  classical
  let χ₀ : Fin 0 → Bool := Fin.elim0
  let χ : Fin 2 → Bool := fun i => decide (i = 0)
  let w := referenceUV_torusSteinerWeight (I := Fin f ⊕ Fin 2) L κ
  let Z (c : Fin 2 → Bool) (α : Fin f → Bool × Bool) :=
    referenceUV_torusCoefficient (r := r) L hL v c α M h n (.inl j)
  have hc : Fin.addCases (motive := fun _ => Bool) χ₀ χ = χ := by decide
  have hchoose : (2 : ℕ).choose (Finset.univ.filter fun i => χ i = true).card = 2 := by decide
  have htrace (α : Fin f → Bool × Bool) :
      referenceUV_torusCoefficientTrace (r := r) L hL v χ₀ α M h n (.inl j) =
        referenceUV_torusSourcePairTrace L v χ₀ (.inl j) ((2 : ℂ) • Z χ α) := by
    unfold referenceUV_torusCoefficientTrace referenceUV_torusCoefficientMultidegree
    rw [hc, hchoose]
    rfl
  have hterm (α : Fin f → Bool × Bool) : (∫⁻ x, referenceUV_torusSteinerWeight L κ x
      ∂(referenceUV_torusCoefficientTrace (r := r) L hL v χ₀ α M h n (.inl j)).variation) ≤
      (2*ENNReal.ofReal C) * ∫⁻ x, w x ∂(Z χ α).variation := by
    have : IsFiniteMeasure (Z χ α).variation :=
      referenceUV_torusCoefficient_finiteVariation (r := r) L hL v χ α M h n (.inl j)
    have : IsFiniteMeasure (((2 : ℂ) • Z χ α).variation) := by
      rw [VectorMeasure.variation_smul]
      infer_instance
    rw [htrace]
    have H := referenceUV_torusSourcePairTrace_steinerVariation_le
      L v hv C hC hbound χ₀ (.inl j) κ hκ ((2 : ℂ) • Z χ α)
    dsimp only at H
    have hp : (Finset.univ.filter fun i => χ₀ i = true).card = 0 := by decide
    have hn : (Finset.univ.filter fun i => χ₀ i = false).card = 0 := by decide
    simp only [hp, hn, Nat.cast_zero, zero_add, one_mul] at H
    change _ ≤ ENNReal.ofReal C * (∫⁻ x, w x ∂((2 : ℂ) • Z χ α).variation) at H
    rw [VectorMeasure.variation_smul, lintegral_smul_measure, show ‖(2 : ℂ)‖₊ = 2 from Complex.nnnorm_natCast 2] at H
    exact H.trans_eq (by
      change ENNReal.ofReal C * (2 * (∫⁻ x, w x ∂(Z χ α).variation)) = _
      ac_rfl)
  have hZ : (∑ α, ∫⁻ x, w x ∂(Z χ α).variation) ≤
      referenceUV_torusTwoSourceFermionOrderMass r L hL M h n v κ j :=
    Finset.single_le_sum (f := fun c => ∑ α, ∫⁻ x, w x ∂(Z c α).variation)
      (fun _ _ => zero_le) (Finset.mem_univ χ)
  exact (Finset.sum_le_sum fun α _ => hterm α).trans
    ((Finset.mul_sum _ _ _).ge.trans (mul_le_mul' le_rfl hZ))

/-- The actual quadratic no-source order is bounded by its
opposite-chirality trace input. -/
theorem referenceUV_torusQuadraticOrderMass_succ_le
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ)
    (h : ℤ) (n : ℕ) (hM : h+(n : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖v z‖ ≤ C)
    (κ : ℝ) (hκ : 0 ≤ κ) (j : Fin 2) :
    referenceUV_torusNoSourceOrderMass (r+1) L hL M h n v κ j ≤
      2*ENNReal.ofReal C*referenceUV_torusTwoSourceFermionOrderMass r L hL M h n v κ j := by
  let u : Finset (Fin (2*1)) := Finset.univ
  have hu : u.card = 2 := rfl
  let w := referenceUV_torusSteinerWeight (I := Fin 2 ⊕ Fin 0) L κ
  have H (α : Fin 2 → Bool × Bool) :
      let U := referenceUV_torusCoefficient (r := r+1) L hL v (Fin.elim0 : Fin 0 → Bool)
        α M h n (.inl j)
      (∫⁻ x, w x ∂U.variation) ≤ ∫⁻ x, w x
        ∂(referenceUV_torusCoefficientTrace (r := r) L hL v (Fin.elim0 : Fin 0 → Bool)
          α M h n (.inl j)).variation := by
    intro U
    have he : (↑(r+1) : ℂ) • U =
        referenceUV_torusCoefficientTrace (r := r) L hL v (Fin.elim0 : Fin 0 → Bool)
          α M h n (.inl j) :=
      referenceUV_torusQuadratic_couplingDerivative r L hL M h n hM v hv hev u hu (.inl j) α
    rw [← he, VectorMeasure.variation_smul, lintegral_smul_measure, Complex.nnnorm_natCast]
    change (∫⁻ x, w x ∂U.variation) ≤ (↑(r+1 : ℕ) : ℝ≥0∞)*(∫⁻ x, w x ∂U.variation)
    apply le_mul_of_one_le_left'
    exact_mod_cast (show 1 ≤ r+1 by omega)
  exact (Finset.sum_le_sum fun α _ => H α).trans
    (referenceUV_torusNoSourceTrace_sumMass_le r L hL M h n v hv C hC hbound κ hκ j)

end TiltedIsing.Impl.RG
