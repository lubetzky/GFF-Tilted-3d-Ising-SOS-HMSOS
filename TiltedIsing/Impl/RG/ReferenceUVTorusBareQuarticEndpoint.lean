-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusQuarticTraceProductPinned
public import TiltedIsing.Impl.RG.ReferenceUVTorusBareSourceNorm
public import TiltedIsing.Impl.RG.ReferenceUVTorusSteinerProduct
public import TiltedIsing.Impl.RG.ReferenceUVTorusProjectionNorm
import TiltedIsing.Impl.RG.ReferenceUVTorusBareEndpoint
import Mathlib.Tactic

/-! # The bare quartic endpoint and its weighted norm -/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace TiltedIsing.Impl.RG

/-- The bare quartic at every lower band is the projected product of
the two bare densities. The order-zero trace has two vertices and no
contractions, so its connected contribution vanishes. -/
theorem referenceUV_torusCoefficient_bareQuartic_eq_product
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (hM : h+(n : ℤ) ≤ M) (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (α : Fin 4 → Bool × Bool) (j : Fin 4 ⊕ Fin 0) :
    referenceUV_torusCoefficient (r := 1) L hL v (Fin.elim0 : Fin 0 → Bool) α M h n j =
      referenceUV_torusQuarticProduct 0 L hL M h n v α j := by
  let χ₀ : Fin 0 → Bool := Fin.elim0
  let χ : Fin 2 → Bool := fun i => Fin.addCases χ₀ (fun i : Fin 2 => decide (i = 0)) i
  have h0 : referenceUV_torusCoefficient (r := 0) L hL v χ α M h n
      (referenceUV_keepSourcePair j) = 0 := by
    rw [referenceUV_torusCoefficient_allRetained_eq_emptyBand (by decide)]
    exact referenceUV_torusCoefficient_emptyBand_zero_of_two_vertices (by decide) L hL v hv χ α M h _
  have ht : referenceUV_torusCoefficientTrace (r := 0) L hL v χ₀ α M h n j = 0 := by
    unfold referenceUV_torusCoefficientTrace referenceUV_torusCoefficientMultidegree
    change referenceUV_torusSourcePairTrace L v χ₀ j
      ((_ : ℂ) • referenceUV_torusCoefficient (r := 0) L hL v χ α M h n (referenceUV_keepSourcePair j)) = 0
    rw [h0, smul_zero]
    simp [referenceUV_torusSourcePairTrace, referenceUV_traceSourcePair]
  have H := referenceUV_torusQuartic_couplingDerivative 0 L hL M h n hM v hv hev α j
  change (↑(0+1 : ℕ) : ℂ) • referenceUV_torusCoefficient (r := 1) L hL v χ₀ α M h n j =
    referenceUV_torusCoefficientTrace (r := 0) L hL v χ₀ α M h n j +
    referenceUV_torusQuarticProduct 0 L hL M h n v α j at H
  simp only [ht, zero_add, Nat.cast_one, one_smul] at H
  exact H

private theorem bareSource_pointNorm_le (C : ℝ≥0) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (κ : ℝ)
    (v : ReferenceUVSquareTorus L → ℂ) (M : ℕ) (h : ℤ) (n : ℕ)
    (hC : (∑ χ : Fin 1 → Bool, ∑ α : Fin 2 → Bool × Bool,
      ∫⁻ x, referenceUV_torusSteinerWeight L κ x
        ∂(referenceUV_torusCoefficient (r := 0) L hL v χ α M h n (Sum.inr 0)).variation) ≤ (C : ℝ≥0∞))
    (χ : Fin 1 → Bool) (α : Fin 2 → Bool × Bool) :
    (∫⁻ x, referenceUV_torusSteinerWeight L κ x
      ∂(referenceUV_torusCoefficient (r := 0) L hL v χ α M h n (Sum.inr 0)).variation) ≤ (C : ℝ≥0∞) := by
  exact (Finset.single_le_sum (f := fun β : Fin 2 → Bool × Bool =>
    ∫⁻ x, referenceUV_torusSteinerWeight L κ x
      ∂(referenceUV_torusCoefficient (r := 0) L hL v χ β M h n (Sum.inr 0)).variation)
    (fun _ _ => bot_le) (Finset.mem_univ α)).trans
    ((Finset.single_le_sum (f := fun ω : Fin 1 → Bool =>
      ∑ β : Fin 2 → Bool × Bool, ∫⁻ x, referenceUV_torusSteinerWeight L κ x
        ∂(referenceUV_torusCoefficient (r := 0) L hL v ω β M h n (Sum.inr 0)).variation)
      (fun _ _ => bot_le) (Finset.mem_univ χ)).trans hC)

set_option backward.isDefEq.respectTransparency false in
/-- There is a uniform finite color constant multiplying the one
weighted potential-edge norm in the bare quartic endpoint. -/
theorem referenceUV_torusCoefficient_bareQuartic_summedNorm_le :
    ∃ C : ℝ≥0, ∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
      (κ : ℝ) (hκ : 0 ≤ κ) (M : ℕ) (h : ℤ) (n : ℕ) (hM : h+(n : ℤ) ≤ M)
      (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
      (j : Fin 4 ⊕ Fin 0),
      (∑ α : Fin 4 → Bool × Bool, ∫⁻ x, referenceUV_torusSteinerWeight L κ x
        ∂(referenceUV_torusCoefficient (r := 1) L hL v (Fin.elim0 : Fin 0 → Bool) α M h n j).variation) ≤
        (C : ℝ≥0∞) * ∫⁻ d, referenceUV_torusProductEdgeWeight L κ d *
          ‖v (referenceUV_toSquareTorus L (-d))‖ₑ ∂(volume.restrict (Metric.closedBall 0 (L/2))) := by
  classical
  obtain ⟨C, hC⟩ := referenceUV_torusCoefficient_bareSource_summedNorm_uniform
  let F := Fintype.card (Fin 4 → Bool × Bool)
  let P := Fintype.card (Equiv.Perm (Fin 4))
  let Q := Fintype.card (Equiv.Perm (Fin 0))
  refine ⟨(F : ℝ≥0) * (P : ℝ≥0) * (Q : ℝ≥0) * (C*C), ?_⟩
  intro L _ hL κ hκ M h n hM v hv hev j
  let e := ∫⁻ d, referenceUV_torusProductEdgeWeight L κ d *
    ‖v (referenceUV_toSquareTorus L (-d))‖ₑ ∂(volume.restrict (Metric.closedBall 0 (L/2)))
  let U (ω : Bool) (α : Fin 2 → Bool × Bool) :=
    referenceUV_torusCoefficient (r := 0) L hL v (fun _ : Fin 1 => ω) α M h n (Sum.inr 0)
  let T (β : Fin 4 → Bool × Bool) (a : Fin 4 ⊕ Fin 0) :=
    referenceUV_torusSourceProductPinned (q₁ := 0) (q₂ := 0) L v a
      (U true (β ∘ Fin.castAdd 2)) (U false (β ∘ Fin.natAdd 2))
  have hT β a : (∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(T β a).variation) ≤
      ((C : ℝ≥0∞) * C) * e := by
    have hU (ω : Bool) (b : Fin 2 → Bool × Bool) :
        (∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(U ω b).variation) ≤ (C : ℝ≥0∞) :=
      bareSource_pointNorm_le C L hL κ v M h n (hC L hL κ v M h n (.inr 0)) _ _
    let b₁ : Fin 2 → Bool × Bool := β ∘ Fin.castAdd 2
    let b₂ : Fin 2 → Bool × Bool := β ∘ Fin.natAdd 2
    have : IsFiniteMeasure (U true b₁).variation :=
      referenceUV_torusCoefficient_finiteVariation (r := 0) L hL v _ _ M h n _
    have : IsFiniteMeasure (U false b₂).variation :=
      referenceUV_torusCoefficient_finiteVariation (r := 0) L hL v _ _ M h n _
    have h₁ : ∀ᵐ x ∂(U true b₁).variation, x (.inr (Fin.last 0)) = 0 :=
      referenceUV_torusCoefficient_anchor_eq_zero_ae (r := 0) L hL v hv _ _ M h n _
    have h₂ : ∀ᵐ x ∂(U false b₂).variation, x (.inr (Fin.last 0)) = 0 :=
      referenceUV_torusCoefficient_anchor_eq_zero_ae (r := 0) L hL v hv _ _ M h n _
    have H := referenceUV_torusSourceProduct_steinerVariation_le
      (f₁ := 2) (f₂ := 2) (q₁ := 0) (q₂ := 0) L κ hκ v hv a
      (U true b₁) (U false b₂) h₁ h₂
    change (∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(T β a).variation) ≤
      (∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(U true b₁).variation) *
      (∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(U false b₂).variation) * e at H
    exact H.trans (mul_le_mul' (mul_le_mul' (hU true b₁) (hU false b₂)) le_rfl)
  have hW α : referenceUV_torusCoefficient (r := 1) L hL v (Fin.elim0 : Fin 0 → Bool) α M h n j =
      referenceUV_symmetrizeCoefficient (fun _ => T) Fin.elim0 α j := by
    rw [referenceUV_torusCoefficient_bareQuartic_eq_product L hL M h n hM v hv hev]
    simp [referenceUV_torusQuarticProduct, T, U, Function.comp_def]
  simp_rw [hW]
  let u : ℝ≥0∞ := ((C : ℝ≥0∞) * C) * e
  have hp α := referenceUV_symmetrizeCoefficient_steinerVariation_le L κ (fun _ => T) Fin.elim0 α j
  have ha : ‖(((4 : ℕ).factorial : ℂ) * ((0 : ℕ).factorial : ℂ))⁻¹‖ₑ ≤ 1 := by
    have h : (((4 : ℕ).factorial : ℂ) * ((0 : ℕ).factorial : ℂ)) = 24 := by norm_num [Nat.factorial]
    rw [h, ← ofReal_norm, norm_inv, Complex.norm_ofNat, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  calc
    _ ≤ ∑ α : Fin 4 → Bool × Bool, ∑ p : Equiv.Perm (Fin 4), ∑ t : Equiv.Perm (Fin 0), u := by
      apply Finset.sum_le_sum
      intro α _
      refine (hp α).trans ?_
      calc
        _ ≤ 1 * ∑ p : Equiv.Perm (Fin 4), ∑ t : Equiv.Perm (Fin 0), u :=
          mul_le_mul' ha (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun t _ => hT _ _)
        _ = _ := one_mul _
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.coe_mul,
      ENNReal.coe_natCast, F, P, Q, u, e]; ac_rfl

end TiltedIsing.Impl.RG
