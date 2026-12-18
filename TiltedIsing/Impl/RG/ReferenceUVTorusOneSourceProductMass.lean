-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusMixedSourceNorm
import TiltedIsing.Impl.RG.ReferenceUVTorusProjectionNorm
public import TiltedIsing.Impl.RG.ReferenceUVTorusSourceSplitPinning
import Mathlib.Tactic

/-! # Weighted one-source product in the actual coefficient family -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- Sum the weighted one-source quadratic mass over labeled words
in its marked source frame. -/
@[expose] noncomputable def referenceUV_torusOneSourceOrderMass
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (κ : ℝ) : ℝ≥0∞ :=
  ∑ χ : Fin 1 → Bool, ∑ α : Fin 2 → Bool × Bool,
    ∫⁻ x, referenceUV_torusSteinerWeight L κ x
      ∂(referenceUV_torusCoefficient (r := r) L hL v χ α M h n (.inr 0)).variation

private theorem project_mixedProduct_mass_le
    (L : ℝ) [Fact (0 < L)] (κ : ℝ)
    (W : (Fin 1 → Bool) → (Fin 2 → Bool × Bool) → (Fin 2 ⊕ Fin 1) →
      VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (E : ℝ≥0∞)
    (hW : ∀ χ α j, (∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(W χ α (.inl j)).variation) ≤ E)
    (χ : Fin 1 → Bool) (α : Fin 2 → Bool × Bool) (j : Fin 2) :
    (∫⁻ x, referenceUV_torusSteinerWeight L κ x
      ∂(referenceUV_symmetrizeCoefficient W χ α (.inl j)).variation) ≤ E := by
  refine (referenceUV_symmetrizeCoefficient_steinerVariation_le L κ W χ α (.inl j)).trans ?_
  calc
    _ ≤ ‖((Nat.factorial 2 : ℂ)*(Nat.factorial 1 : ℂ))⁻¹‖ₑ *
        ∑ _ : Equiv.Perm (Fin 2), ∑ _ : Equiv.Perm (Fin 1), E :=
      mul_le_mul' le_rfl (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun t _ =>
        hW (χ ∘ t.symm) (α ∘ p.symm) (p j))
    _ = E := by
      have hc : ‖(2 : ℂ)‖ₑ = 2 := by rw [← ofReal_norm, Complex.norm_two]; norm_num
      simp only [Nat.factorial_two, Nat.factorial_one, Nat.cast_ofNat, Nat.cast_one, mul_one]
      rw [enorm_inv (by norm_num), hc]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        Nat.factorial_two, Nat.factorial_one, one_nsmul, nsmul_eq_mul, Nat.cast_ofNat, Nat.cast_one, one_mul, mul_one]
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

set_option backward.isDefEq.respectTransparency false in
/-- The two ordered terms in the one-source derivative identity have the same cutoff-independent
bound after signed projection. In the left term the fermion order is
reindexed by the involution (k \mapsto r-k). -/
theorem referenceUV_torusOneSourceProduct_mass_le
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (χ : Fin 1 → Bool) (α : Fin 2 → Bool × Bool) (j : Fin 2) :
    let w := referenceUV_torusSteinerWeight (I := Fin 2 ⊕ Fin 1) L κ
    let t (k : ℕ) := referenceUV_torusOneSourceOrderMass k L hL M h n v κ
    let y (k : ℕ) := referenceUV_torusSmoothedScalarOrderMass k L hL M h n v hv κ
    let P := referenceUV_torusPinnedSourceSplitProduct (f₁ := 2) (f₂ := 0) (q₁ := 0) (q₂ := 1)
      r L hL M h n v χ α (.inl j)
    let Q := referenceUV_torusPinnedSourceSplitProduct (f₁ := 0) (f₂ := 2) (q₁ := 1) (q₂ := 0)
      r L hL M h n v χ α (.inl j)
    (∫⁻ x, w x ∂P.variation) ≤ (∑ k ∈ Finset.range (r+1), t k*y (r-k)) ∧
      (∫⁻ x, w x ∂Q.variation) ≤ ∑ k ∈ Finset.range (r+1), y k*t (r-k) := by
  intro w t y P Q
  let K := Finset.range (r+1)
  have hb (a b : ℕ) (c : Fin 1 → Bool) (d : Fin 2 → Bool × Bool) (e : Fin 2 → Bool)
      (j : Fin 2) :
      let U := referenceUV_torusCoefficient (r := a) L hL v c d M h n (.inr 0)
      let V := referenceUV_torusCoefficient (r := b) L hL v e (Fin.elim0 : Fin 0 → Bool × Bool)
        M h n (.inr 1)
      (∫⁻ x, w x ∂(referenceUV_torusSourceProductPinned (f₁ := 2) (f₂ := 0) (q₁ := 0) (q₂ := 1)
        L v (.inl j) U V).variation) ≤ t a*y b ∧
      (∫⁻ x, w x ∂(referenceUV_torusSourceProductPinned (f₁ := 0) (f₂ := 2) (q₁ := 1) (q₂ := 0)
        L v (.inl j) V U).variation) ≤ t a*y b := by
    intro U V
    let β : Fin 0 → Bool × Bool := Fin.elim0
    have : IsFiniteMeasure U.variation := referenceUV_torusCoefficient_finiteVariation (r := a)
      L hL v c d M h n _
    have : IsFiniteMeasure V.variation := referenceUV_torusCoefficient_finiteVariation (r := b)
      L hL v e β M h n _
    have hu : ∀ᵐ x ∂U.variation, x (.inr 0) = 0 :=
      referenceUV_torusCoefficient_anchor_eq_zero_ae (r := a) L hL v hv c d M h n _
    have hv' : ∀ᵐ x ∂V.variation, x (.inr 1) = 0 :=
      referenceUV_torusCoefficient_anchor_eq_zero_ae (r := b) L hL v hv e β M h n _
    let mass (c : Fin 1 → Bool) (d : Fin 2 → Bool × Bool) :=
      ∫⁻ x, w x ∂(referenceUV_torusCoefficient (r := a) L hL v c d M h n (.inr 0)).variation
    have hU : (∫⁻ x, w x ∂U.variation) ≤ t a := calc
      _ = mass c d := rfl
      _ ≤ ∑ d', mass c d' := Finset.single_le_sum (f := mass c) (fun _ _ => zero_le) (Finset.mem_univ d)
      _ ≤ ∑ c', ∑ d', mass c' d' :=
        Finset.single_le_sum (f := fun c' => ∑ d', mass c' d') (fun _ _ => zero_le) (Finset.mem_univ c)
    have hV := referenceUV_torusSmoothedScalarCoefficient_variation_le_orderMass
      b L hL M h n v hv κ e (.inr 1)
    have hY : referenceUV_torusSmoothedScalarCoefficient b L hL M h n v hv e (.inr 1) =
        referenceUV_torusScalarConvolution L (V.map (referenceUV_torusScalarDisplacement L))
          (volume.withDensityᵥ v) := by
      have := referenceUV_torusContinuousDensity_finiteVariation L v hv
      exact referenceUV_torusScalarSmoothDisplacement_apply L _ V
    rw [hY] at hV
    exact ⟨(referenceUV_torusSourceProduct_scalarRight_weightedVariation_le L κ hκ v hv hev j U V hu hv').trans
      (mul_le_mul' hU hV),
      (referenceUV_torusSourceProduct_scalarLeft_weightedVariation_le L κ hκ v hv hev j U V hu hv').trans
        (mul_le_mul' hU hV)⟩
  constructor
  · unfold P referenceUV_torusPinnedSourceSplitProduct
    apply project_mixedProduct_mass_le L κ _ _ _ χ α j
    intro c d j'
    refine (lintegral_mono' (VectorMeasure.variation_finsetSum_le K _) le_rfl).trans ?_
    rw [lintegral_finsetSum_measure]
    refine Finset.sum_le_sum fun k _ => ?_
    unfold referenceUV_torusPinnedSourceSplitTerm
    rw [show d ∘ (Fin.natAdd 2 : Fin 0 → Fin 2) = Fin.elim0 from Subsingleton.elim _ _]
    exact (hb k (r-k) _ _ _ j').1
  · unfold Q referenceUV_torusPinnedSourceSplitProduct
    apply project_mixedProduct_mass_le L κ _ _ _ χ α j
    intro c d j'
    refine (lintegral_mono' (VectorMeasure.variation_finsetSum_le K _) le_rfl).trans ?_
    rw [lintegral_finsetSum_measure]
    refine Finset.sum_le_sum fun k _ => ?_
    unfold referenceUV_torusPinnedSourceSplitTerm
    rw [show d ∘ (Fin.castAdd 2 : Fin 0 → Fin 2) = Fin.elim0 from Subsingleton.elim _ _, mul_comm]
    exact (hb (r-k) k _ _ _ j').2

end TiltedIsing.Impl.RG
