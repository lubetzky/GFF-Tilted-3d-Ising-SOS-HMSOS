-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePlaneSeed
import TiltedIsing.Impl.RG.ReferenceUVBranchingVariation

/-! # Weighted input bounds for the all-order Route B plane seed -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract TiltedIsing.Impl.Reference

/-- Evaluating the pinned coupling series preserves the weighted UV
coefficient budget, summed over both the source and field labels. -/
theorem packet9RouteBReferenceUVMeasure_familyMass_le
    (D : AdaptedInfraredCutoffData) (g : ℝ) (V : RouteBReferenceOrders)
    (f n : ℕ) (hf : 2 ≤ f) (w : Pos f n → ℝ≥0∞)
    (hfin : ∀ χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters D).discriminant)^r • V f n hf χ α r).variation Set.univ) ≠ ⊤) :
    nativeUVFamilyMass w (fun χ α => routeBReferenceUVMeasure D g V f n hf χ α (hfin χ α)) ≤
      ∑' r, ENNReal.ofReal (‖(g : ℂ) / (packet7C3Parameters D).discriminant‖ ^ r) *
        nativeUVFamilyMass w (fun χ α => V f n hf χ α r) := by
  classical
  let u : ℂ := (g : ℂ) / (packet7C3Parameters D).discriminant
  let F (χ : Fin n → Bool) (α : Fin f → Bool × Bool) (r : ℕ) :=
    ENNReal.ofReal (‖u‖ ^ r) * ∫⁻ x, w x ∂(V f n hf χ α r).variation
  have hRow (χ : Fin n → Bool) (α : Fin f → Bool × Bool) :
      (∫⁻ x, w x ∂(routeBReferenceUVMeasure D g V f n hf χ α (hfin χ α)).variation)
        ≤ ∑' r, F χ α r := by
    refine (lintegral_mono'
      (referenceUV_sumCoefficients_variation_le (fun r => u^r • V f n hf χ α r)
        (hfin χ α)) le_rfl).trans_eq ?_
    rw [lintegral_sum_measure]
    apply tsum_congr
    intro r
    simp only [F, VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def,
      smul_eq_mul, ← enorm_eq_nnnorm, ← ofReal_norm, norm_pow]
  unfold nativeUVFamilyMass
  refine (Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun α _ => hRow χ α).trans_eq ?_
  simp only [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  apply tsum_congr
  intro r
  simp only [F, u, Finset.mul_sum]

/-- The ordered source charges in the plane seed cost at most one
factor of the maximal transported charge per source slot. -/
theorem packet9RouteBReferencePlaneSeed_labelMass_le
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) {f n : ℕ} (hf : 2 ≤ f) (he : Even f)
    (w : Pos f n → ℝ≥0∞) {K : ℝ} (hK : 0 ≤ K)
    (hCharge : ∀ t b, ‖packet9ChiralityTransport D c t b /
      ((infraredScale D.shell 0 : ℂ) * packet9InitialDensity D g (if b then 1 else -1))‖ ≤ K) :
    (∑ β : Fin f → Bool × Bool, ∑ col : Fin n → Fin 3,
      ∫⁻ x, w x ∂(packet9RouteBReferencePlaneSeed D g c V hfin f n
        (fun l => (β l, JetMultiIndex.zero)) col).variation) ≤
      ENNReal.ofReal ((n.factorial : ℝ) * (3 * K)^n) *
        nativeUVFamilyMass w
          (fun χ α => routeBReferenceUVMeasure D g V f n hf χ α (hfin f n hf χ α)) := by
  classical
  let W (χ : Fin n → Bool) (β : Fin f → Bool × Bool) :=
    routeBReferenceUVMeasure D g V f n hf χ β (hfin f n hf χ β)
  let coeff (col : Fin n → Fin 3) (χ : Fin n → Bool) :=
    (n.factorial : ℂ) * ∏ l, packet9ChiralityTransport D c (col l) (χ l) /
      ((infraredScale D.shell 0 : ℂ) * packet9InitialDensity D g (if χ l then 1 else -1))
  let price := ENNReal.ofReal ((n.factorial : ℝ) * K^n)
  have hCoeff (col : Fin n → Fin 3) (χ : Fin n → Bool) : ‖coeff col χ‖ₑ ≤ price := by
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [coeff, price]
    rw [norm_mul, Complex.norm_natCast, norm_prod]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun l _ => hCharge _ _)).trans_eq
      (by simp)
  have hRow (β : Fin f → Bool × Bool) (col : Fin n → Fin 3) :
      (∫⁻ x, w x ∂(packet9RouteBReferencePlaneSeed D g c V hfin f n
        (fun l => (β l, JetMultiIndex.zero)) col).variation) ≤
        price * ∑ χ, ∫⁻ x, w x ∂(W χ β).variation := by
    rw [packet9RouteBReferencePlaneSeed_apply D g c V hfin hf he, ite_eq_left (fun _ => rfl)]
    change (∫⁻ x, w x ∂(∑ χ, coeff col χ • W χ β).variation) ≤ _
    refine (referenceUV_weightedVariation_finsetSum_le Finset.univ _ w).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun χ _ => by
      rw [VectorMeasure.variation_smul, lintegral_smul_measure]
      exact mul_le_mul' (hCoeff col χ) le_rfl
  refine (Finset.sum_le_sum fun β _ => Finset.sum_le_sum fun col _ => hRow β col).trans_eq ?_
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hPrice : (3 : ℝ≥0∞)^n * price = ENNReal.ofReal ((n.factorial : ℝ) * (3 * K)^n) := by
    dsimp only [price]
    rw [show (3 : ℝ≥0∞)^n = ENNReal.ofReal ((3 : ℝ)^n) by
      rw [ENNReal.ofReal_pow (by norm_num)]
      norm_num, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_pow]
    ac_rfl
  rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, hPrice]
  rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
end
