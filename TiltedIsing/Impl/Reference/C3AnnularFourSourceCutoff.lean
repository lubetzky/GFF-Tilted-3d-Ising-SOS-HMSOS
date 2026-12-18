-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopScalarSeries
public import TiltedIsing.Impl.Reference.NativeUVInputC3ScalarCutoffMemory
import Mathlib.Tactic

/-! # Summed four-source cutoff memory in the compact C.3 restart -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem uvNormScale_nat (k : ℕ) :
    referenceUV_uvNormScale (k : ℤ) = (1/4 : ℝ≥0∞)^k := by
  unfold referenceUV_uvNormScale
  have hq : (1/4 : ℝ≥0∞) = ENNReal.ofReal (1/4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
    norm_num
  rw [hq, ← ENNReal.ofReal_pow (by norm_num), zpow_mul, zpow_natCast]
  norm_num

private theorem cutoffMemory_bound (h M : ℕ) (D : ℕ → ℝ≥0∞) (B : ℝ≥0∞)
    (hD : ∀ k, h < k → k ≤ M → D k ≤ B*(3/4 : ℝ≥0∞)^(M-k)) :
    (∑ k ∈ Finset.Ico h M, referenceUV_uvNormScale (↑(k+1 : ℕ) : ℤ) * D (k+1)) ≤
      2*B*(3/4 : ℝ≥0∞)^(M-h) := by
  rw [Finset.sum_Ico_eq_sum_range]
  let a := (3/4 : ℝ≥0∞)
  let K := B*a^(M-h)
  have hhalf : (1/2 : ℝ≥0∞) ≤ 1 := by norm_num
  calc
    _ ≤ ∑ k ∈ Finset.range (M-h), K * (1/2 : ℝ≥0∞)^k := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' := Finset.mem_range.mp hk
      rw [uvNormScale_nat]
      have hpow : (1/4 : ℝ≥0∞)^(h+k+1) ≤ a^(k+1)*(1/2 : ℝ≥0∞)^k := by
        refine (pow_le_pow_right_of_le_one' (by norm_num) (show k+1 ≤ h+k+1 by omega)).trans ?_
        rw [pow_succ' (1/4 : ℝ≥0∞), pow_succ' a]
        have hq : (1/4 : ℝ≥0∞)^k ≤ a^k*(1/2 : ℝ≥0∞)^k := by
          rw [← mul_pow]
          apply pow_le_pow_left' _ _
          apply (ENNReal.toReal_le_toReal (by finiteness) (by unfold a; finiteness)).mp
          norm_num [a, ENNReal.toReal_mul, ENNReal.toReal_div]
        have ha : (1/4 : ℝ≥0∞) ≤ a := by
          apply (ENNReal.toReal_le_toReal (by finiteness) (by unfold a; finiteness)).mp
          norm_num [a, ENNReal.toReal_div]
        exact (mul_le_mul' ha hq).trans_eq (mul_assoc _ _ _).symm
      have hp : a^(k+1)*a^(M-(h+k+1)) = a^(M-h) := by
        rw [← pow_add, show k+1+(M-(h+k+1)) = M-h by omega]
      calc
        _ ≤ (a^(k+1)*(1/2 : ℝ≥0∞)^k) * (B*a^(M-(h+k+1))) :=
          mul_le_mul' hpow (hD _ (by omega) (by omega))
        _ = K*(1/2 : ℝ≥0∞)^k := by unfold K; rw [← hp]; ring
    _ ≤ K * (∑' k : ℕ, (1/2 : ℝ≥0∞)^k) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul' le_rfl (ENNReal.sum_le_tsum _)
    _ = _ := by
      rw [ENNReal.tsum_geometric]
      have he : (1-(1/2 : ℝ≥0∞))⁻¹ = 2 := by
        have hf : (1-(1/2 : ℝ≥0∞))⁻¹ ≠ ⊤ :=
          ENNReal.inv_ne_top.mpr (tsub_pos_of_lt (by norm_num : (1/2 : ℝ≥0∞) < 1)).ne'
        have ht : ((1-(1/2 : ℝ≥0∞))⁻¹).toReal = 2 := by
          rw [ENNReal.toReal_inv, ENNReal.toReal_sub_of_le hhalf (by finiteness)]
          norm_num [ENNReal.toReal_div]
        rw [← ENNReal.ofReal_toReal hf, ht]
        norm_num
      rw [he]
      unfold K
      ring

/-- The cutoff attenuation of the positive-field inputs pays the
signed four-source difference at scale `h`, including the literal partial
top and all shells present only above the common comparison scale. -/
theorem nativeUVC3TopFourSourceDifferenceSeries_cutoffDecay_of_mass
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hside : 1 ≤ L)
    (top top' : NativeUVC3TopDilation) (M M' h : ℕ) (hh : h ≤ M) (hcut : M ≤ M')
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (κ ε ρ C : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hsmall : Real.sqrt 1000*ε ≤ 1/64)
    (hEdge : ∀ k, 0 < k → k ≤ M' → ∀ ω,
      (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M'+1) k ω κ z ∂volume) ≤
        ENNReal.ofReal (C*(2 : ℝ)^(-(k : ℤ))))
    (γ B B' K : ℝ≥0∞) :
    let lam := ENNReal.ofReal (C/1000)
    let τ (k : ℕ) := referenceUV_uvNormScale (k : ℤ)
    let ζ (k : ℕ) := referenceUV_sourceFugacity ρ k
    let A (k : ℕ) := referenceUV_fermionFugacity ε k
    let abs t cut k := τ k * referenceUV_uvJointMass γ (ζ k)
      (nativeUVC3TopSteinerInputMass L width hL hw t cut k κ (A k))
    let d k := τ k * referenceUV_uvJointMass γ (ζ k)
      (nativeUVC3TopSteinerInputDifferenceMass L width hL hw top top' M M' k κ (A k))
    let U t cut := fun r (χ : Fin 4 → Bool) (α : Fin 0 → Bool × Bool) =>
      nativeUVC3TopCoefficient L width hL hw t cut cut r χ α (.inr 1)
    let P := ENNReal.ofReal (ρ⁻¹^4)
    lam*B ≤ 1 → (1/32 : ℝ≥0∞)+lam*B ≤ 1 →
    (∀ k, h < k → k ≤ M → abs top M k ≤ B) →
    (∀ k, h < k → k ≤ M' → abs top' M' k ≤ B) →
    (∀ k, h < k → k ≤ M → d k ≤ B'*(3/4 : ℝ≥0∞)^(M-k)) →
    referenceUV_uvScalarSeries L κ γ (U top M) ≤ τ M*K →
    referenceUV_uvScalarSeries L κ γ (U top' M') ≤ τ M'*K →
    (∑' r, γ^r*nativeUVC3TopFourSourceDifferenceOrderMass L width hL hw top top' h M M' κ r) ≤
      (2*K+P*((1/32 : ℝ≥0∞)*B+lam*B^2/2)+2*P*B')*(3/4 : ℝ≥0∞)^(M-h) := by
  intro lam τ ζ A abs d U P hLam hLam' hAbs hAbs' hd hTop hTop'
  let W t cut k := fun r (χ : Fin 4 → Bool) (α : Fin 0 → Bool × Bool) =>
    nativeUVC3TopCoefficient L width hL hw t k cut r χ α (.inr 1)
  have hb := nativeUVC3TopFourSourceBoundary_le_of_mass_and_partialTops L width hL hw hside
    top top' M M' hcut hv κ ε ρ C hκ hε hρ hC hsmall (fun k hk hM => hEdge k (by omega) hM)
    γ B K 1 hLam (fun k hk hM => hAbs' k (by omega) hM) hTop hTop'
  have hmem := nativeUVC3TopFourSourceMemory_le_of_mass L width hL hw hside
    top top' M M' h hh hcut hv κ ε ρ C hκ hε hρ hC hsmall
    (fun k hk => hEdge (k+1) (by omega) (by have := Finset.mem_Ico.mp hk; omega)) γ B 1
    hLam (fun k hk => by have := Finset.mem_Ico.mp hk; exact ⟨hAbs' _ (by omega) (by omega),
      hAbs _ (by omega) (by omega)⟩)
  let a := (3/4 : ℝ≥0∞)
  have hτ : τ M ≤ a^(M-h) := by
    unfold τ
    rw [uvNormScale_nat]
    have ha : (1/4 : ℝ≥0∞) ≤ a := by
      apply (ENNReal.toReal_le_toReal (by finiteness) (by unfold a; finiteness)).mp
      norm_num [a, ENNReal.toReal_div]
    have ha' : a ≤ 1 := by
      apply (ENNReal.toReal_le_toReal (by unfold a; finiteness) (by finiteness)).mp
      norm_num [a, ENNReal.toReal_div]
    exact (pow_le_pow_left' ha _).trans (pow_le_pow_right_of_le_one' ha' (Nat.sub_le _ _))
  have hmem' := cutoffMemory_bound h M d B' hd
  have hterm (k : ℕ) :
      ENNReal.ofReal (ρ⁻¹^4 * (2 : ℝ)^(-2*((k+1 : ℕ) : ℤ))) *
        (((1/32 : ℝ≥0∞)+lam*B)*d (k+1)) ≤ P*(τ (k+1)*d (k+1)) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    change (P*τ (k+1))*(((1/32 : ℝ≥0∞)+lam*B)*d (k+1)) ≤ _
    exact (mul_le_mul' le_rfl (mul_le_of_le_one_left' hLam')).trans_eq (mul_assoc _ _ _)
  rw [nativeUVC3TopFourSourceDifferenceOrderMass_series]
  refine hmem.trans ((add_le_add hb (Finset.sum_le_sum fun k _ => hterm k)).trans ?_)
  rw [← Finset.mul_sum]
  refine (add_le_add (mul_le_mul' hτ le_rfl) (mul_le_mul' le_rfl hmem')).trans_eq ?_
  change a^(M-h)*(2*K+P*((1/32 : ℝ≥0∞)*B+lam*B^2/2)) + P*(2*B'*a^(M-h)) = _
  ring

end TiltedIsing.Impl.Reference
