-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SharpTwoEdgeWardNormalization
public import TiltedIsing.Impl.RG.SharpTwoEdgeChainLimit
import Mathlib.Tactic

/-! # The Ward Taylor coefficients as normalized chain plus remainder

§5.7.2 [`sec:height-covariance`] with GMT20 (4.3)–(4.12). Combining the linked-cluster
identity, the GMT20 normalization (`σ = λ² = (Z²Δ)⁻¹` per bubble, `g Z² v̂` per
interaction) and the exact chain identity, the order-`r` Taylor coefficient
of the Ward connected two-density series, times `L²` and `gʳ`, is the
alternating chain with exactly the multipliers of `hSplit` in
`referenceMixedDensity_cutoffTransfer_tendsto_of_wickDecomposition`, plus
the transfer-summed non-paired remainder, with the fixed Wick sign.
-/

@[expose] public section

open Classical PowerSeries

namespace TiltedIsing.Impl.RG

/-- **hSplit at the level of Ward Taylor coefficients.** For unit density
sources of chiralities `a, b` and transfers `k₀, k₁`, every order `r` and
every coupling `g`, `L² · gʳ · [gʳ](Ward connected series)` equals the Wick
sign times the alternating chain of bubbles `-σ·bubble(·, k₀)` and interaction
`g Z² v̂(k₀)` (σ = (Z²Δ)⁻¹), plus the explicit non-paired remainder. -/
theorem gmt20WardConnectedSeries_coeff_eq_chain_add_nonPaired
    (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L) (r : ℕ) (a b : Bool)
    (k₀ k₁ : ℤ × ℤ)
    (hv : gmt20WardPotentialSample P L (-k₀) = gmt20WardPotentialSample P L k₀) (g : ℂ) :
    ∃ degree : Fin 2 ⊕ₗ Fin r → ℕ, (∀ x, degree (Sum.inl x) = 1) ∧
      (∀ j, degree (Sum.inr j) = 2) ∧ ∀ N : ℕ,
      let σ : ℂ := ((P.wavefunction.val ^ 2 * P.discriminant.val : ℝ) : ℂ)⁻¹
      let lam : ℂ := ((P.wavefunction.val * Real.sqrt P.discriminant.val : ℝ) : ℂ)⁻¹
      let J : Fin 2 → ReferenceDensityTorusSource :=
        fun i => if i = 0 then {⟨a, k₀, 1⟩} else {⟨b, k₁, 1⟩}
      let w := gmt20WardTwoSourceSeries P L hL N J
      (L : ℂ) ^ 2 * PowerSeries.coeff r
          (w Finset.univ * (w ∅)⁻¹ - w {0} * w {1} * ((w ∅)⁻¹) ^ 2) * g ^ r =
        (referenceDensityPairedOccurrenceFamily
            (fun i => ((Fintype.equivFin (Σ v, Fin (degree v))).symm i).1)).wickSign *
          ((if k₀ + k₁ = 0 then
              referenceDensityAlternatingChain
                (fun ω => -σ * referenceDensityTorusBubble L hL N ω k₀)
                (g * (P.wavefunction.val : ℂ) ^ 2 * gmt20WardPotentialSample P L k₀) r a b
            else 0) +
            (L : ℂ) ^ 2 * lam ^ 2 * (lam ^ 2 * (P.wavefunction.val : ℂ) ^ 2) ^ r * g ^ r *
              ((r.factorial : ℂ)⁻¹ *
                ∑ t : Fin r → {p // p ∈ referenceDensityTorusDifferenceSet L hL N},
                  (∏ j, (L : ℂ) ^ 2 * gmt20WardPotentialSample P L (t j).val) *
                    referenceDensityTorusNonPairedWickWeight L hL N
                      (fun i => ((Fintype.equivFin (Σ v, Fin (degree v))).symm i).1)
                      (fun i => TwoSourceChainPorts.twoSourceChirality degree a b
                        ((Fintype.equivFin (Σ v, Fin (degree v))).symm i).1
                        ((Fintype.equivFin (Σ v, Fin (degree v))).symm i).2)
                      (fun i => TwoSourceChainPorts.twoSourceTransfer degree k₀ k₁
                        (fun j => (t j).val)
                        ((Fintype.equivFin (Σ v, Fin (degree v))).symm i).1
                        ((Fintype.equivFin (Σ v, Fin (degree v))).symm i).2))) := by
  obtain ⟨degree, hs, hi, hN⟩ :=
    referenceDensityTorusPolarizedCoefficient_twoSource_eq_chain_add_nonPaired
      L hL (gmt20WardPotentialSample P L) r a b k₀ k₁ hv
  refine ⟨degree, hs, hi, fun N => ?_⟩
  intro σ lam J w
  have hcoef := gmt20WardConnectedSeries_coeff P L hL N J r
  dsimp only at hcoef
  rw [hcoef, hN N]
  set sign := (referenceDensityPairedOccurrenceFamily
    (fun i => ((Fintype.equivFin (Σ v, Fin (degree v))).symm i).1)).wickSign
  have hL2 : ((L : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hL.ne')
  have hσ : σ = lam ^ 2 := by
    have h1 : ((P.wavefunction.val ^ 2 * P.discriminant.val : ℝ) : ℂ) =
        ((P.wavefunction.val * Real.sqrt P.discriminant.val : ℝ) : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, mul_pow, Real.sq_sqrt P.discriminant.property.le]
    simp only [σ, lam, h1, inv_pow]
  have hchain : (L : ℂ) ^ 2 * lam ^ 2 * (lam ^ 2 * (P.wavefunction.val : ℂ) ^ 2) ^ r * g ^ r *
      referenceDensityAlternatingChain
        (fun ω => -(((L : ℂ) ^ 2)⁻¹ * referenceDensityTorusBubble L hL N ω k₀))
        ((L : ℂ) ^ 2 * gmt20WardPotentialSample P L k₀) r a b =
      referenceDensityAlternatingChain (fun ω => -σ * referenceDensityTorusBubble L hL N ω k₀)
        (g * (P.wavefunction.val : ℂ) ^ 2 * gmt20WardPotentialSample P L k₀) r a b := by
    have e1 : (fun ω => -(((L : ℂ) ^ 2)⁻¹ * referenceDensityTorusBubble L hL N ω k₀)) =
        fun ω => ((L : ℂ) ^ 2)⁻¹ * (-referenceDensityTorusBubble L hL N ω k₀) := by
      funext ω; ring
    have e2 : (fun ω => -σ * referenceDensityTorusBubble L hL N ω k₀) =
        fun ω => σ * (-referenceDensityTorusBubble L hL N ω k₀) := by
      funext ω; ring
    rw [e1, e2, referenceDensityAlternatingChain_smul, referenceDensityAlternatingChain_smul,
      hσ, inv_pow, pow_succ ((L : ℂ) ^ 2)⁻¹, inv_pow]
    have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    field_simp
    ring
  split_ifs with hk
  · rw [← hchain]
    ring
  · ring

end TiltedIsing.Impl.RG
