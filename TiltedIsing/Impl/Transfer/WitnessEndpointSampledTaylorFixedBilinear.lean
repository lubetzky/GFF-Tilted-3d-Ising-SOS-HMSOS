-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledTaylorBilinear
import all TiltedIsing.Impl.Transfer.WitnessEndpointSampledTaylorBilinear
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledTaylorFixedWeight
import Mathlib.Tactic

/-! # Fixed-weight estimate of the signed quadratic Taylor remainder -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical ENNReal

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The four signed derivative rows of the marked
bilinear, summed over output positions including coincident terms,
have uniformly bounded mass at the next scale in the same spatial
exponent. Both ends use the quotient diameter. The input is measured
at the preceding scale and the derivative is measured at the sampling
scale. The constants precede the torus, twist, flavour and insertion. -/
theorem witnessEndpoint_sampledTaylorBilinearNextShell_mass_le [JetSamplingKernel] :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ c →
    ∀ (D : InfraredShellData) (k : ℕ), JetSamplingKernel.Valid D (k + 1) →
    ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
      (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ), (∀ w y, ‖τ w y‖ = 1) →
    ∀ (α : Fin 2 → Fin 4) (z : (Fin 2 → Q[Γ]) → Fin 2 → ℤ × ℤ),
      (∀ p i, (z p i : Q[Γ]) = p i) →
      (∀ p i, ‖rgIntegerDisplacement (z p i)‖ = finiteVolumeJetDistance Γ (p i)) →
    ∀ (m : (Fin 2 → Q[Γ]) → ℂ) (i a : Fin 2),
    let s := infraredScale D
    let W j (p : Fin 2 → Q[Γ]) :=
      ENNReal.ofReal (Real.exp (κ * Real.sqrt (s j * finiteVolumeJetDiameter Γ (Fin.cons 0 p))))
    (∑ p, (ENNReal.ofReal (s (k + 1)) * W (k + 1) p) *
      ‖witnessEndpointSampledTaylorBilinearRows D (k + 1) Γ τ α z m i a p‖ₑ) ≤
      ENNReal.ofReal (B * (128 / κ ^ 2)) * ∑ p, W k p * ‖m p‖ₑ := by
  obtain ⟨B, c, hB, hc, hrow⟩ := witnessEndpoint_sampledTaylorQuotientNextShell_mass_le
  refine ⟨B, c, hB, hc, ?_⟩
  intro κ hκ hκc D k hvalid Γ _ τ hτ α z hz hmin m i a s W
  let out (p : Fin 2 → Q[Γ]) (y : Q[Γ]) := witnessEndpointSampledTaylorBilinearPositions p i y
  let g (p : Fin 2 → Q[Γ]) (l : Fin 2) := witnessEndpointSampledLiftGauge τ (α l) (z p l)
  let sample (p : Fin 2 → Q[Γ]) :=
    witnessEndpointSampledTaylorQuotientRow D (k + 1) Γ τ (α i) (z p i)
  let coord (p : Fin 2 → Q[Γ]) := (jetMomentumCoordinate (rgIntegerDisplacement (z p i)) a : ℂ)
  let coeff (p : Fin 2 → Q[Γ]) (y : Q[Γ]) :=
    (m p * (∏ l, g p l)⁻¹) * coord p * sample p y *
      (∏ l ∈ Finset.univ.filter (fun l : Fin 2 => i.val < l.val), g p l)
  have hnormProd (p : Fin 2 → Q[Γ]) (S : Finset (Fin 2)) : ‖∏ l ∈ S, g p l‖ = 1 := by
    simp only [norm_prod, g, norm_liftGauge τ hτ, Finset.prod_const_one]
  have hcoeff (p : Fin 2 → Q[Γ]) (y : Q[Γ]) :
      ‖coeff p y‖ₑ = ‖m p‖ₑ * ‖coord p‖ₑ * ‖sample p y‖ₑ := by
    have hg₁ : ‖(∏ l, g p l)⁻¹‖ₑ = 1 := by
      rw [← ofReal_norm, norm_inv, hnormProd, inv_one, ENNReal.ofReal_one]
    have hg₂ : ‖∏ l ∈ Finset.univ.filter (fun l : Fin 2 => i.val < l.val), g p l‖ₑ = 1 := by
      rw [← ofReal_norm, hnormProd, ENNReal.ofReal_one]
    simp only [coeff, enorm_mul, hg₁, hg₂, mul_one]
  have hcoord (p : Fin 2 → Q[Γ]) : ‖coord p‖ₑ ≤ ENNReal.ofReal ‖rgIntegerDisplacement (z p i)‖ := by
    unfold coord
    rw [← ofReal_norm, Complex.norm_real, Prod.norm_def]
    apply ENNReal.ofReal_le_ofReal
    fin_cases a
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hs : 0 ≤ s (k + 1) := (div_pos D.dStar.property (by positivity)).le
  have hgroup := sampledTaylorBilinearRows_grouped_mass_le
    (fun u : (Fin 2 → Q[Γ]) × Q[Γ] => out u.1 u.2) (fun u => coeff u.1 u.2)
    (fun p => ENNReal.ofReal (s (k + 1)) * W (k + 1) p)
  refine (by simpa only [Fintype.sum_prod_type, witnessEndpointSampledTaylorBilinearRows,
      out, coeff, g, sample, coord] using hgroup :
    (∑ p, (ENNReal.ofReal (s (k + 1)) * W (k + 1) p) *
      ‖witnessEndpointSampledTaylorBilinearRows D (k + 1) Γ τ α z m i a p‖ₑ) ≤
      ∑ p, ∑ y, (ENNReal.ofReal (s (k + 1)) * W (k + 1) (out p y)) * ‖coeff p y‖ₑ).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  let d := ‖rgIntegerDisplacement (z p i)‖
  have hsam := hrow κ hκ hκc D k hvalid Γ τ hτ (α i) p i (z p i) (hz p i) (hmin p i)
  change (∑ y, ENNReal.ofReal (s (k + 1) * d) * (W (k + 1) (out p y) * ‖sample p y‖ₑ)) ≤
    ENNReal.ofReal (B * (128 / κ ^ 2) *
      Real.exp (κ * Real.sqrt (s k * finiteVolumeJetDiameter Γ (Fin.cons 0 p)))) at hsam
  calc
    _ ≤ (∑ y, ENNReal.ofReal (s (k + 1) * d) *
          (W (k + 1) (out p y) * ‖sample p y‖ₑ)) * ‖m p‖ₑ := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro y _
      rw [hcoeff, ENNReal.ofReal_mul hs]
      calc
        _ ≤ ENNReal.ofReal (s (k + 1)) * W (k + 1) (out p y) *
            (‖m p‖ₑ * ENNReal.ofReal d * ‖sample p y‖ₑ) := by
          gcongr
          exact hcoord p
        _ = _ := by ac_rfl
    _ ≤ _ := by
      have h := mul_le_mul_left hsam ‖m p‖ₑ
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ B * (128 / κ ^ 2))] at h
      simpa only [W, mul_assoc] using h

end TiltedIsing.Impl.Transfer
