-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3ScalarCutoffMemory
import TiltedIsing.Impl.Reference.NativeUVInputC3ShellScalar
import all TiltedIsing.Impl.RG.ReferenceUVTorusHigherScalarBounds
import Mathlib.Tactic

/-! # Higher scalar source orders in the transported C.3 cutoff comparison -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The signed scalar shell difference pays the dimension factor
`2 ^ (h * (2 - q))` when returned to the fixed position units. The source order enters only through its fugacity. -/
theorem nativeUVC3TopScalarIncrement_difference_le_of_mass
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hL₁ : 1 ≤ L)
    (top top' : NativeUVC3TopDilation) (M M' h : ℕ) (hh : 1 ≤ h) (hM : h ≤ M) (hcut : M ≤ M')
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (κ ε ρ C : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    (hEdge : ∀ ω, (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M'+1) h ω κ z ∂volume) ≤
      ENNReal.ofReal (C * (2 : ℝ)^(-(h : ℤ)))) (γ B : ℝ≥0∞) {q : ℕ} (j : Fin q) :
    let lam := ENNReal.ofReal (C/1000)
    let ζ := referenceUV_sourceFugacity ρ h
    let τ := referenceUV_uvNormScale h
    let A := referenceUV_fermionFugacity ε h
    let N (t : NativeUVC3TopDilation) (cut : ℕ) := τ * referenceUV_uvJointMass γ ζ
      (nativeUVC3TopSteinerInputMass L width hL hw t cut h κ A)
    let D := τ * referenceUV_uvJointMass γ ζ
      (nativeUVC3TopSteinerInputDifferenceMass L width hL hw top top' M M' h κ A)
    lam*B ≤ 1 → N top' M' ≤ B → N top M ≤ B →
    referenceUV_uvScalarSeries L κ γ (fun r χ α =>
      (nativeUVC3TopCoefficient L width hL hw top' (h-1) M' r χ α (.inr j) -
        nativeUVC3TopCoefficient L width hL hw top' h M' r χ α (.inr j)) -
      (nativeUVC3TopCoefficient L width hL hw top (h-1) M r χ α (.inr j) -
        nativeUVC3TopCoefficient L width hL hw top h M r χ α (.inr j))) ≤
      ENNReal.ofReal (ρ⁻¹^q * (2 : ℝ)^((2-(q : ℤ))*(h : ℤ))) * (((1/32 : ℝ≥0∞) + lam*B)*D) := by
  intro lam ζ τ A N D hB hn' hn
  let μ := C * (2 : ℝ)^(-(h : ℤ))
  let R (t : NativeUVC3TopDilation) (cut : ℕ) := referenceUV_uvJointMass γ ζ
    (nativeUVC3TopSteinerInputMass L width hL hw t cut h κ A)
  let Braw := max (R top' M') (R top M)
  have hBN : τ*Braw ≤ B := by
    unfold Braw
    rcases le_total (R top' M') (R top M) with ht | ht
    · rw [max_eq_right ht]
      exact hn
    · rw [max_eq_left ht]
      exact hn'
  have hη : ENNReal.ofReal (μ/(1000*(2 : ℝ)^h)) = lam*τ := by
    simpa only [zpow_natCast] using referenceUV_shellBranchingParameter_eq_scaled C h
  have hraw : ENNReal.ofReal (μ/(1000*(2 : ℝ)^h))*Braw ≤ 1 := by
    rw [hη, mul_assoc]
    exact (mul_le_mul' le_rfl hBN).trans hB
  obtain ⟨hA, hres, hsum, hlin⟩ := referenceUV_uvReserves_of_small ε hε h hsmall
  have H := nativeUVC3TopScalarShell_difference_summedVariation_le L width hL hw hL₁
    top top' M M' h hh hM hcut hv κ μ A hκ (by unfold μ; positivity) hA
    (by simpa only [zpow_natCast] using hres) (by simpa only [zpow_natCast] using hsum)
    (by simpa only [zpow_natCast] using hlin) hEdge γ ζ Braw q j hraw
    (le_max_left _ _) (le_max_right _ _)
  rw [hη] at H
  let W (r : ℕ) (χ : Fin q → Bool) (α : Fin 0 → Bool × Bool) :=
    (nativeUVC3TopCoefficient L width hL hw top' (h-1) M' r χ α (.inr j) -
        nativeUVC3TopCoefficient L width hL hw top' h M' r χ α (.inr j)) -
      (nativeUVC3TopCoefficient L width hL hw top (h-1) M r χ α (.inr j) -
        nativeUVC3TopCoefficient L width hL hw top h M r χ α (.inr j))
  have hW : referenceUV_uvScalarMass L κ γ ζ h W ≤ ((1/32 : ℝ≥0∞) + lam*B)*D := by
    unfold referenceUV_uvScalarMass
    refine (mul_le_mul' (a := τ) (b := τ) le_rfl H).trans ?_
    calc
      _ = ((1/32 : ℝ≥0∞) + lam*(τ*Braw))*D := by
        dsimp only [D, referenceUV_uvJointMass]
        rw [mul_left_comm τ]
        congr 1
        ac_rfl
      _ ≤ _ := mul_le_mul' (add_le_add le_rfl (mul_le_mul' le_rfl hBN)) le_rfl
  have h := referenceUV_uvScalarSeries_le_of_normalizedMass L κ γ h ρ hρ _ W hW
  change referenceUV_uvScalarSeries L κ γ W ≤ _ at h
  exact h

/-- The unsigned majorant of the actual scalar increment between two
interior depths, in fixed position units. -/
theorem nativeUVC3TopScalarIncrement_le_of_mass
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hL₁ : 1 ≤ L)
    (top : NativeUVC3TopDilation) (M k : ℕ) (hk : 1 ≤ k) (hM : k ≤ M)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (κ ε ρ C : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    (hEdge : ∀ ω, (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M+1) k ω κ z ∂volume) ≤
      ENNReal.ofReal (C*(2 : ℝ)^(-(k : ℤ)))) (γ B : ℝ≥0∞) {q : ℕ} (j : Fin q) :
    let lam := ENNReal.ofReal (C/1000)
    let τ := referenceUV_uvNormScale (k : ℤ)
    let ζ := referenceUV_sourceFugacity ρ (k : ℤ)
    let A := referenceUV_fermionFugacity ε (k : ℤ)
    lam*B ≤ 1 →
    τ*referenceUV_uvJointMass γ ζ
        (nativeUVC3TopSteinerInputMass L width hL hw top M k κ A) ≤ B →
    referenceUV_uvScalarSeries L κ γ (fun r χ α =>
      nativeUVC3TopCoefficient L width hL hw top (k-1) M r χ α (.inr j) -
        nativeUVC3TopCoefficient L width hL hw top k M r χ α (.inr j)) ≤
      ENNReal.ofReal (ρ⁻¹^q * (2 : ℝ)^((2-(q : ℤ))*(k : ℤ))) *
        ((1/32 : ℝ≥0∞)*B+lam*B^2/2) := by
  intro lam τ ζ A hB hmass
  let μ := C*(2 : ℝ)^(-(k : ℤ))
  let N := referenceUV_uvJointMass γ ζ
    (nativeUVC3TopSteinerInputMass L width hL hw top M k κ A)
  have hη : ENNReal.ofReal (μ/(1000*(2 : ℝ)^k)) = lam*τ := by
    simpa only [zpow_natCast] using referenceUV_shellBranchingParameter_eq_scaled C k
  have hN : ENNReal.ofReal (μ/(1000*(2 : ℝ)^k))*N ≤ 1 := by
    rw [hη,mul_assoc]
    exact (mul_le_mul' le_rfl hmass).trans hB
  obtain ⟨hA,hreserve,hsum,hlin⟩ := referenceUV_uvReserves_of_small ε hε k hsmall
  have H := nativeUVC3TopScalarShell_summedVariation_le L width hL hw hL₁ top M k hk hM hv
    κ μ A hκ (by unfold μ; positivity) hA
    (by simpa only [zpow_natCast] using hreserve) (by simpa only [zpow_natCast] using hsum)
    (by simpa only [zpow_natCast] using hlin) hEdge γ ζ q j hN
  rw [hη] at H
  let W := fun r (χ : Fin q → Bool) (α : Fin 0 → Bool × Bool) =>
    nativeUVC3TopCoefficient L width hL hw top (k-1) M r χ α (.inr j) -
      nativeUVC3TopCoefficient L width hL hw top k M r χ α (.inr j)
  have hscaled : referenceUV_uvScalarMass L κ γ ζ k W ≤ (1/32 : ℝ≥0∞)*B+lam*B^2/2 := by
    unfold referenceUV_uvScalarMass
    refine (mul_le_mul' (a := τ) (b := τ) le_rfl H).trans ?_
    calc
      τ*((1/32 : ℝ≥0∞)*N + (lam*τ)*N^2/2) =
          (1/32 : ℝ≥0∞)*(τ*N)+lam*(τ*N)^2/2 := by
        simp only [div_eq_mul_inv]
        ring
      _ ≤ _ := by
        simp only [div_eq_mul_inv]
        exact add_le_add (mul_le_mul' le_rfl hmass)
          (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hmass 2)) le_rfl)
  have hseries := referenceUV_uvScalarSeries_le_of_normalizedMass L κ γ k ρ hρ _ W hscaled
  change referenceUV_uvScalarSeries L κ γ W ≤ _ at hseries ⊢
  exact hseries

end TiltedIsing.Impl.Reference
