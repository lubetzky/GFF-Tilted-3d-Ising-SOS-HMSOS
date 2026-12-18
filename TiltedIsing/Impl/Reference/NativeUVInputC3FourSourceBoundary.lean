-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellScalar
public import TiltedIsing.Impl.RG.ReferenceUVTorusHigherScalarBounds
import all TiltedIsing.Impl.RG.ReferenceUVTorusHigherScalarBounds

/-! # Four-source upper boundary for the transported cutoff comparison -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem fourSourceShell_le_of_mass
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hL₁ : 1 ≤ L)
    (top : NativeUVC3TopDilation) (M k : ℕ) (hk : 1 ≤ k) (hM : k ≤ M)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (κ ε ρ C : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    (hEdge : ∀ ω, (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M+1) k ω κ z ∂volume) ≤
      ENNReal.ofReal (C*(2 : ℝ)^(-(k : ℤ)))) (γ B : ℝ≥0∞) (j : Fin 4) :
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
      τ * (ENNReal.ofReal (ρ⁻¹^4)*((1/32 : ℝ≥0∞)*B+lam*B^2/2)) := by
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
    (by simpa only [zpow_natCast] using hlin) hEdge γ ζ 4 j hN
  rw [hη] at H
  let W := fun r (χ : Fin 4 → Bool) (α : Fin 0 → Bool × Bool) =>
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
  exact hseries.trans_eq (by
    rw [Nat.cast_ofNat, show (2-(4 : ℤ)) = -2 by decide, ENNReal.ofReal_mul (by positivity)]
    unfold τ referenceUV_uvNormScale
    rw [mul_assoc]
    exact mul_left_comm _ _ _)

private theorem fourSourceSeries_at_depth_le
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top : NativeUVC3TopDilation) (M lo : ℕ) (hlo : lo ≤ M) (κ : ℝ) (γ K₀ K₁ : ℝ≥0∞)
    (j : Fin 4) :
    let W h := fun r (χ : Fin 4 → Bool) (α : Fin 0 → Bool × Bool) =>
      nativeUVC3TopCoefficient L width hL hw top h M r χ α (.inr j)
    let mass := referenceUV_uvScalarSeries (q := 4) L κ γ
    mass (W M) ≤ referenceUV_uvNormScale (M : ℤ)*K₀ →
    (∀ k, lo < k → k ≤ M → mass (fun r χ α => W (k-1) r χ α - W k r χ α) ≤
      referenceUV_uvNormScale (k : ℤ)*K₁) →
    mass (W lo) ≤ referenceUV_uvNormScale (lo : ℤ)*(K₀+K₁) := by
  intro W mass hstart hinc
  refine Nat.decreasingInduction' (fun k hk hl ih => ?_) hlo ?_
  · have hstep := hinc (k+1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hstep
    have htri : mass (W k) ≤
        mass (fun r χ α => W k r χ α - W (k+1) r χ α) + mass (W (k+1)) := by
      simpa only [sub_add_cancel] using scalar_series_add_le L κ γ
        (fun r χ α => W k r χ α - W (k+1) r χ α) (W (k+1))
    have hτ : referenceUV_uvNormScale (k : ℤ) = 4*referenceUV_uvNormScale ((k+1 : ℕ) : ℤ) := by
      conv_lhs => rw [show (k : ℤ) = ((k+1 : ℕ) : ℤ)-1 by omega]
      exact referenceUV_uvNormScale_pred _
    refine htri.trans ((add_le_add hstep ih).trans ?_)
    rw [← mul_add, hτ]
    calc
      _ ≤ referenceUV_uvNormScale ((k+1 : ℕ) : ℤ)*(2*(K₀+K₁)) := by
        rw [two_mul]
        exact mul_le_mul' le_rfl (add_le_add (le_add_left le_rfl) le_rfl)
      _ = 2*(referenceUV_uvNormScale ((k+1 : ℕ) : ℤ)*(K₀+K₁)) := by ac_rfl
      _ ≤ 4*(referenceUV_uvNormScale ((k+1 : ℕ) : ℤ)*(K₀+K₁)) :=
        mul_le_mul' (by norm_num) le_rfl
      _ = _ := by rw [mul_assoc]
  · exact hstart.trans (mul_le_mul' le_rfl (le_add_right le_rfl))

/-- The attenuation at the common upper comparison level includes all
integer shells present only in the longer run. A bound on the two literal
partial top scalars and the absolute incoming field bounds suffice for
the `2^(-2*M)` four-source boundary term in the proof of Lemma 5.49 [`lem:gaussian-uv-input`]. -/
theorem nativeUVC3TopFourSourceBoundary_le_of_mass_and_partialTops
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hL₁ : 1 ≤ L)
    (top top' : NativeUVC3TopDilation) (M M' : ℕ) (hcut : M ≤ M')
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (κ ε ρ C : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    (hEdge : ∀ k, M < k → k ≤ M' → ∀ ω,
      (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M'+1) k ω κ z ∂volume) ≤
        ENNReal.ofReal (C*(2 : ℝ)^(-(k : ℤ)))) (γ B K : ℝ≥0∞) (j : Fin 4) :
    let lam := ENNReal.ofReal (C/1000)
    let τ (k : ℕ) := referenceUV_uvNormScale (k : ℤ)
    let W (t : NativeUVC3TopDilation) (k cut : ℕ) := fun r (χ : Fin 4 → Bool) (α : Fin 0 → Bool × Bool) =>
      nativeUVC3TopCoefficient L width hL hw t k cut r χ α (.inr j)
    let mass := referenceUV_uvScalarSeries (q := 4) L κ γ
    lam*B ≤ 1 →
    (∀ k, M < k → k ≤ M' → τ k*referenceUV_uvJointMass γ (referenceUV_sourceFugacity ρ (k : ℤ))
      (nativeUVC3TopSteinerInputMass L width hL hw top' M' k κ (referenceUV_fermionFugacity ε (k : ℤ))) ≤ B) →
    mass (W top M M) ≤ τ M*K → mass (W top' M' M') ≤ τ M'*K →
    mass (fun r χ α => W top' M M' r χ α - W top M M r χ α) ≤
      τ M*(2*K+ENNReal.ofReal (ρ⁻¹^4)*((1/32 : ℝ≥0∞)*B+lam*B^2/2)) := by
  intro lam τ W mass hB hM htop htop'
  let D := ENNReal.ofReal (ρ⁻¹^4)*((1/32 : ℝ≥0∞)*B+lam*B^2/2)
  have hprop : mass (W top' M M') ≤ τ M*(K+D) := by
    apply fourSourceSeries_at_depth_le L width hL hw top' M' M hcut κ γ K D j htop'
    intro k hMk hk
    exact fourSourceShell_le_of_mass L width hL hw hL₁ top' M' k (by omega) hk hv
      κ ε ρ C hκ hε hρ hC hsmall (hEdge k hMk hk) γ B j hB (hM k hMk hk)
  have htri : mass (fun r χ α => W top' M M' r χ α - W top M M r χ α) ≤
      mass (W top' M M') + mass (W top M M) := by
    simpa only [mass, ← sub_eq_add_neg, referenceUV_uvScalarSeries, VectorMeasure.variation_neg] using
      scalar_series_add_le L κ γ (W top' M M') (fun r χ α => -W top M M r χ α)
  refine htri.trans ((add_le_add hprop htop).trans_eq ?_)
  change τ M*(K+D)+τ M*K = τ M*(2*K+D)
  ring

end TiltedIsing.Impl.Reference
