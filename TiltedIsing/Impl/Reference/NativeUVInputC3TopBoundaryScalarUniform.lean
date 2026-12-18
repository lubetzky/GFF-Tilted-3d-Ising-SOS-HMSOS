-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopScalarBoundary
import TiltedIsing.Impl.Reference.NativeUVInputC3TopOneSourceVanishing
import TiltedIsing.Impl.Reference.NativeUVInputC3TopScalarOrder
import TiltedIsing.Impl.Reference.NativeUVInputC3TopVacuumShell
import TiltedIsing.Impl.Reference.NativeUVInputCompactGaussian
import TiltedIsing.Impl.Reference.NativeUVInputTreeWeightComparison
import Mathlib.Tactic

/-! # Uniform scalar bounds at the transported upper cutoff

Lemma 5.49 [`lem:gaussian-uv-input`]. At the partial upper shell the two-mark bound also
controls the vacuum trace. The one-mark density vanishes by parity.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem upperShell_scale (M m : ℕ) (Y C : ℝ) (hY : 0 ≤ Y) (hC : 2 ≤ C) :
    ((2 : ℝ)^M)^2 / ((2 : ℝ)^M)^m * (2*Y^m) ≤
      C*(2*Y)^m*(2 : ℝ)^((↑(M+1) : ℤ)*(2-(m : ℤ))) := by
  let δ : ℤ := 2-(m : ℤ)
  have he : ((2 : ℝ)^M)^2 / ((2 : ℝ)^M)^m =
      (2 : ℝ)^((M : ℤ)*δ) := by
    rw [zpow_mul, zpow_natCast]
    unfold δ
    rw [zpow_sub₀ (by positivity), zpow_natCast]
    norm_num
  have hadd : (M : ℤ)*δ = (↑(M+1) : ℤ)*δ + ((m : ℤ)-2) := by
    push_cast
    unfold δ
    ring
  have hpow : (2 : ℝ)^((m : ℤ)-2) ≤ (2 : ℝ)^m := by
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  rw [he, hadd, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  change _ ≤ C*(2*Y)^m*(2 : ℝ)^((↑(M+1) : ℤ)*δ)
  calc
    _ ≤ ((2 : ℝ)^((↑(M+1) : ℤ)*δ)*(2 : ℝ)^m)*(C*Y^m) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity))
        (mul_le_mul_of_nonneg_right hC (by positivity)) (by positivity) (by positivity)
    _ = _ := by rw [mul_pow]; ring

private theorem upperShell_vacuum_le (L w : ℝ) [Fact (0 < L)]
    (hL : 0 < L) (hw : 0 < w) (top : NativeUVC3TopDilation) (M : ℕ)
    (κ A : ℝ) (hκ : 0 ≤ κ)
    (hv : Continuous (nativeUVTorusPotential L w hL hw))
    (he : ∀ z, nativeUVTorusPotential L w hL hw (-z) = nativeUVTorusPotential L w hL hw z)
    (hb : ∀ z, ‖nativeUVTorusPotential L w hL hw z‖ ≤ A)
    (γ B : ℝ≥0∞)
    (htwo : referenceUV_uvScalarSeries L κ γ (fun r χ α =>
      nativeUVC3TopCoefficient L w hL hw top M M r χ α (.inr (1 : Fin 2))) ≤ B) :
    (∑' r, γ^r * nativeUVC3TopScalarShellMass L w hL hw top κ (M+1) M 0 r) ≤
      2 * ENNReal.ofReal A * γ * B := by
  apply nativeUVC3TopVacuumShellSeries_le_of_twoSource L w hL hw top (M+1) M
    le_rfl κ A hκ hv he hb γ B
  simp only [ite_true, min_eq_right (Nat.le_succ M), Nat.add_sub_cancel]
  refine (ENNReal.tsum_le_tsum fun r => mul_le_mul' le_rfl ?_).trans htwo
  let slots : Nonempty (Fin 0 ⊕ Fin 2) := ⟨.inr 1⟩
  unfold nativeUVFamilyMass
  apply Finset.sum_le_sum
  intro χ _
  apply Finset.sum_le_sum
  intro α _
  dsimp only
  rw [nativeUVC3TopCoefficient_unit_emptyBand_zero_of_two_vertices
    (r := r) (by omega : 2 ≤ r+2) L w hL hw hv M χ α (.inr 1), sub_zero]
  exact lintegral_mono (nativeUVWeight_le_torusSteinerWeight L κ hκ)

/-- Every scalar degree has the engineering bound on the partial top
shell, uniformly over the compact width family and every permitted upper
dilation. The constant for the vacuum uses the per-area trace. -/
theorem nativeUVC3TopScalarShellMass_boundary_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ κ > 0, ∃ b > 0, ∃ γ > 0, ∃ C > 0,
      ∀ (w : ℝ) (hw : w ∈ K) (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
      ∀ (top : NativeUVC3TopDilation) (M m : ℕ),
        (∑' r, (ENNReal.ofReal γ)^r *
          nativeUVC3TopScalarShellMass L w hL (hpos hw) top κ (M+1) M m r) ≤
          ENNReal.ofReal (C*b⁻¹^m*(2 : ℝ)^((↑(M+1) : ℤ)*(2-(m : ℤ)))) := by
  obtain ⟨κf,Cf,hκf,hCf,hf⟩ := nativeUVC3TopShellEdgeMass_le false
  obtain ⟨κt,Ct,hκt,hCt,ht⟩ := nativeUVC3TopShellEdgeMass_le true
  let κ := min κf κt
  let C := max Cf Ct
  have hκ : 0 < κ := lt_min hκf hκt
  have hC : 0 < C := hCf.trans_le (le_max_left _ _)
  obtain ⟨vInf,V,_,hvInf,hV,_,hPotential⟩ :=
    nativeUVTorusPotential_uniformBounds_on_compact K hK hpos κ hκ.le
  let B := 4*Real.sqrt 1700
  let D := max 1 (C/1700)
  let Y := 2*D*B^2
  let Q := D*V*B^4
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  have hB : 0 < B := by unfold B; positivity
  have hY : 0 < Y := by unfold Y; positivity
  have hQ : 0 ≤ Q := by unfold Q; positivity
  let γ := (2*(1+Q))⁻¹
  have hγ : 0 < γ := by unfold γ; positivity
  have hsmall : ENNReal.ofReal (γ*Q) ≤ 1/2 := by
    rw [show (1/2 : ℝ≥0∞) = ENNReal.ofReal (1/2 : ℝ) by
      norm_num [ENNReal.ofReal_div_of_pos]]
    apply ENNReal.ofReal_le_ofReal
    unfold γ
    rw [mul_comm, ← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  let b := (2*Y)⁻¹
  have hb : 0 < b := by unfold b; positivity
  let A := 2+4*vInf*γ*Y^2
  have hA : 2 ≤ A := by unfold A; exact le_add_of_nonneg_right (by positivity)
  refine ⟨κ,hκ,b,hb,γ,hγ,A,(by linarith),?_⟩
  intro w hw L _ hL hside top M m
  let t : ℝ := 2^M
  have hline (ω : Bool) :
      (∫⁻ z, nativeUVC3TopShellEdgeMass L hL top M ω κ z ∂volume) ≤ ENNReal.ofReal (C*t⁻¹) := by
    have hbnd {a : ℝ} (ha : a ≤ C) :
        ENNReal.ofReal (a*((2 : ℝ)^(M+1))⁻¹) ≤ ENNReal.ofReal (C*t⁻¹) := by
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul_of_nonneg_right ha (by positivity)).trans ?_
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀
        (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ M))) hC.le
    cases ω
    · exact (hf L hL top M κ hside (min_le_left _ _)).trans (hbnd (le_max_left _ _))
    · exact (ht L hL top M κ hside (min_le_right _ _)).trans (hbnd (le_max_right _ _))
  have hp := hPotential w hw L hL hside
  have hpositive (n : ℕ) (hn : 2 ≤ n) :
      (∑' r, (ENNReal.ofReal γ)^r *
        nativeUVC3TopScalarShellMass L w hL (hpos hw) top κ (M+1) M n r) ≤
        ENNReal.ofReal (t^2/t^n*(2*Y^n)) := by
    have hs := nativeUVC3TopScalarShellMass_boundary_le_of_shellBudget L w hL hside
      (hpos hw) top M n hn κ C V γ hκ.le hC.le hV hγ.le hp.continuous hp.even hp.variation
      hline hsmall
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ t^2/t^n),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_pow hY.le]
    exact hs
  rcases m with _ | m
  · have htwo := nativeUVC3Top_sourceSeries_le L w hL hside (hpos hw) top M 2 le_rfl 1
      κ C V γ hκ.le hC.le hV hγ.le hp.continuous hp.even hp.variation hline hsmall
    have hmoney : ENNReal.ofReal (t^2/t^2)*(2*(ENNReal.ofReal Y)^2) =
        ENNReal.ofReal (2*Y^2) := by
      rw [div_self (by positivity : t^2 ≠ 0), ENNReal.ofReal_one, one_mul,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_ofNat, ENNReal.ofReal_pow hY.le]
    refine (upperShell_vacuum_le L w hL (hpos hw) top M κ vInf hκ.le
      hp.continuous hp.even hp.supNorm (ENNReal.ofReal γ) _ (htwo.trans_eq hmoney)).trans ?_
    simp only [pow_zero, mul_one, Nat.cast_zero, sub_zero]
    have he : (2 : ℝ≥0∞)*ENNReal.ofReal vInf*ENNReal.ofReal γ*ENNReal.ofReal (2*Y^2) =
        ENNReal.ofReal (4*vInf*γ*Y^2) := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 4*vInf*γ),
        ENNReal.ofReal_mul (by positivity : 0 ≤ 4*vInf)]
      simp only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat]
      ring
    rw [he]
    apply ENNReal.ofReal_le_ofReal
    refine (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) :
      4*vInf*γ*Y^2 ≤ A).trans ?_
    exact le_mul_of_one_le_right (by linarith) (one_le_zpow₀ one_le_two (by positivity))
  · rcases m with _ | m
    · have hz (r : ℕ) : nativeUVC3TopScalarShellMass L w hL (hpos hw) top κ (M+1) M 1 r = 0 := by
        unfold nativeUVC3TopScalarShellMass
        simp only [zero_lt_one, dite_true, nativeUVFamilyMass,
          nativeUVC3TopCoefficient_oneSourceScalar_eq_zero L w hL (hpos hw) hside, sub_zero,
          VectorMeasure.variation_zero, lintegral_zero_measure, Finset.sum_const_zero]
      simp only [hz, mul_zero, tsum_zero, zero_le]
    · refine (hpositive (m+1+1) (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
      simpa only [b, inv_inv] using upperShell_scale M (m+1+1) Y A hY.le hA

end TiltedIsing.Impl.Reference
