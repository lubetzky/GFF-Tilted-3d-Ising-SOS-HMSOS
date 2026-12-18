-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopScalarDerivativeDifference
import TiltedIsing.Impl.Reference.NativeUVInputC3BareStart
import TiltedIsing.Impl.RG.ReferenceUVTorusBareEndpoint
import TiltedIsing.Impl.RG.ReferenceUVOrderConvolutionBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-! # Coupling-order bounds for the smoothed scalar on the C.3 band -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The difference of the two smoothed scalar coefficients is taken at
the level of signed measures, before taking variation and summing colours. -/
@[expose] noncomputable def nativeUVC3TopSmoothedScalarDifferenceOrderMass
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (top top' : NativeUVC3TopDilation) (h M M' : ℕ) (κ : ℝ) (r : ℕ) : ℝ≥0∞ :=
  ∑ χ : Fin 2 → Bool,
    let α : Fin 0 → Bool × Bool := Fin.elim0
    let U t n := nativeUVC3TopCoefficient L width hL hw t h n r χ α (.inr 1)
    nativeUVC3TopSmoothedScalarMass L κ (nativeUVTorusPotential L width hL hw) hv
      (U top M - U top' M')

/-- The colour-summed four-source input, pinned at the surviving source
in the coupling derivative. -/
@[expose] noncomputable def nativeUVC3TopFourSourceDifferenceOrderMass
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top top' : NativeUVC3TopDilation) (h M M' : ℕ) (κ : ℝ) (r : ℕ) : ℝ≥0∞ :=
  ∑ χ : Fin 4 → Bool,
    let α : Fin 0 → Bool × Bool := Fin.elim0
    let U t n := nativeUVC3TopCoefficient L width hL hw t h n r χ α (.inr 1)
    ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(U top M - U top' M').variation

/-- At unit upper dilation the empty band contributes no connected
coefficient with two or more bare insertions. -/
theorem nativeUVC3TopCoefficient_unit_emptyBand_zero_of_two_vertices
    {r q f : ℕ} (hrq : 2 ≤ r+q)
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (h : ℕ) (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    nativeUVC3TopCoefficient L width hL hw ⟨1, by norm_num⟩ h h r χ α j = 0 := by
  rw [nativeUVC3TopCoefficient_unit_emptyBand]
  exact referenceUV_torusCoefficient_emptyBand_zero_of_two_vertices hrq L hL _ hv χ α h h j

/-- Taking the second cutoff at the unit empty band gives the absolute
smoothed scalar mass at each coupling order. -/
theorem nativeUVC3TopSmoothedScalarDifferenceOrderMass_empty
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (top : NativeUVC3TopDilation) (h M : ℕ) (κ : ℝ) (r : ℕ) :
    nativeUVC3TopSmoothedScalarDifferenceOrderMass L width hL hw hv top ⟨1, by norm_num⟩ h M h κ r =
      ∑ χ : Fin 2 → Bool,
        nativeUVC3TopSmoothedScalarMass L κ (nativeUVTorusPotential L width hL hw) hv
          (nativeUVC3TopCoefficient L width hL hw top h M r χ
            (Fin.elim0 : Fin 0 → Bool × Bool) (.inr 1)) := by
  unfold nativeUVC3TopSmoothedScalarDifferenceOrderMass
  apply Finset.sum_congr rfl
  intro χ _
  dsimp only
  rw [nativeUVC3TopCoefficient_unit_emptyBand_zero_of_two_vertices (by omega) L width hL hw hv,
    sub_zero]

/-- The two-source equation gives a colour-summed convolution recurrence.
The two products retain the two possible positions of the signed difference. -/
theorem nativeUVC3TopSmoothedScalarDifferenceOrderMass_succ_le
    (r : ℕ) (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top top' : NativeUVC3TopDilation) (h M M' : ℕ) (hh : h ≤ M+1) (hh' : h ≤ M'+1)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (hev : ∀ z, nativeUVTorusPotential L width hL hw (-z) = nativeUVTorusPotential L width hL hw z)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖nativeUVTorusPotential L width hL hw z‖ ≤ C)
    (κ : ℝ) (hκ : 0 ≤ κ) :
    let v := nativeUVTorusPotential L width hL hw
    let V := ∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z ∂(volume.withDensityᵥ v).variation
    let d := nativeUVC3TopSmoothedScalarDifferenceOrderMass L width hL hw hv top top' h M M' κ
    let y (t : NativeUVC3TopDilation) (n : ℕ) := nativeUVC3TopSmoothedScalarDifferenceOrderMass
      L width hL hw hv t ⟨1, by norm_num⟩ h n h κ
    let T := nativeUVC3TopFourSourceDifferenceOrderMass L width hL hw top top' h M M' κ
    d (r+1) ≤ (576 * ENNReal.ofReal C * V) * T r +
      64 * ((∑ k ∈ Finset.range (r+1), d k * y top M (r-k)) +
        ∑ k ∈ Finset.range (r+1), y top' M' k * d (r-k)) := by
  classical
  intro v V d y T
  let α : Fin 0 → Bool × Bool := Fin.elim0
  let j : Fin 0 ⊕ Fin 2 := .inr 1
  let Y := nativeUVC3TopSmoothedScalarMass L κ v hv
  let U k t n (c : Fin 2 → Bool) := nativeUVC3TopCoefficient L width hL hw t h n k c α j
  let Z (c : Fin 4 → Bool) t n := nativeUVC3TopCoefficient L width hL hw t h n r c α (.inr 1)
  let mass (K : VectorMeasure ((Fin 0 ⊕ Fin 4) → ℝ × ℝ) ℂ) :=
    ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂K.variation
  let E := ∑ k ∈ Finset.range (r+1), (d k * y top M (r-k) + y top' M' k * d (r-k))
  have hpair (k l : ℕ) :
      (∑ c : Fin 2 → Bool, ∑ c' : Fin 2 → Bool,
        (Y (U k top M c - U k top' M' c) * Y (U l top M c') +
          Y (U k top' M' c) * Y (U l top M c' - U l top' M' c'))) =
        d k * y top M l + y top' M' k * d l := by
    unfold y
    rw [nativeUVC3TopSmoothedScalarDifferenceOrderMass_empty,
      nativeUVC3TopSmoothedScalarDifferenceOrderMass_empty]
    unfold d nativeUVC3TopSmoothedScalarDifferenceOrderMass
    simp only [Y, U, α, j, v]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have hχ (χ : Fin 2 → Bool) :
      Y (U (r+1) top M χ - U (r+1) top' M' χ) ≤
        144 * ENNReal.ofReal C * V * T r + 16*E := by
    let p := (Finset.univ.filter (fun i => χ i = true)).card
    let n := (Finset.univ.filter (fun i => χ i = false)).card
    let a := (2 : ℕ).choose p
    let χ' : Fin 4 → Bool := fun i => Fin.addCases χ (fun k : Fin 2 => decide (k = 0)) i
    let b := (4 : ℕ).choose (Finset.univ.filter fun i => χ' i = true).card
    have hp : p ≤ 2 := (Finset.card_filter_le _ _).trans_eq (by simp)
    have hn : n ≤ 2 := (Finset.card_filter_le _ _).trans_eq (by simp)
    have ha : 1 ≤ a := Nat.choose_pos hp
    have ha' : a ≤ 4 := Nat.choose_le_two_pow _ _
    have hb : b ≤ 16 := Nat.choose_le_two_pow _ _
    have hfactor : (1 : ℝ≥0∞) ≤ (↑(r+1 : ℕ) : ℝ≥0∞) * (a : ℝ≥0∞) :=
      (one_mul (1 : ℝ≥0∞)).ge.trans (mul_le_mul' (by exact_mod_cast (show 1 ≤ r+1 by omega))
        (by exact_mod_cast ha))
    have hbound' : ENNReal.ofReal ((p+1 : ℝ)*(n+1 : ℝ)*C) ≤ 9*ENNReal.ofReal C := by
      have hp' : (p : ℝ)+1 ≤ 3 := by exact_mod_cast (show p+1 ≤ 3 by omega)
      have hn' : (n : ℝ)+1 ≤ 3 := by exact_mod_cast (show n+1 ≤ 3 by omega)
      have hpn : (p+1 : ℝ)*(n+1 : ℝ) ≤ 9 := by
        calc
          _ ≤ (3 : ℝ)*3 := mul_le_mul hp' hn' (by positivity) (by norm_num)
          _ = _ := by norm_num
      exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hpn hC)).trans_eq
        (by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9)]; norm_num)
    have hT : mass (Z χ' top M - Z χ' top' M') ≤ T r :=
      Finset.single_le_sum (f := fun c => mass (Z c top M - Z c top' M'))
        (fun _ _ => zero_le) (Finset.mem_univ χ')
    have htrace : mass ((b : ℂ) • Z χ' top M - (b : ℂ) • Z χ' top' M') ≤ 16*T r := by
      unfold mass
      rw [← smul_sub, VectorMeasure.variation_smul, lintegral_smul_measure, Complex.nnnorm_natCast]
      exact mul_le_mul' (by exact_mod_cast hb) hT
    have H := nativeUVC3TopTwoSource_smoothedDerivativeDifference_le
      r L width hL hw top top' h M M' hh hh' hv hev C hC hbound κ hκ χ j
    dsimp only at H
    change (↑(r+1 : ℕ) : ℝ≥0∞) * a * Y (U (r+1) top M χ - U (r+1) top' M' χ) ≤
      ENNReal.ofReal ((p+1 : ℝ)*(n+1 : ℝ)*C) *
        mass ((b : ℂ) • Z χ' top M - (b : ℂ) • Z χ' top' M') * V +
      ((a : ℝ≥0∞)*4) * (∑ k ∈ Finset.range (r+1), ∑ c : Fin 2 → Bool, ∑ c' : Fin 2 → Bool,
        (Y (U k top M c - U k top' M' c) * Y (U (r-k) top M c') +
          Y (U k top' M' c) * Y (U (r-k) top M c' - U (r-k) top' M' c'))) at H
    simp_rw [hpair] at H
    refine (le_mul_of_one_le_left' hfactor).trans (H.trans (add_le_add ?_ ?_))
    · exact (mul_le_mul' (mul_le_mul' hbound' htrace) le_rfl).trans_eq (by ring)
    · have ha4 : (a : ℝ≥0∞)*4 ≤ 16 := calc
        _ ≤ (4 : ℝ≥0∞)*4 := mul_le_mul' (by exact_mod_cast ha') le_rfl
        _ = _ := by norm_num
      exact mul_le_mul' ha4 (le_refl E)
  change (∑ χ : Fin 2 → Bool, Y (U (r+1) top M χ - U (r+1) top' M' χ)) ≤ _
  calc
    _ ≤ ∑ _χ : Fin 2 → Bool, (144 * ENNReal.ofReal C * V * T r + 16*E) :=
      Finset.sum_le_sum fun χ _ => hχ χ
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul, Nat.reducePow, Nat.cast_ofNat, E, Finset.sum_add_distrib]
      ring

end TiltedIsing.Impl.Reference
