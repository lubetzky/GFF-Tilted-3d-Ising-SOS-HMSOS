-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3AnnularScalarSplitMass
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopScalarOrder
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import TiltedIsing.Impl.RG.ReferenceUVTorusScalarDerivativeMass
import Mathlib.Tactic

/-! # Coupling derivatives of the raw and half-smoothed scalar kernels -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem scalarDerivative_mass_le
    (L : ℝ) [Fact (0 < L)] (κ : ℝ) {X : Type*} [MeasurableSpace X]
    (S : VectorMeasure X ℂ →ₗ[ℂ] VectorMeasure (ReferenceUVSquareTorus L) ℂ)
    (a r : ℕ) (ha : 1 ≤ a) (ha' : a ≤ 4)
    (B P T : VectorMeasure X ℂ)
    (he : ((↑(r+1) : ℂ)*(a : ℂ)) • B = T + ((a : ℂ)*4) • P) :
    let mass V := packet7C3ScalarEdgeMass L κ (S V)
    mass B ≤ mass T + 16 * mass P := by
  intro mass
  have hs (c : ℂ) (U : VectorMeasure X ℂ) : mass (c • U) = ‖c‖ₑ * mass U := by
    unfold mass packet7C3ScalarEdgeMass
    rw [map_smul, VectorMeasure.variation_smul, lintegral_smul_measure]
    rfl
  have hadd : mass (T + ((a : ℂ)*4) • P) ≤ mass T + mass (((a : ℂ)*4) • P) := by
    unfold mass packet7C3ScalarEdgeMass
    rw [map_add]
    exact (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans_eq (lintegral_add_measure _ _ _)
  have hcast (n : ℕ) : ‖(n : ℂ)‖ₑ = n := by
    rw [← ofReal_norm, Complex.norm_natCast, ENNReal.ofReal_natCast]
  have hb : 1 ≤ ‖(↑(r+1) : ℂ)*(a : ℂ)‖ₑ := by
    rw [enorm_mul, hcast, hcast]
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ r+1 by omega)) (by exact_mod_cast ha)
  have hc : ‖(a : ℂ)*4‖ₑ ≤ 16 := by
    rw [enorm_mul, hcast, show (4 : ℂ) = (↑(4 : ℕ) : ℂ) by rfl, hcast]
    exact (mul_le_mul' (show (a : ℝ≥0∞) ≤ 4 by exact_mod_cast ha') le_rfl).trans (by norm_num)
  calc
    _ ≤ mass (((↑(r+1) : ℂ)*(a : ℂ)) • B) := by
      rw [hs]
      exact le_mul_of_one_le_left' hb
    _ ≤ mass T + mass (((a : ℂ)*4) • P) := he ▸ hadd
    _ ≤ _ := by rw [hs]; exact add_le_add le_rfl (mul_le_mul' hc le_rfl)

/-- The unsubtracted raw order is only needed for the interacting part
of the scalar. The half-smoothed recurrence uses the ordinary smoothed
norm on the reflected second input. -/
theorem nativeUVC3TopTwoSource_halfVariance_derivativeDifference_le
    (r : ℕ) (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hside : 1 ≤ L)
    (top top' : NativeUVC3TopDilation) (h M M' : ℕ) (hh : h ≤ M+1) (hh' : h ≤ M'+1)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (hev : ∀ z, nativeUVTorusPotential L width hL hw (-z) = nativeUVTorusPotential L width hL hw z)
    (hu : Continuous (nativeUVTorusPotential L (width / Real.sqrt 2) hL (div_pos hw (by positivity))))
    (heu : ∀ z, nativeUVTorusPotential L (width / Real.sqrt 2) hL (div_pos hw (by positivity)) (-z) =
      nativeUVTorusPotential L (width / Real.sqrt 2) hL (div_pos hw (by positivity)) z)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖nativeUVTorusPotential L width hL hw z‖ ≤ C)
    (κ : ℝ) (hκ : 0 ≤ κ) (χ : Fin 2 → Bool) :
    let v := nativeUVTorusPotential L width hL hw
    let u := nativeUVTorusPotential L (width / Real.sqrt 2) hL (div_pos hw (by positivity))
    let q := (volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ u
    let H := nativeUVC3TopSmoothedScalarMass L κ u hu
    let Y := nativeUVC3TopSmoothedScalarMass L κ v hv
    let U k t n (c : Fin 2 → Bool) := nativeUVC3TopCoefficient L width hL hw t h n k c
      (Fin.elim0 : Fin 0 → Bool × Bool) (.inr 1)
    let F (A : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ → ℝ≥0∞) k l :=
      ∑ c : Fin 2 → Bool, ∑ d : Fin 2 → Bool,
        (H (U k top M c - U k top' M' c) * A (U l top M d) +
          H (U k top' M' c) * A (U l top M d - U l top' M' d))
    let B t n := nativeUVC3TopCoefficient L width hL hw t h n (r+1) χ
      (Fin.elim0 : Fin 0 → Bool × Bool) (.inr 1)
    let Z := nativeUVC3TopFourSourceDifferenceOrderMass L width hL hw top top' h M M' κ r
    let A := 144 * ENNReal.ofReal C * Z
    packet7C3ScalarEdgeMass L κ ((B top M - B top' M').map (referenceUV_torusScalarDisplacement L)) ≤
      A + 16 * ∑ k ∈ Finset.range (r+1), F H k (r-k) ∧
    H (B top M - B top' M') ≤ A * packet7C3ScalarEdgeMass L κ q +
      16 * ∑ k ∈ Finset.range (r+1), F Y k (r-k) := by
  classical
  intro v u q H Y U F B Z A
  let j : Fin 0 ⊕ Fin 2 := .inr 1
  let α : Fin 0 → Bool × Bool := Fin.elim0
  let p := (Finset.univ.filter (fun i => χ i = true)).card
  let n := (Finset.univ.filter (fun i => χ i = false)).card
  let a := (2 : ℕ).choose p
  let χ' : Fin 4 → Bool := fun i => Fin.addCases χ (fun k : Fin 2 => decide (k = 0)) i
  let b := (4 : ℕ).choose (Finset.univ.filter fun i => χ' i = true).card
  let S t M := nativeUVC3TopCoefficient L width hL hw t h M r χ' α (referenceUV_keepSourcePair j)
  let T := referenceUV_torusSourcePairTrace L v χ j
  let P t n := nativeUVC3TopPinnedSourceSplitProduct (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1)
    r L width hL hw t h n χ α j
  have hp : p ≤ 2 := (Finset.card_filter_le _ _).trans_eq (by simp)
  have hn : n ≤ 2 := (Finset.card_filter_le _ _).trans_eq (by simp)
  have ha : 1 ≤ a := Nat.choose_pos hp
  have ha' : a ≤ 4 := Nat.choose_le_two_pow _ _
  have hb : b ≤ 16 := Nat.choose_le_two_pow _ _
  have hS t n : IsFiniteMeasure (S t n).variation := by
    have : Nonempty (Fin (r+4)) := ⟨⟨0, by omega⟩⟩
    exact topCoefficient_finiteVariation L hL width hw hv t h n χ' α (referenceUV_keepSourcePair j)
  have := hS top M
  have := hS top' M'
  let V := (b : ℂ) • S top M - (b : ℂ) • S top' M'
  have : IsFiniteMeasure ((b : ℂ) • S top M).variation := by rw [VectorMeasure.variation_smul]; infer_instance
  have : IsFiniteMeasure ((b : ℂ) • S top' M').variation := by rw [VectorMeasure.variation_smul]; infer_instance
  have : IsFiniteMeasure V.variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hd t n (hn : h ≤ n+1) :
      ((↑(r+1) : ℂ)*(a : ℂ)) • B t n = T ((b : ℂ) • S t n) + ((a : ℂ)*4) • P t n := by
    rw [← smul_smul]
    exact nativeUVC3TopTwoSource_couplingDerivative r L width hL hw t h n hn hv hev χ α j
  have htrace := referenceUV_torusSourcePairTrace_sub L v hv χ j ((b : ℂ) • S top M) ((b : ℂ) • S top' M')
  have he : ((↑(r+1) : ℂ)*(a : ℂ)) • (B top M-B top' M') = T V + ((a : ℂ)*4) • (P top M-P top' M') := by
    have e := congrArg₂ (· - ·) (hd top M hh) (hd top' M' hh')
    rw [add_sub_add_comm, ← smul_sub, ← smul_sub] at e
    change T V = T ((b : ℂ) • S top M) - T ((b : ℂ) • S top' M') at htrace
    rw [htrace]
    exact e
  let D := referenceUV_torusScalarDisplacement L
  let E := fun (W : VectorMeasure ((Fin 0 ⊕ Fin 4) → ℝ × ℝ) ℂ) =>
    ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂W.variation
  have hB' : E (S top M-S top' M') ≤ Z := by
    change E (nativeUVC3TopCoefficient L width hL hw top h M r χ' α (referenceUV_keepSourcePair j) -
      nativeUVC3TopCoefficient L width hL hw top' h M' r χ' α (referenceUV_keepSourcePair j)) ≤ _
    have hj : referenceUV_keepSourcePair j = (.inr 1 : Fin 0 ⊕ Fin 4) := rfl
    rw [hj]
    exact Finset.single_le_sum (f := fun c => E (nativeUVC3TopCoefficient L width hL hw top h M r c α (.inr 1) -
      nativeUVC3TopCoefficient L width hL hw top' h M' r c α (.inr 1)))
      (fun _ _ => zero_le) (Finset.mem_univ χ')
  have hV : E V ≤ 16 * Z := by
    unfold E V
    rw [← smul_sub, VectorMeasure.variation_smul, lintegral_smul_measure, Complex.nnnorm_natCast]
    exact mul_le_mul' (by exact_mod_cast hb) hB'
  have hbound' : ENNReal.ofReal ((p+1 : ℝ)*(n+1 : ℝ)*C) ≤ 9*ENNReal.ofReal C := by
    have hp' : (p : ℝ)+1 ≤ 3 := by exact_mod_cast (show p+1 ≤ 3 by omega)
    have hn' : (n : ℝ)+1 ≤ 3 := by exact_mod_cast (show n+1 ≤ 3 by omega)
    have hpn : (p+1 : ℝ)*(n+1 : ℝ) ≤ 9 := by nlinarith [mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hn')]
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hpn hC)).trans_eq
      (by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9)]; norm_num)
  have hraw : packet7C3ScalarEdgeMass L κ ((T V).map D) ≤ A :=
    (referenceUV_torusScalarDisplacement_weightedVariation_le L κ _).trans
      ((referenceUV_torusSourcePairTrace_steinerVariation_le L v hv C hC hbound χ j κ hκ V).trans
        ((mul_le_mul' hbound' hV).trans_eq (by unfold A; ring)))
  have : IsFiniteMeasure (T V).variation := referenceUV_torusSourcePairTrace_finiteVariation L v hv χ j V
  have : IsFiniteMeasure q.variation := referenceUV_torusContinuousDensity_finiteVariation L u hu
  have hhalf : H (T V) ≤ A * packet7C3ScalarEdgeMass L κ q :=
    (referenceUV_torusScalarConvolution_weightedVariation_le L κ hκ ((T V).map D) q).trans
      (mul_le_mul' hraw le_rfl)
  obtain ⟨hPh,hPq⟩ := nativeUVC3TopScalarSplitProduct_difference_halfVariance_le r L width hL hw hside
    top top' h M M' hv hu heu κ hκ χ α j
  have h₁ := scalarDerivative_mass_le L κ (VectorMeasure.mapₗ D) a r ha ha' _ _ _ he
  have h₂ := scalarDerivative_mass_le L κ (referenceUV_torusScalarSmoothDisplacement L q) a r ha ha' _ _ _ he
  exact ⟨h₁.trans (add_le_add hraw (mul_le_mul' le_rfl hPh)),
    h₂.trans (add_le_add hhalf (mul_le_mul' le_rfl hPq))⟩

end TiltedIsing.Impl.Reference
