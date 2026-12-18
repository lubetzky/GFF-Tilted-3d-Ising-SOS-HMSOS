-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarMatchingCutoff
import TiltedIsing.Impl.RG.ReferencePlanarIncomingMass
import TiltedIsing.Impl.RG.ReferencePlanarWidthEndpointUniform
import TiltedIsing.Impl.RG.ReferenceUVTorusEndpointLimit
import TiltedIsing.Impl.RG.ReferencePlanarWeightMonotone
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkDegreeSum
import Mathlib.Tactic

/-! # Geometric degree and order reserves for the matching-scale defect -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- At the matching scale the source-free square torus ultraviolet
limit differs from the wrapped planar ultraviolet limit by a
stretched exponentially small weighted variation at every positive
even degree and coupling order. A single geometric reserve controls
both the defect and the cutoff error before the side and the orders
are chosen. -/
theorem referencePlanar_p115_matchingCoefficient_geometricBounds
    (w : ℝ) (hw : 0 < w) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ δ > 0, ∃ d > 0, ∃ γ > 0, ∃ ξ > 0, ∃ A ≥ 0, ∃ B ≥ 0,
    ∀ (r f : ℕ) (hf : 2 ≤ f ∧ Even f) (R : ℝ) (hR : 0 < R) (_hR₁ : 1 ≤ R) (_hL₁ : 1 ≤ w*R) (_hstop : cstar ≤ w*R)
      (α : Fin f → Bool × Bool),
    let L := w*R
    let hL := mul_pos hw hR
    letI : Fact (0 < L) := ⟨hL⟩
    letI : Fact (0 < 1*L) := ⟨mul_pos zero_lt_one hL⟩
    let v := referencePlanar_widthTorusPotential R w hR hw
    let χ : Fin 0 → Bool := Fin.elim0
    let j : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by have := hf.1; omega⟩
    let wrap := referenceUV_wrappedCoefficientReanchor L j
    let T (N : ℕ) := referenceUV_torusCoefficient (r := r) L hL v χ α N 0 N j
    let P (N : ℕ) := referencePlanar_widthCoefficient (r := r) w χ α 0 N j
    let mass (μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :=
      ∫⁻ x, referenceUV_torusSteinerWeight (1*L) δ (fun i => (1 : ℝ) • x i) ∂μ.variation
    ∃ Tlim Plim : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
      (∀ N : ℕ, mass (Tlim - T N) +
        (∫⁻ x, referencePlanar_steinerWeight δ x ∂(P N - Plim).variation) ≤
          ENNReal.ofReal ((A/(γ^r * ξ⁻¹^f))*(3/4 : ℝ)^N)) ∧
      mass (Tlim - wrap Plim) ≤ ENNReal.ofReal ((B/(γ^r * ξ⁻¹^f)) * Real.exp (-d*√L)) := by
  classical
  let ε₀ : ℝ := 1/(64*Real.sqrt 1000)
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  have hsmall : Real.sqrt 1000 * ε₀ ≤ 1/64 := by
    dsimp [ε₀]
    apply le_of_eq
    field_simp
  obtain ⟨κP, ρP, γP, BP, hκP, hρP, hγP, hBP, HP⟩ :=
    referencePlanar_widthEndpointCoefficient_limit w hw ε₀ hε₀ hsmall
  obtain ⟨κT, hκT, HT⟩ := referencePlanar_widthTorusComparison w hw
  obtain ⟨ρT, hρT, γT, hγT, KT, hKT, dT, hdT, HT⟩ := HT ε₀ hε₀ hsmall
  obtain ⟨ε,hε,δ₀,hδ₀,γ₀,hγ₀,C,hC,C',hC',d,hd,H⟩ :=
    referencePlanar_p115_matchingCoefficient_le_of_cutoffLimits w hw cstar hcstar
  let δ := min δ₀ (min κP κT)
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hκP hκT)
  have hδP : δ ≤ κP := (min_le_right _ _).trans (min_le_left _ _)
  have hδT : δ ≤ κT := (min_le_right _ _).trans (min_le_right _ _)
  let γ := min γ₀ (min γT γP)
  let ξ := max ε ε₀
  have hγ : 0 < γ := lt_min hγ₀ (lt_min hγT hγP)
  have hξ : 0 < ξ := hε.trans_le (le_max_left _ _)
  let A := 8 * (KT+dT+BP.toReal)
  let B := C' * (A+C)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨δ,hδ,d,hd,γ,hγ,ξ,hξ,A,hA,B,hB,?_⟩
  intro r f hf
  let p (γ' ε' : ℝ) := γ'^r * ε'⁻¹^f
  have hp (γ' ε' : ℝ) (hγ' : 0 < γ') (hε' : 0 < ε') : 0 < p γ' ε' := by
    dsimp [p]
    positivity
  have hpow (γ' ε' : ℝ) (hγ' : γ ≤ γ') (hε' : 0 < ε')
      (hεξ : ε' ≤ ξ) : p γ ξ ≤ p γ' ε' := by
    dsimp [p]
    exact mul_le_mul (pow_le_pow_left₀ hγ.le hγ' _) (pow_le_pow_left₀
      (by positivity) ((inv_le_inv₀ hξ hε').mpr hεξ) _) (by positivity) (pow_nonneg (hγ.le.trans hγ') _)
  have hpref (γ' ε' : ℝ) (hγ' : 0 < γ') (hε' : 0 < ε') :
      ((ENNReal.ofReal γ')^r * (ENNReal.ofReal ε'⁻¹)^f)⁻¹ =
        ENNReal.ofReal ((p γ' ε')⁻¹) := by
    rw [← ENNReal.ofReal_pow hγ'.le, ← ENNReal.ofReal_pow (by positivity : 0 ≤ ε'⁻¹),
      ← ENNReal.ofReal_mul (pow_nonneg hγ'.le _), ENNReal.ofReal_inv_of_pos (hp _ _ hγ' hε')]
  have hG : (1-3/4 : ℝ≥0∞)⁻¹ = 4 := by
    rw [show (3/4 : ℝ≥0∞) = ENNReal.ofReal (3/4 : ℝ) by norm_num [ENNReal.ofReal_div_of_pos],
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  let BT := ENNReal.ofReal (KT+dT)
  let AT := 8*(KT+dT) / p γ ξ
  let AP := 8*BP.toReal / p γ ξ
  have hAT : 0 ≤ AT := by dsimp [AT]; positivity
  have hAP : 0 ≤ AP := by dsimp [AP]; positivity
  have hATAP : AT+AP = A / p γ ξ := by dsimp [AT, AP, A]; ring
  have hTfactor : 2 * BT * (1-3/4 : ℝ≥0∞)⁻¹ *
      ((ENNReal.ofReal γT)^r * (ENNReal.ofReal ε₀⁻¹)^f)⁻¹ ≤ ENNReal.ofReal AT := by
    rw [hG, hpref _ _ hγT hε₀]
    have h8 : (2 : ℝ≥0∞) * 4 = ENNReal.ofReal 8 := by norm_num
    calc
      _ = ENNReal.ofReal ((8*(KT+dT)) / p γT ε₀) := by
        rw [show 2*BT*4 = 2*4*BT by ac_rfl, h8, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by positivity)
        (hp _ _ hγ hξ) (hpow _ _ (min_le_right _ _ |>.trans (min_le_left _ _)) hε₀
          (le_max_right _ _)))
  have hPfactor : 2 * BP * (1-3/4 : ℝ≥0∞)⁻¹ *
      ((ENNReal.ofReal γP)^r * (ENNReal.ofReal ε₀⁻¹)^f)⁻¹ ≤ ENNReal.ofReal AP := by
    rw [hG, hpref _ _ hγP hε₀]
    have h8 : (2 : ℝ≥0∞) * 4 = ENNReal.ofReal 8 := by norm_num
    calc
      _ = ENNReal.ofReal ((8*BP.toReal) / p γP ε₀) := by
        rw [show 2*BP*4 = 2*4*BP by ac_rfl, h8, ← ENNReal.ofReal_toReal hBP,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv,
          ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by positivity)
        (hp _ _ hγ hξ) (hpow _ _ (min_le_right _ _ |>.trans (min_le_right _ _)) hε₀
          (le_max_right _ _)))
  intro R hR hR₁ hL₁ hstop α L hL v χ j wrap T P mass
  letI : Fact (0 < R) := ⟨hR⟩
  letI : Fact (0 < L) := ⟨hL⟩
  letI : Fact (0 < 1*L) := ⟨mul_pos zero_lt_one hL⟩
  letI : Nonempty (Fin f ⊕ Fin 0) := ⟨j⟩
  have hAbs (N : ℕ) : referenceUV_uvNormScale 0 * referenceUV_uvJointMass (ENNReal.ofReal γT)
      (referenceUV_sourceFugacity ρT 0)
      (referenceUV_torusSteinerInputMass L hL v N 0 N κT (referenceUV_fermionFugacity ε₀ 0)) ≤ BT :=
    ((HT R hR hR₁ hL₁ N γT hγT.le le_rfl).1 0 N le_rfl (by simp)).2
  have hΔ (N : ℕ) :
      referenceUV_torusNormalizedCutoffDifference L hL (N+1) 0 (N+1) N v κT ε₀ ρT (ENNReal.ofReal γT) ≤
        2*BT*(3/4 : ℝ≥0∞)^N := by
    have H := (HT R hR hR₁ hL₁ (N+1) γT hγT.le le_rfl).2 0 N 1 le_rfl (by simp)
    refine H.trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) * (KT+dT)),
      ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 3/4)]
    norm_num [BT, ENNReal.ofReal_div_of_pos]
  obtain ⟨Tlim, _, hTlim⟩ := referenceUV_torusEndpointCoefficient_limit hf L hL v κT ε₀ ρT
    hκT.le hε₀ hρT (ENNReal.ofReal γT) BT (ne_of_gt (ENNReal.ofReal_pos.mpr hγT))
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hAbs hΔ r χ α
  obtain ⟨Plim, _, hPlim⟩ := HP f 0 hf r χ α
  have hT₁ (N : ℕ) : mass (Tlim - T N) ≤ ENNReal.ofReal AT * (3/4 : ℝ≥0∞)^N := by
    have H := hTlim N
    dsimp only at H
    simp only [pow_zero, mul_one] at H
    change (∫⁻ x, referenceUV_torusSteinerWeight L κT x ∂(Tlim-T N).variation) ≤ _ at H
    apply (lintegral_mono (fun x => ?_)).trans (H.trans ((by ac_rfl : _ = _).trans_le (mul_le_mul' hTfactor le_rfl)))
    simpa only [one_mul, one_smul] using referenceTorus_torusSteinerWeight_mono L hδT x
  have hP₁ (N : ℕ) :
      (∫⁻ x, referencePlanar_steinerWeight δ x ∂(P N - Plim).variation) ≤ ENNReal.ofReal AP * (3/4 : ℝ≥0∞)^N := by
    have H := hPlim N
    simp only [pow_zero, mul_one] at H
    rw [← neg_sub, VectorMeasure.variation_neg]
    exact (lintegral_mono (referencePlanar_steinerWeight_mono_parameter κP δ hδP)).trans
      (H.trans ((by ac_rfl : _ = _).trans_le (mul_le_mul' hPfactor le_rfl)))
  have hCut (N : ℕ) : mass (Tlim - T N) +
      (∫⁻ x, referencePlanar_steinerWeight δ x ∂(P N - Plim).variation) ≤
        ENNReal.ofReal ((A / p γ ξ)*(3/4 : ℝ)^N) := by
    refine (add_le_add (hT₁ N) (hP₁ N)).trans_eq ?_
    rw [← add_mul, ← ENNReal.ofReal_add hAT hAP, hATAP,
      ENNReal.ofReal_mul (div_nonneg hA (hp _ _ hγ hξ).le),
      ENNReal.ofReal_pow (by norm_num)]
    norm_num [ENNReal.ofReal_div_of_pos]
  refine ⟨Tlim,Plim,hCut,?_⟩
  have hbase := H R hR hR₁ hL₁ hstop γ hγ (min_le_left _ _) δ (min_le_left _ _) r f hf α
    Tlim Plim (A / p γ ξ) (div_nonneg hA (hp _ _ hγ hξ).le)
    (fun N => (add_le_add le_rfl
      ((referencePlanar_p115_wrapped_weightedMass_le L 1 δ hδ.le j (P N - Plim)).trans_eq
        (by simp only [one_smul]))).trans (hCut N))
  refine hbase.trans (ENNReal.ofReal_le_ofReal ?_)
  have hterm : C / p γ ε ≤ C / p γ ξ :=
    div_le_div_of_nonneg_left hC (hp _ _ hγ hξ) (hpow _ _ le_rfl hε (le_max_left _ _))
  calc
    _ ≤ C' * (A / p γ ξ + C / p γ ξ) * Real.exp (-d*√L) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl hterm) hC'.le)
        (Real.exp_nonneg _)
    _ = _ := by dsimp only [B, p]; ring

end TiltedIsing.Impl.RG
