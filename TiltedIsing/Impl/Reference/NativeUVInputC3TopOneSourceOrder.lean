-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopScalarOrder
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopOneSourceDerivativeDifference
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopFreeMarkedMass
public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellBlockDifferenceDegrees
public import TiltedIsing.Impl.RG.ReferenceUVTorusOneSourceScaleBudget
import TiltedIsing.Impl.Reference.NativeUVInputC3BareStart
import TiltedIsing.Impl.RG.ReferenceUVOrderConvolutionBounds
import TiltedIsing.Impl.RG.ReferenceUVTorusBareSourceNorm
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-! # Coupling-order bounds for the marked quadratic on the C.3 band -/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The one-source quadratic mass, summed over the ordered labels at
the source pin. -/
@[expose] noncomputable def nativeUVC3TopOneSourceDifferenceOrderMass
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top top' : NativeUVC3TopDilation) (h M M' : ℕ) (κ : ℝ) (r : ℕ) : ℝ≥0∞ :=
  ∑ χ : Fin 1 → Bool, ∑ α : Fin 2 → Bool × Bool,
    let U t n := nativeUVC3TopCoefficient L width hL hw t h n r χ α (.inr 0)
    nativeUVC3TopOneSourceMass L κ (U top M - U top' M')

/-- The three-source quadratic trace input in the ordered field pin. -/
@[expose] noncomputable def nativeUVC3TopThreeSourceDifferenceOrderMass
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top top' : NativeUVC3TopDilation) (h M M' : ℕ) (κ : ℝ) (r : ℕ) : ℝ≥0∞ :=
  ∑ χ : Fin 3 → Bool, ∑ α : Fin 2 → Bool × Bool,
    let U t n := nativeUVC3TopCoefficient L width hL hw t h n r χ α (.inl 0)
    ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(U top M - U top' M').variation

/-- The zero coupling coefficient is the same bare source on both bands. -/
theorem nativeUVC3TopOneSourceDifferenceOrderMass_zero
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top top' : NativeUVC3TopDilation) (h M M' : ℕ) (κ : ℝ) :
    nativeUVC3TopOneSourceDifferenceOrderMass L width hL hw top top' h M M' κ 0 = 0 := by
  simp [nativeUVC3TopOneSourceDifferenceOrderMass, nativeUVC3TopOneSourceMass,
    nativeUVC3TopCoefficient_freeOneSource_eq L width hL hw top top' h M M']

/-- The signed marked-source recurrence consists of the irrelevant trace
and the two mixed products with one changed factor. -/
theorem nativeUVC3TopOneSourceDifferenceOrderMass_succ_le
    (r : ℕ) (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top top' : NativeUVC3TopDilation) (h M M' : ℕ) (hh : h ≤ M+1) (hh' : h ≤ M'+1)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (hev : ∀ z, nativeUVTorusPotential L width hL hw (-z) = nativeUVTorusPotential L width hL hw z)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖nativeUVTorusPotential L width hL hw z‖ ≤ C)
    (κ : ℝ) (hκ : 0 ≤ κ) :
    let v := nativeUVTorusPotential L width hL hw
    let d := nativeUVC3TopOneSourceDifferenceOrderMass L width hL hw top top' h M M' κ
    let T := nativeUVC3TopThreeSourceDifferenceOrderMass L width hL hw top top' h M M' κ
    let a k := ∑ c : Fin 1 → Bool, ∑ α : Fin 2 → Bool × Bool,
      nativeUVC3TopOneSourceMass L κ (nativeUVC3TopCoefficient L width hL hw top' h M' k c α (.inr 0))
    let y := nativeUVC3TopSmoothedScalarDifferenceOrderMass L width hL hw hv top ⟨1, by norm_num⟩ h M h κ
    let δy := nativeUVC3TopSmoothedScalarDifferenceOrderMass L width hL hw hv top top' h M M' κ
    d (r+1) ≤ (1024 * ENNReal.ofReal C) * T r +
      128 * ∑ k ∈ Finset.range (r+1), (d k * y (r-k) + a k * δy (r-k)) := by
  classical
  intro v d T a y δy
  let B := nativeUVC3TopOneSourceMass L κ
  let Y := nativeUVC3TopSmoothedScalarMass L κ v hv
  let U k t n (c : Fin 1 → Bool) (α : Fin 2 → Bool × Bool) :=
    nativeUVC3TopCoefficient L width hL hw t h n k c α (.inr 0)
  let Q k t n (c : Fin 2 → Bool) := nativeUVC3TopCoefficient L width hL hw t h n k c
    (Fin.elim0 : Fin 0 → Bool × Bool) (.inr 1)
  let Z (c : Fin 3 → Bool) (α : Fin 2 → Bool × Bool) t n :=
    nativeUVC3TopCoefficient L width hL hw t h n r c α (.inl 0)
  let mass (K : VectorMeasure ((Fin 2 ⊕ Fin 3) → ℝ × ℝ) ℂ) :=
    ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂K.variation
  let E := ∑ k ∈ Finset.range (r+1), (d k * y (r-k) + a k * δy (r-k))
  have hprod (k l : ℕ) :
      (∑ c : Fin 1 → Bool, ∑ c' : Fin 2 → Bool, ∑ α : Fin 2 → Bool × Bool,
        (B (U k top M c α - U k top' M' c α) * Y (Q l top M c') +
          B (U k top' M' c α) * Y (Q l top M c' - Q l top' M' c'))) =
        d k * y l + a k * δy l := by
    unfold y
    rw [nativeUVC3TopSmoothedScalarDifferenceOrderMass_empty]
    unfold d a δy nativeUVC3TopOneSourceDifferenceOrderMass nativeUVC3TopSmoothedScalarDifferenceOrderMass
    simp only [Q, U, B, Y, v]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 2 → Bool))),
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have hχ (χ : Fin 1 → Bool) (α : Fin 2 → Bool × Bool) :
      B (U (r+1) top M χ α - U (r+1) top' M' χ α) ≤
        32 * ENNReal.ofReal C * T r + 4*E := by
    let p := (Finset.univ.filter (fun i => χ i = true)).card
    let n := (Finset.univ.filter (fun i => χ i = false)).card
    let χ' : Fin 3 → Bool := fun i => Fin.addCases χ (fun k : Fin 2 => decide (k = 0)) i
    let b := (3 : ℕ).choose (Finset.univ.filter fun i => χ' i = true).card
    have hp : p ≤ 1 := (Finset.card_filter_le _ _).trans_eq (by simp)
    have hn : n ≤ 1 := (Finset.card_filter_le _ _).trans_eq (by simp)
    have hb : b ≤ 8 := Nat.choose_le_two_pow _ _
    have hfactor : (1 : ℝ≥0∞) ≤ ((r+1 : ℕ) : ℝ≥0∞) := by exact_mod_cast (show 1 ≤ r+1 by omega)
    have hbound' : ENNReal.ofReal ((p+1 : ℝ)*(n+1 : ℝ)*C) ≤ 4*ENNReal.ofReal C := by
      have hp' : (p : ℝ)+1 ≤ 2 := by exact_mod_cast (show p+1 ≤ 2 by omega)
      have hn' : (n : ℝ)+1 ≤ 2 := by exact_mod_cast (show n+1 ≤ 2 by omega)
      have hpn : (p+1 : ℝ)*(n+1 : ℝ) ≤ 4 := by
        calc
          _ ≤ (2 : ℝ)*2 := mul_le_mul hp' hn' (by positivity) (by norm_num)
          _ = _ := by norm_num
      exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hpn hC)).trans_eq
        (by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num)
    let F c α := mass (Z c α top M - Z c α top' M')
    have hT : F χ' α ≤ T r :=
      (Finset.single_le_sum (f := F χ') (fun _ _ => zero_le) (Finset.mem_univ α)).trans
        (Finset.single_le_sum (f := fun c => ∑ β, F c β) (fun _ _ => zero_le) (Finset.mem_univ χ'))
    have htrace : mass ((b : ℂ) • Z χ' α top M - (b : ℂ) • Z χ' α top' M') ≤ 8*T r := by
      unfold mass
      rw [← smul_sub, VectorMeasure.variation_smul, lintegral_smul_measure, Complex.nnnorm_natCast]
      exact mul_le_mul' (by exact_mod_cast hb) hT
    have H := nativeUVC3TopOneSource_derivativeDifference_le
      r L width hL hw top top' h M M' hh hh' hv hev C hC hbound κ hκ χ α
    dsimp only at H
    change ((r+1 : ℕ) : ℝ≥0∞) * B (U (r+1) top M χ α - U (r+1) top' M' χ α) ≤
      ENNReal.ofReal ((p+1 : ℝ)*(n+1 : ℝ)*C) *
        mass ((b : ℂ) • Z χ' α top M - (b : ℂ) • Z χ' α top' M') +
      4 * (∑ k ∈ Finset.range (r+1), ∑ c : Fin 1 → Bool, ∑ c' : Fin 2 → Bool, ∑ β : Fin 2 → Bool × Bool,
        (B (U k top M c β - U k top' M' c β) * Y (Q (r-k) top M c') +
          B (U k top' M' c β) * Y (Q (r-k) top M c' - Q (r-k) top' M' c'))) at H
    simp_rw [hprod] at H
    exact (le_mul_of_one_le_left' hfactor).trans (H.trans
      (add_le_add ((mul_le_mul' hbound' htrace).trans_eq (by ring)) (le_refl (4*E))))
  change (∑ χ, ∑ α, B (U (r+1) top M χ α - U (r+1) top' M' χ α)) ≤ _
  calc
    _ ≤ ∑ _χ : Fin 1 → Bool, ∑ _α : Fin 2 → Bool × Bool, (32 * ENNReal.ofReal C * T r + 4*E) :=
      Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun α _ => hχ χ α
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, Fintype.card_prod, nsmul_eq_mul, Nat.reduceMul, Nat.reducePow, Nat.cast_ofNat, E]
      ring

/-- Summing the signed marked-source equation absorbs its own difference
against the undifferenced smoothed scalar. The order-zero difference vanishes,
so the full bound has one factor of the coupling radius. -/
theorem nativeUVC3TopOneSourceDifferenceSeries_le_of_traceMass
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top top' : NativeUVC3TopDilation) (h M M' : ℕ) (hh : h ≤ M+1) (hh' : h ≤ M'+1)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (hev : ∀ z, nativeUVTorusPotential L width hL hw (-z) = nativeUVTorusPotential L width hL hw z)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖nativeUVTorusPotential L width hL hw z‖ ≤ C)
    (κ : ℝ) (hκ : 0 ≤ κ) (γ T Y A D : ℝ≥0∞) :
    let d := nativeUVC3TopOneSourceDifferenceOrderMass L width hL hw top top' h M M' κ
    let z := nativeUVC3TopThreeSourceDifferenceOrderMass L width hL hw top top' h M M' κ
    let a k := ∑ c : Fin 1 → Bool, ∑ α : Fin 2 → Bool × Bool,
      nativeUVC3TopOneSourceMass L κ (nativeUVC3TopCoefficient L width hL hw top' h M' k c α (.inr 0))
    let y := nativeUVC3TopSmoothedScalarDifferenceOrderMass L width hL hw hv top ⟨1, by norm_num⟩ h M h κ
    let δy := nativeUVC3TopSmoothedScalarDifferenceOrderMass L width hL hw hv top top' h M M' κ
    (∑' r, γ^r*z r) ≤ T → (∑' r, γ^r*a r) ≤ A → (∑' r, γ^r*y r) ≤ Y →
    (∑' r, γ^r*δy r) ≤ D → γ*128*Y ≤ 1/2 →
    (∑' r, γ^r*d r) ≤ 2*γ*((1024*ENNReal.ofReal C)*T+128*A*D) := by
  intro d z a y δy hT hA hY hD hsmall
  let c := 1024 * ENNReal.ofReal C
  let P r := ∑ k ∈ Finset.range (r+1), a k*δy (r-k)
  let S r := c*z r+128*P r
  let B := c*T+128*A*D
  let K := 2*(γ*B)
  have hS : (∑' r, γ^r*S r) ≤ B := by
    have he (r : ℕ) : γ^r*S r = c*(γ^r*z r)+128*(γ^r*P r) := by unfold S; ring
    simp only [he, ENNReal.tsum_add, ENNReal.tsum_mul_left]
    rw [show B = c*T+128*(A*D) by unfold B; ac_rfl]
    exact add_le_add (mul_le_mul' le_rfl hT) (mul_le_mul' le_rfl
      (referenceUV_weighted_convolution_tsum_le γ a δy A D hA hD))
  have hK : (0 : ℝ≥0∞)+γ*B+γ*128*(K*Y+0*K) ≤ K := by
    have he : γ*128*(K*Y+0*K) = (γ*128*Y)*K := by rw [zero_mul, add_zero]; ac_rfl
    have hf : (1/2 : ℝ≥0∞)*K = γ*B := by
      unfold K
      rw [← mul_assoc, div_eq_mul_inv, one_mul, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    rw [he, zero_add]
    exact (add_le_add_right ((mul_le_mul' hsmall le_rfl).trans_eq hf) _).trans_eq (two_mul _).symm
  have h := referenceUV_tsum_orderMass_difference_le_of_convolution_recurrence d (fun _ => 0) y S
    γ 128 0 B 0 Y K
    (nativeUVC3TopOneSourceDifferenceOrderMass_zero L width hL hw top top' h M M' κ).le hS
    (by simp) hY hK (by
      intro r
      have H := nativeUVC3TopOneSourceDifferenceOrderMass_succ_le r L width hL hw
        top top' h M M' hh hh' hv hev C hC hbound κ hκ
      dsimp only at H
      rw [Finset.sum_add_distrib, mul_add] at H
      simpa [S, P, c, add_assoc, add_comm, add_left_comm] using H)
  exact h.trans_eq (by unfold K B c; ac_rfl)

/-- The three-source trace in the marked equation is exactly one
summand of the signed irrelevant norm, up to its scale fugacities. -/
theorem nativeUVC3TopThreeSourceDifferenceSeries_le_of_irrelevantMass
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top top' : NativeUVC3TopDilation) (h M M' : ℕ)
    (κ ε ρ : ℝ) (hε : 0 < ε) (hρ : 0 < ρ) (γ K : ℝ≥0∞) :
    let τ := referenceUV_uvNormScale h
    let ζ := referenceUV_sourceFugacity ρ h
    let A := referenceUV_fermionFugacity ε h
    let D := nativeUVC3TopSteinerInputDifferenceMass L width hL hw top top' M M' h κ A
    let T := nativeUVC3TopThreeSourceDifferenceOrderMass L width hL hw top top' h M M' κ
    τ * referenceUV_uvIrrelevantJointMass γ ζ D ≤ ENNReal.ofReal (ρ^3/ε^2)*K →
    (∑' r, γ^r*T r) ≤ τ*K := by
  classical
  intro τ ζ A D T hD
  let b := τ * ζ^3 * ENNReal.ofReal (A^2)
  have hb : b ≠ 0 := by
    unfold b τ ζ A referenceUV_uvNormScale referenceUV_sourceFugacity referenceUV_fermionFugacity
    positivity
  have ht : b ≠ ⊤ := by
    unfold b τ ζ A referenceUV_uvNormScale referenceUV_sourceFugacity referenceUV_fermionFugacity
    finiteness
  have hmass (r : ℕ) : D r 3 2 = ENNReal.ofReal (A^2) * T r := by
    unfold D T nativeUVC3TopSteinerInputDifferenceMass nativeUVC3TopThreeSourceDifferenceOrderMass
    rw [dif_pos (by decide : 2 ≤ (2 : ℕ) ∧ Even (2 : ℕ))]
    dsimp only
    have hpin : (finSumFinEquiv.symm (⟨0, by omega⟩ : Fin (2+3)) : Fin 2 ⊕ Fin 3) = .inl 0 := by
      decide
    rw [hpin]
    apply congrArg (ENNReal.ofReal (A^2) * ·)
    apply Finset.sum_congr rfl
    intro χ _
    apply Finset.sum_congr rfl
    intro α _
    rw [← VectorMeasure.variation_neg, neg_sub]
  have H := referenceUV_uvIrrelevantJointMass_scaledDegreeSeries_le γ ζ τ
    (ENNReal.ofReal (A^2)) D (fun r _ _ => T r) 3 2 (by decide) hmass
  have he : ENNReal.ofReal (ρ^3/ε^2)*K = b*(τ*K) := by
    rw [← referenceUV_threeSourceQuadratic_scale_ratio ε ρ hε hρ h, mul_assoc]
  have hcancel (x : ℝ≥0∞) : b⁻¹ * (b*x) = x := by
    rw [← mul_assoc, ENNReal.inv_mul_cancel hb ht, one_mul]
  have H' : b*(∑' r, γ^r*T r) ≤ b*(τ*K) := H.trans (hD.trans_eq he)
  exact (hcancel _).ge.trans ((mul_le_mul' (le_refl b⁻¹) H').trans_eq (hcancel _))

/-- Comparing with the unit empty band leaves precisely the interacting
part of the one-source quadratic. Its remaining undifferenced input is
the bare density, with a mass bound independent of the cutoff and period. -/
theorem nativeUVC3TopOneSourceRemainder_le_of_traceMass :
    ∃ bare : ℝ≥0, ∀ (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
      (top : NativeUVC3TopDilation) (h M : ℕ), h ≤ M+1 →
      ∀ (hv : Continuous (nativeUVTorusPotential L width hL hw)),
      (∀ z, nativeUVTorusPotential L width hL hw (-z) = nativeUVTorusPotential L width hL hw z) →
      ∀ (C : ℝ), 0 ≤ C → (∀ z, ‖nativeUVTorusPotential L width hL hw z‖ ≤ C) →
      ∀ (κ : ℝ), 0 ≤ κ → ∀ (γ T Y : ℝ≥0∞),
      let unitTop : NativeUVC3TopDilation := ⟨1, by norm_num⟩
      let d := nativeUVC3TopOneSourceDifferenceOrderMass L width hL hw top unitTop h M h κ
      let y := nativeUVC3TopSmoothedScalarDifferenceOrderMass L width hL hw hv top unitTop h M h κ
      let trace := nativeUVC3TopThreeSourceDifferenceOrderMass L width hL hw top unitTop h M h κ
      (∑' r, γ^r*trace r) ≤ T → (∑' r, γ^r*y r) ≤ Y → γ*128*Y ≤ 1/2 →
      (∑' r, γ^r*d r) ≤ 2*γ*((1024*ENNReal.ofReal C)*T+128*bare*Y) := by
  obtain ⟨bare, hbare⟩ := referenceUV_torusCoefficient_bareSource_summedNorm_uniform
  refine ⟨bare, ?_⟩
  intro L width _ hL hw top h M hh hv hev C hC hbound κ hκ γ T Y unitTop d y trace hT hY hsmall
  let v := nativeUVTorusPotential L width hL hw
  let a k := ∑ c : Fin 1 → Bool, ∑ α : Fin 2 → Bool × Bool,
    nativeUVC3TopOneSourceMass L κ (nativeUVC3TopCoefficient L width hL hw unitTop h h k c α (.inr 0))
  have ha' (k : ℕ) : a (k+1) = 0 := by
    unfold a unitTop nativeUVC3TopOneSourceMass
    simp only [nativeUVC3TopCoefficient_unit_emptyBand_zero_of_two_vertices
      (by omega : 2 ≤ (k+1)+1) L width hL hw hv h,
      VectorMeasure.variation_zero, lintegral_zero_measure, Finset.sum_const_zero]
  have ha0 : a 0 ≤ (bare : ℝ≥0∞) := by
    unfold a unitTop nativeUVC3TopOneSourceMass
    simp_rw [nativeUVC3TopCoefficient_unit_emptyBand]
    exact hbare L hL κ v h h 0 (.inr 0)
  have ha : (∑' r, γ^r*a r) ≤ (bare : ℝ≥0∞) := by
    rw [tsum_eq_zero_add' ENNReal.summable]
    simpa only [ha', pow_zero, one_mul, mul_zero, tsum_zero, add_zero] using ha0
  exact nativeUVC3TopOneSourceDifferenceSeries_le_of_traceMass L width hL hw top unitTop h M h
    hh (Nat.le_succ h) hv hev C hC hbound κ hκ γ T Y bare Y hT ha hY hY hsmall

end TiltedIsing.Impl.Reference
