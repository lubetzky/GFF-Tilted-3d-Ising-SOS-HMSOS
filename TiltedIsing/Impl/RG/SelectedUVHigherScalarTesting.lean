-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopRestoredCoefficient
import TiltedIsing.Impl.RG.UVNativeHigherScalarMass
import TiltedIsing.Impl.RG.ReferenceUVTorusRestorationPairing
import TiltedIsing.Impl.RG.ReferenceUVTorusHigherSourceAnalytic
import TiltedIsing.Impl.Reference.NativeUVInputCompactGaussian
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneTelescopeMass
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import Mathlib.Tactic

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3

private theorem restoredScalarTest_enorm_le
    (L : ℝ) [Fact (0 < L)] {n : ℕ}
    (μ : VectorMeasure ((Fin 0 ⊕ Fin (n + 1)) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (J : Fin (n + 1) → Bool → ReferenceUVSquareTorus L → ℂ)
    (hJ : ∀ i ω, Measurable (J i ω)) (χ : Fin (n + 1) → Bool)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hAnchor : (∫⁻ x, ‖J 0 (χ 0) x‖ₑ ∂volume) ≤ ENNReal.ofReal a)
    (hOther : ∀ i : Fin n, ∀ x, ‖J i.succ (χ i.succ) x‖ ≤ b)
    (hSup : ∀ i x, ‖J i (χ i) x‖ ≤ c) :
    ‖∫ᵛ y, (∏ i, J i (χ i) (referenceUV_toSquareTorus L (y (.inr i))))
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient L μ]‖ₑ ≤
      ENNReal.ofReal (a * b ^ n) * μ.variation univ := by
  let T := ReferenceUVSquareTorus L
  let G (y : (Fin 0 ⊕ Fin (n + 1)) → ℝ × ℝ) :=
    ∏ i, J i (χ i) (referenceUV_toSquareTorus L (y (.inr i)))
  have hG : Measurable G := Finset.measurable_prod _ fun i _ =>
    (hJ i (χ i)).comp ((referenceUV_toSquareTorus_measurable L).comp (measurable_pi_apply _))
  have hGn (y) : ‖G y‖ ≤ c ^ (n + 1) := by
    change ‖∏ i, J i (χ i) (referenceUV_toSquareTorus L (y (.inr i)))‖ ≤ _
    rw [norm_prod]
    calc
      _ ≤ ∏ _ : Fin (n + 1), c := Finset.prod_le_prod₀
        (fun _ _ => norm_nonneg _) (fun i _ => hSup i _)
      _ = _ := by simp
  change ‖∫ᵛ y, G y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient L μ]‖ₑ ≤ _
  rw [referenceUV_restoreCoefficient_complexPair L μ G hG (c ^ (n + 1)) hGn]
  refine VectorMeasure.enorm_integral_le_lintegral_enorm.trans ?_
  simp only [ContinuousLinearMap.opENorm_mul, one_mul, ← lintegral_const]
  apply lintegral_mono
  intro y
  let ν : Measure T := volume
  let : ν.IsAddLeftInvariant := by
    change ((volume : Measure (AddCircle L)).prod (volume : Measure (AddCircle L))).IsAddLeftInvariant
    infer_instance
  have hshift :
      (∫⁻ x, ‖J 0 (χ 0) (referenceUV_toSquareTorus L (y (.inr 0)) + x)‖ₑ ∂ν) ≤
        ENNReal.ofReal a := by
    have h := (measurePreserving_add_left ν (referenceUV_toSquareTorus L (y (.inr 0)))).lintegral_comp
      (hJ 0 (χ 0)).enorm
    simpa only [Function.comp_apply] using h.trans_le hAnchor
  calc
    _ ≤ ∫⁻ x : T, ‖G (referenceUV_restoreLift L (x, y))‖ₑ ∂ν := by
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun x => ?_)
      simp [enorm_mul, referenceUV_liftSign_enorm]
    _ ≤ ∫⁻ x : T, ENNReal.ofReal (b ^ n) *
        ‖J 0 (χ 0) (referenceUV_toSquareTorus L (y (.inr 0)) + x)‖ₑ ∂ν := by
      apply lintegral_mono
      intro x
      simp only [G, referenceUV_restoreLift, referenceUV_squareCellLift_quotient,
        Fin.prod_univ_succ, enorm_mul, uvPlane_enorm_prod_eq]
      rw [mul_comm (ENNReal.ofReal (b ^ n))]
      refine mul_le_mul' le_rfl ?_
      rw [ENNReal.ofReal_pow hb]
      calc
        _ ≤ ∏ _i : Fin n, ENNReal.ofReal b := by
          refine Finset.prod_le_prod fun i _ => ?_
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hOther i _)
        _ = _ := by simp
    _ ≤ ENNReal.ofReal (a * b ^ n) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ENNReal.ofReal_mul ha, mul_comm (ENNReal.ofReal a)]
      exact mul_le_mul' le_rfl hshift

/-- The higher signed scalar groups of the finite continuum ultraviolet band satisfy the
one-integrated-source estimate. The coupling radius and prefactor are common to every
admissible period, real upper dilation and upper cutoff. -/
theorem packet9UV_higherScalarGroups_tested_le
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ γ > (0 : ℝ), ∀ q : ℕ, ∃ C ≥ (0 : ℝ),
    ∀ (w : ℝ) (hw : w ∈ K) (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
      ∀ (top : NativeUVC3TopDilation) (M : ℕ) (u : ℂ), ‖u‖ ≤ γ →
      ∀ (J : Fin (q + 3) → Bool → ReferenceUVSquareTorus L → ℂ),
        (∀ i ω, Measurable (J i ω)) →
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      (∀ ω, (∫⁻ x, ‖J 0 ω x‖ₑ ∂volume) ≤ ENNReal.ofReal a) →
      (∀ i ω x, ‖J i ω x‖ ≤ b) →
      let H (r : ℕ) := u ^ r * ∑ χ : Fin (q + 3) → Bool,
        ∫ᵛ y, (∏ i, J i (χ i) (referenceUV_toSquareTorus L (y (.inr i))))
          ∂[ContinuousLinearMap.mul ℝ ℂ; nativeUVC3TopFullCoefficient (r := r) L hL
            (nativeUVTorusPotential L w hL (hpos hw)) top 0 M χ
            (Fin.elim0 : Fin 0 → Bool × Bool) (.inr 0)]
      Summable (fun r => ‖H r‖) ∧ ‖∑' r, H r‖ ≤ C * (a * b ^ (q + 2)) := by
  classical
  obtain ⟨κ, hκ, B, hB, γ, hγ, C, hC, hMass⟩ :=
    packet9UVNativeHigherScalar_jointMass_on_compact K hK hpos ε hε hsmall
  refine ⟨γ, hγ, fun q => ?_⟩
  let Bq := ENNReal.ofReal B ^ (q + 3)
  have hBq₀ : Bq ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hB).ne'
  have hBq : Bq ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hC' : C * Bq⁻¹ ≠ ⊤ := ENNReal.mul_ne_top hC (ENNReal.inv_ne_top.mpr hBq₀)
  refine ⟨(C * Bq⁻¹).toReal, ENNReal.toReal_nonneg, ?_⟩
  intro w hw L _ hL hL₁ top M u hu J hJ a b ha hb hAnchor hSup H
  let W (r : ℕ) (χ : Fin (q + 3) → Bool) (α : Fin 0 → Bool × Bool) :=
    nativeUVC3TopCoefficient L w hL (hpos hw) top 0 M r χ α (.inr 0)
  have hWeight :
      referenceUV_uvScalarSeries L κ (ENNReal.ofReal γ) W ≤ C * Bq⁻¹ := by
    have hSel := (ENNReal.le_tsum q).trans ((hMass w hw L hL hL₁ top M).1)
    change Bq * referenceUV_uvScalarSeries L κ (ENNReal.ofReal γ) W ≤ C at hSel
    have hm := mul_le_mul' hSel (le_refl Bq⁻¹)
    rwa [mul_right_comm, ENNReal.mul_inv_cancel hBq₀ hBq, one_mul] at hm
  obtain ⟨_, _, _, _, _, _, hPot⟩ :=
    nativeUVTorusPotential_uniformBounds_on_compact K hK hpos κ hκ.le
  have hv := (hPot w hw L hL hL₁).continuous
  have hL1 (r : ℕ) (χ : Fin (q + 3) → Bool) :
      ‖∫ᵛ y, (∏ i, J i (χ i) (referenceUV_toSquareTorus L (y (.inr i))))
        ∂[ContinuousLinearMap.mul ℝ ℂ; nativeUVC3TopFullCoefficient (r := r) L hL
          (nativeUVTorusPotential L w hL (hpos hw)) top 0 M χ
          (Fin.elim0 : Fin 0 → Bool × Bool) (.inr 0)]‖ₑ ≤
      ENNReal.ofReal (a * b ^ (q + 2)) *
        (W r χ Fin.elim0).variation univ := by
    let : Nonempty (Fin (r + (q + 3))) := ⟨⟨0, by omega⟩⟩
    let : IsFiniteMeasure (W r χ Fin.elim0).variation :=
      topCoefficient_finiteVariation L hL w (hpos hw) hv top 0 M χ Fin.elim0 (.inr 0)
    have hr := nativeUVC3TopFullCoefficient_eq_restoreCoefficient (r := r) L hL w (hpos hw)
      hv top 0 M χ (Fin.elim0 : Fin 0 → Bool × Bool) (.inr 0)
    simp only [Nat.cast_zero] at hr
    rw [hr]
    exact restoredScalarTest_enorm_le L (W r χ Fin.elim0) J hJ χ ha hb
      (hAnchor _) (fun i => hSup i.succ _) (fun i => hSup i _)
  let X := ENNReal.ofReal (a * b ^ (q + 2))
  have hTotal : (∑' r, ‖H r‖ₑ) ≤ X * (C * Bq⁻¹) := by
    calc
      _ ≤ X * referenceUV_uvScalarSeries L κ (ENNReal.ofReal γ) W := by
        unfold referenceUV_uvScalarSeries
        rw [← ENNReal.tsum_mul_left]
        apply ENNReal.tsum_le_tsum
        intro r
        dsimp only [H]
        rw [enorm_mul, enorm_pow, mul_left_comm X]
        refine mul_le_mul' (pow_le_pow_left' (by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal hu) _) ?_
        rw [Finset.mul_sum]
        refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => (hL1 r χ).trans ?_)
        apply mul_le_mul' le_rfl
        refine le_trans ?_ (Finset.single_le_sum (f := fun α => ∫⁻ x,
          referenceUV_torusSteinerWeight L κ x ∂(W r χ α).variation)
          (fun _ _ => zero_le) (Finset.mem_univ Fin.elim0))
        calc
          _ = ∫⁻ _x, (1 : ℝ≥0∞) ∂(W r χ Fin.elim0).variation := by simp
          _ ≤ _ := lintegral_mono (referenceUV_torusSteinerWeight_one_le L κ hκ.le)
      _ ≤ _ := mul_le_mul' le_rfl hWeight
  have hX : X ≠ ⊤ := ENNReal.ofReal_ne_top
  have hSumm := tsum_enorm_ne_top_iff_summable_norm.mp
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top hX hC') hTotal)
  refine ⟨hSumm, ?_⟩
  have hh := (enorm_tsum_le_tsum_enorm (f := H)).trans hTotal
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal hC', ← ENNReal.ofReal_mul (by positivity : 0 ≤ a * b ^ (q + 2))] at hh
  simpa [mul_comm] using (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh

/-- At every source degree at least three, the signed continuum UV groups have the
scale factor from the integrated source and the remaining suprema. The coupling
radius precedes the degree and the bound precedes the profiles and cutoffs. -/
theorem packet9UV_higherScalarGroups_scaled_le
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ γ > (0 : ℝ), ∀ (q : ℕ) (A : ℝ), 0 ≤ A → ∃ C ≥ (0 : ℝ),
      ∀ (w : ℝ) (hw : w ∈ K) (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
      ∀ (top : NativeUVC3TopDilation) (M : ℕ) (u : ℂ), ‖u‖ ≤ γ →
      ∀ (k : ℝ), 0 < k → ∀ (J : Fin (q + 3) → Bool → ReferenceUVSquareTorus L → ℂ),
        (∀ i ω, Measurable (J i ω)) →
        (∀ ω, (∫⁻ x, ‖J 0 ω x‖ₑ ∂volume) ≤ ENNReal.ofReal (A * k)) →
        (∀ i ω x, ‖J i ω x‖ ≤ A / k) →
      let H (r : ℕ) := u ^ r * ∑ χ : Fin (q + 3) → Bool,
        ∫ᵛ y, (∏ i, J i (χ i) (referenceUV_toSquareTorus L (y (.inr i))))
          ∂[ContinuousLinearMap.mul ℝ ℂ; nativeUVC3TopFullCoefficient (r := r) L hL
            (nativeUVTorusPotential L w hL (hpos hw)) top 0 M χ
            (Fin.elim0 : Fin 0 → Bool × Bool) (.inr 0)]
      Summable (fun r => ‖H r‖) ∧ ‖∑' r, H r‖ ≤ C * k ^ (2 - ((q + 3 : ℕ) : ℝ)) := by
  obtain ⟨γ, hγ, h⟩ := packet9UV_higherScalarGroups_tested_le K hK hpos ε hε hsmall
  refine ⟨γ, hγ, ?_⟩
  intro q A hA
  obtain ⟨C, hC, h⟩ := h q
  refine ⟨C * A ^ (q + 3), by positivity, ?_⟩
  intro w hw L _ hL hL₁ top M u hu k hk J hJ ha hb H
  obtain ⟨hS, hBound⟩ := h w hw L hL hL₁ top M u hu J hJ (A*k) (A/k)
    (by positivity) (by positivity) ha hb
  refine ⟨hS, hBound.trans_eq ?_⟩
  rw [show (2 - ((q + 3 : ℕ) : ℝ)) = 1 - ((q + 2 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_sub hk, Real.rpow_one, Real.rpow_natCast, div_pow,
    show q + 3 = (q + 2) + 1 by rfl, pow_succ A]
  ring

end TiltedIsing.Impl.RG.Weak51
