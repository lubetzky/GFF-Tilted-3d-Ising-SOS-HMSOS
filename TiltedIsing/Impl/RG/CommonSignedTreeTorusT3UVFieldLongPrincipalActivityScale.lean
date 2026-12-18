-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalActivityReserve
import TiltedIsing.Impl.RG.CoefficientRgStatementsChildren
import Mathlib.Tactic

/-! # Moving-scale normalization for the rooted principal activity -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Transfer
open scoped Classical ENNReal Topology

/-- Both pressure rates fit a common moving scale. The constants
are independent of the admissible temperature slice and its tori. -/
theorem uvPrincipal_rootedDecay_le_movingScale
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    {p Kthin Kfat Bmark Cd cd β : ℝ} (hKt : 0 ≤ Kthin) (hKf : 0 ≤ Kfat)
    (hp : 0 < p) (hmark : 0 < Bmark) (hCd : Bmark ≤ Cd)
    (hcdt : cd ≤ F.c₀) (hcdf : cd ≤ (3*p/32)*F.c₀)
    (hβ : β ∈ (F.slice β).betaRange) (hβ₁ : 1 ≤ β) :
    Kthin * Real.exp (-F.c₀ * Real.rpow β (2/5)) +
      Kfat * Real.exp (-(3*p/32) * (F.slice β).fatSize β) ≤
      ((Kthin + Kfat) / Bmark) * coefficientRgMovingScale Cd cd β := by
  have hβ₀ : 0 ≤ β := zero_le_one.trans hβ₁
  have hpow : Real.rpow β (2/5) ≤ Real.sqrt β := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hβ₁ (by norm_num)
  have hpow₀ : 0 ≤ Real.rpow β (2/5) := Real.rpow_nonneg hβ₀ _
  have hsize : F.c₀ * Real.rpow β (2/5) ≤ (F.slice β).fatSize β :=
    (mul_le_mul_of_nonneg_left hpow F.c₀_pos.le).trans
      ((mul_le_mul_of_nonneg_right (F.c₀_bound β hβ) (Real.sqrt_nonneg _)).trans
        ((F.slice β).fatSize_lower β hβ))
  have hfat : cd * Real.rpow β (2/5) ≤ (3*p/32) * (F.slice β).fatSize β := by
    calc
      _ ≤ ((3*p/32)*F.c₀) * Real.rpow β (2/5) := mul_le_mul_of_nonneg_right hcdf hpow₀
      _ = (3*p/32) * (F.c₀ * Real.rpow β (2/5)) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hsize (by positivity)
  calc
    _ ≤ (Kthin + Kfat) * Real.exp (-cd * Real.rpow β (2/5)) := by
      rw [add_mul]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hcdt) hpow₀)) hKt
      · apply mul_le_mul_of_nonneg_left _ hKf
        apply Real.exp_le_exp.mpr
        simpa only [neg_mul] using neg_le_neg hfat
    _ ≤ _ := by
      unfold coefficientRgMovingScale
      have h := mul_le_mul_of_nonneg_right hCd (Real.exp_nonneg (-cd * Real.rpow β (2/5)))
      calc
        _ = ((Kthin + Kfat) / Bmark) * (Bmark * Real.exp (-cd * Real.rpow β (2/5))) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hmark.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

/-- A common eventual denominator reserve for every principal line budget
below a fixed cap and every rooted activity bounded by a moving scale. -/
theorem uvPrincipal_rootedActivity_denominator_eventually
    {Cd cd v L C : ℝ} (hcd : 0 < cd) (hv : 0 < v)
    (hL : 0 ≤ L) :
    ∀ᶠ β : ℝ in atTop, ∀ l δ : ℝ≥0∞, l ≤ ENNReal.ofReal L →
      δ ≤ ENNReal.ofReal (C * coefficientRgMovingScale Cd cd β) →
      4 * (l * δ / ENNReal.ofReal v) ≤ (2 : ℝ≥0∞)⁻¹ := by
  let A := max 1 (4 * (L * (C * Cd)) / v)
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlim : Tendsto (fun β : ℝ => Real.exp (-cd * β ^ (2/5 : ℝ))) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2/5)).const_mul_atTop hcd)
    simpa only [Function.comp_def, neg_mul] using h
  filter_upwards [(tendsto_order.mp hlim).2 ((1/2) / A) (by positivity)] with β hβ l δ hl hδ
  have hnorm : 4 * (L * (C * coefficientRgMovingScale Cd cd β) / v) ≤ 1/2 := by
    unfold coefficientRgMovingScale
    calc
      _ = (4 * (L * (C * Cd)) / v) * Real.exp (-cd * Real.rpow β (2/5)) := by ring
      _ ≤ A * Real.exp (-cd * Real.rpow β (2/5)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
      _ ≤ 1/2 := by
        rw [mul_comm A]
        exact (le_div_iff₀ hA).mp hβ.le
  refine le_trans (b := 4 * (ENNReal.ofReal L *
    ENNReal.ofReal (C * coefficientRgMovingScale Cd cd β) / ENNReal.ofReal v)) ?_ ?_
  · gcongr
  have hh := ENNReal.ofReal_le_ofReal hnorm
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
    ENNReal.ofReal_div_of_pos hv, ENNReal.ofReal_mul hL, ENNReal.ofReal_ofNat,
    ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat, one_div] at hh
  exact hh

/-- Normalize the rooted profile under the half-margin for the branching
denominator and a finite bound on the pin sum. -/
theorem uvPrincipal_rootedActivity_normalize
    {δ L v B : ℝ≥0∞} {C D W : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hδ : δ ≤ ENNReal.ofReal (C * D)) (hB : B ≤ ENNReal.ofReal W)
    (hhalf : 4 * (L * δ / v) ≤ (2 : ℝ≥0∞)⁻¹) :
    (δ / (1 - 4 * (L * δ / v))) * B ≤ ENNReal.ofReal (2 * C * W * D) := by
  have hden : ENNReal.ofReal (1/2) ≤ 1 - 4 * (L * δ / v) := by
    have hh : ENNReal.ofReal (1/2) = (2 : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
        ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
    have h := tsub_le_tsub_left (hh.symm ▸ hhalf) (1 : ℝ≥0∞)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num : (0 : ℝ) ≤ 1/2),
      show (1 - 1/2 : ℝ) = 1/2 by norm_num] at h
    simpa only [ENNReal.ofReal_one] using h
  refine (mul_le_mul' (ENNReal.div_le_div hδ hden) hB).trans_eq ?_
  rw [← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 1/2),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ C * D / (1/2))]
  congr 1
  ring

/-- Choose the pressure chart and a common moving-scale coefficient for the
literal endpoint factor required by the principal BBF profile. -/
theorem uvPrincipalEmpty_rootedActivity_eventually_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {p η M t u c Bmark Cd cd : ℝ} (hp : 0 < p) (hη : 0 < η) (hηp : η ≤ p/16)
    (hM : 0 ≤ M) (ht : 0 ≤ t) (hu : 0 ≤ u) (hreserve : u + 2*t*(4*Real.exp 4) ≤ p/4)
    (hmark : 0 < Bmark) (hCd : Bmark ≤ Cd)
    (hcdt : cd ≤ F.c₀) (hcdf : cd ≤ (3*p/32)*F.c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop, let D := F.slice β
      ∀ hβ : β ∈ D.betaRange, ∃ N₀ : ℕ,
        ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
          (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
          {T : RGTorusShape} (hT : T ∈ D.tori), N₀ ≤ T.scale →
          ∀ (w : LiquidHoneycombWeights), p ≤ freeDimerPressure w →
          ∃ chart : ∀ x : TorusFirstTreesInput T ∅, Bool →
              TorusFirstTreesInputChart (torusFirstTreesInputPattern x),
            ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
              (∀ x tag, vacuumTorusEndpointSplitMass Q hT w y tag x ≠ 0 →
                ‖((chart x tag).patchMatrix w y).det‖ ≠ 0) ∧
              ∀ z, (∑' x : TorusFirstTreesInput T ∅,
                if z ∈ torusFirstTreesInputSupport x then
                  (ENNReal.ofReal (Real.exp ((t*(4*Real.exp 4)) *
                    (physicalTorusOuterWords (fun _ : Fin 1 => x) 0).length)) *
                    (ENNReal.ofReal (Real.exp c * Real.exp (u * vacuumTorusInputSize x)) *
                      ENNReal.ofReal (uvUnaryTorusPatchActivity Q hT w y η M chart x))) *
                    TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (p/16))
                      (torusFirstTreesInputSupport x)
                else 0) ≤ ENNReal.ofReal (C * coefficientRgMovingScale Cd cd β) := by
  let σ := u + 2*t*(4*Real.exp 4)
  obtain ⟨Kt,Kf,hKt,hKf,hcold⟩ := uvUnaryTorusPatchActivity_rooted_decay_of_externalInputs
    F hexistence hparity hp hη hηp hM (show 0 ≤ σ by dsimp [σ]; positivity) hreserve
  refine ⟨Real.exp c * ((Kt + Kf) / Bmark), by positivity, ?_⟩
  filter_upwards [hcold, eventually_ge_atTop (1 : ℝ)] with β hcold hβ₁
  intro D hβ
  obtain ⟨N₀,hN₀⟩ := hcold hβ
  refine ⟨N₀, ?_⟩
  intro ξ hξ Q T hT hN w hw
  obtain ⟨chart,hchart⟩ := hN₀ ξ hξ Q hT hN w hw
  refine ⟨chart, ?_⟩
  intro y hy₀ hy₁ hy₂
  obtain ⟨hdet,hsite⟩ := hchart y hy₀ hy₁ hy₂
  refine ⟨hdet, fun z => ?_⟩
  have hsize := uvPrincipalEmpty_rootedActivity_le_of_sizeReserve
    Q hT w y chart (t := t) (u := u) (c := c) (le_refl σ) z _ (hsite z)
  have hscale := uvPrincipal_rootedDecay_le_movingScale F
    hKt.le hKf.le hp hmark hCd hcdt hcdf hβ hβ₁
  refine hsize.trans ((mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hscale)).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg c), ← mul_assoc]

end TiltedIsing.Impl.RG.Packet3
