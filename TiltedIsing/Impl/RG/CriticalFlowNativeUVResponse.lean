-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeUVSourceProducer
public import TiltedIsing.Impl.RG.CriticalFlowNativeUVPointwise
public import TiltedIsing.Impl.RG.CriticalFlowNativeSourceTranslation
import Mathlib.Tactic

/-! # The spatial UV response on the native scale -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge Packet3 Weak51
open scoped ENNReal NNReal

local instance packetFiveUVResponseFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

variable {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The actual compensated UV term has the full pointwise bound at the
native scale. The common source constant and rate come from the marked
radius, the UV reserve and the ordinary outer interaction cap. -/
theorem uvSource_tuple_le_of_compensatedBudgets
    (T : Packet8NativeTrajectoryAt hb hx w d)
    (σ : ℝ≥0) (hσ : 0 < σ) (B : ℝ≥0∞) (hB : B < ⊤)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ ≤ B)
    {κ ρ Ci Cg Cp q x₀ η : ℝ}
    (hρ : 0 < ρ) (hκ : 0 < κ) (hCp : 0 ≤ Cp) (hx₀ : 0 < x₀) (hqx : q < x₀) (hη : 0 < η)
    (G : JetKernelTreeShellControl (sourceRGShellPairing T.outer (movingNativeCorrectionSymbol T.outer))
      κ (infraredScale T.outer.shell 0) Ci Cg)
    (hpoint : ∀ l b : JetLeg × Pt,
      ‖(sourceRGShellPairing T.outer (movingNativeCorrectionSymbol T.outer)).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale T.outer.shell 0) (l.2 - b.2) ≤
        Cp * (infraredScale T.outer.shell 0) ^ (1 + (l.1.2.order + b.1.2.order))) :
    let s := infraredScale T.outer.shell 0
    let t := min 1 ((x₀ - q) / (1 + 4 * B.toReal))
    let C := max 1 (x₀ / η) * (2 * (t * (σ : ℝ))⁻¹)
    κ * Real.sqrt s ≤ T.spatialWeight.val → s ≤ 1 →
    T.outerInput.FiniteAt κ ρ s → (T.outerInput.normAt κ ρ s).toReal ≤ q →
    4 * Real.sqrt Cg ≤ ρ → 16 * Real.sqrt (Cg * s) / min 1 T.fieldWeight.val ≤ 1 / 2 →
    η ≤ 1 - 2 * max (Cp / Cg) (Ci / Cg) * x₀ →
    ∀ (m : ℕ) (e : Fin m → CoefficientRgEdge),
      ‖coefficientRgSourceTupleReadout (fun E => T.uvSource (E := E)) e‖ ≤
        (max 1 B.toReal * (σ : ℝ)⁻¹ + C) ^ m *
          Real.exp (-(κ / Real.sqrt 2) *
            Real.sqrt (infraredScale T.native.shell 0 * coefficientRgEdgeTupleDiameter e)) := by
  intro s t C hScale hs₁ hV hNorm hρg hDegree hMargin
  let sN := infraredScale T.native.shell 0
  have hsN_eq : sN = s / 2 := by
    change (T.outer.shell.dStar.val / 2) / (2 : ℝ)^0 =
      (T.outer.shell.dStar.val / (2 : ℝ)^0) / 2
    simp
  have hsN : 0 < sN := hsN_eq ▸ half_pos G.scale_pos
  have hs_le : sN ≤ s := by rw [hsN_eq]; linarith [G.scale_pos]
  have hPos : 0 < t := lt_min one_pos (div_pos (sub_pos.mpr hqx) (by positivity))
  have hσ' : 0 < (σ : ℝ) := by exact_mod_cast hσ
  have hC : 0 < C :=
    mul_pos (zero_lt_one.trans_le (le_max_left ..))
      (mul_pos (by norm_num) (inv_pos.mpr (mul_pos hPos hσ')))
  have hRate : 0 ≤ κ / Real.sqrt 2 := by positivity
  have hRateUV : κ / Real.sqrt 2 ≤ T.spatialWeight.val / Real.sqrt sN := by
    apply (le_div_iff₀ (Real.sqrt_pos.mpr hsN)).mpr
    have h1 : κ / Real.sqrt 2 ≤ κ := div_le_self hκ.le (by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num)
    exact (mul_le_mul h1 (Real.sqrt_le_sqrt hs_le) (Real.sqrt_nonneg _) hκ.le).trans hScale
  have hMarked' : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ ≤
      ENNReal.ofReal B.toReal := by
    rwa [ENNReal.ofReal_toReal hB.ne]
  apply T.uvSource_tuple_le_of_spatialCorrectionBound σ hσ hC hRate hsN hRateUV hMarked'
  intro m hm e
  have hCov (u : SourceWord) (v : Pt) (n : ℕ) (α : Fin n → JetLeg) (z : Fin n → Pt) :=
    T.outerSource_translates_of_markedNorm σ hσ (hMarked.trans_lt hB) v u n α z
  have h := physicalPacketFive_uvCorrectionCoefficient_le_of_outerBudgets T.outer T.outerInput T.bulk
    T.spatialWeight T.fieldWeight σ hσ B hB hMarked hρ hκ.le hCp hx₀ hqx hη G hpoint hScale hs₁ hV
    hNorm hρg hDegree hMargin (fun u v n α z => by
      have hu := congrArg (fun x : ℂ => ‖x‖) (hCov u v n α z)
      rw [norm_mul, renormalizedLatticeCharacter_norm, mul_one] at hu
      cases u <;> exact hu) hm e
  refine h.trans (mul_le_mul ?_ ?_ (Real.exp_nonneg _) (pow_nonneg hC.le _))
  · change x₀ / η * (2 * (t * (σ : ℝ))⁻¹) ^ m ≤
      (max 1 (x₀ / η) * (2 * (t * (σ : ℝ))⁻¹)) ^ m
    rw [mul_pow (max 1 (x₀ / η))]
    exact mul_le_mul_of_nonneg_right
      ((le_max_right (1 : ℝ) (x₀ / η)).trans (le_self_pow₀ (le_max_left 1 _) hm.ne'))
      (by positivity)
  · apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hs_le (coefficientRgEdgeTupleDiameter_nonneg e)))
      (neg_nonpos.mpr hRate)

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
