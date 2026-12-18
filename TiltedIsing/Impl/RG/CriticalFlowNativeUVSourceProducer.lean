-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeUVSourceOrders
public import TiltedIsing.Impl.RG.CriticalFlowNativeUVSourceAnalytic
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOrderedTranslation
import Mathlib.Tactic

/-! # Analytic UV response at the compensated endpoint -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge Packet3 Weak51
open scoped ENNReal NNReal

local instance packetFiveUVProducerFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

variable {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The full compensated UV source term is analytic on a finite-support
polydisc fixed by the marked radius and numerical budgets. The signed
first-step translation law supplies covariance of each allocated
child, and the connected correction uses the same compensated endpoint. -/
theorem uvSource_hasPowerSeries_of_compensatedBudgets
    (T : Packet8NativeTrajectoryAt hb hx w d)
    (σ : ℝ≥0) (hσ : 0 < σ) (B : ℝ≥0∞) (hB : B < ⊤)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ ≤ B)
    {κ ρ Ci Cg Cp q x₀ η : ℝ}
    (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hCp : 0 ≤ Cp) (hx₀ : 0 < x₀) (hqx : q < x₀) (hη : 0 < η)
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
    ∀ E, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (T.uvSource (E := E)) p 0
      (ENNReal.ofReal (min (σ : ℝ) (1 / (2 * C * (E.card + 1))))) := by
  intro s t C hScale hs₁ hV hNorm hρg hDegree hMargin E
  have hPos : 0 < t := lt_min one_pos (div_pos (sub_pos.mpr hqx) (by positivity))
  have hσ' : 0 < (σ : ℝ) := by exact_mod_cast hσ
  let U : SourceWord → Raw := fun
    | [] => T.outerInput.value
    | e :: es => firstStepOrderedSourceEndpoint T.bulk T.outer.shell.p (e, es)
  have hMarked' := hMarked.trans_lt hB
  have hCov (u : SourceWord) (v : Pt) (n : ℕ) (α : Fin n → JetLeg) (z : Fin n → Pt) :
      ‖U (u.map (fun f => (f.1 + selectedPatchFourierCoord v, f.2))) n α (fun j => z j + v)‖ =
        ‖U u n α z‖ := by
    cases u with
    | nil => simp only [List.map_nil, U, T.outerInput.translate, norm_mul,
        renormalizedLatticeCharacter_norm, mul_one]
    | cons e es =>
      let l := e :: es
      let f (a : CoefficientRgEdge) := (a.1 + selectedPatchFourierCoord v, a.2)
      have he : (l.map f).get = (f ∘ l.get) ∘ Fin.cast (List.length_map (as := l) f) := by
        funext j
        simp only [List.get_eq_getElem, List.getElem_map, Function.comp_apply]
        rfl
      let X (E' : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E') :=
        coefficientRgFirstStepSourceField T.bulk T.outer.shell.p A n α (fun j => z j + v)
      change ‖coefficientRgSourceTupleReadout X (l.map f).get‖ = _
      rw [he, sourceTupleReadout_cast X (List.length_map (as := l) f).symm]
      have hflip : selectedPatchFourierCoord (selectedPatchFourierCoord v) = v := by
        ext <;> simp [selectedPatchFourierCoord]
      have h := sourceTupleReadout_translate_signed T.split (T.packetOne.K T.weight)
        T.packetOne.packingSize (T.packetOne.packing T.weight) T.sites T.parameter
        T.spatialWeight T.fieldWeight σ hσ hMarked' T.outer.shell.p n α z l.get
        (selectedPatchFourierCoord v)
      dsimp only at h
      rw [hflip] at h
      change ‖coefficientRgSourceTupleReadout X (f ∘ l.get)‖ =
        ‖coefficientRgSourceTupleReadout
          (fun E' A => coefficientRgFirstStepSourceField T.bulk T.outer.shell.p (F := E') A n α z)
          l.get‖
      rw [show coefficientRgSourceTupleReadout X (f ∘ l.get) = _ from h,
        norm_mul, renormalizedLatticeCharacter_norm, mul_one]
      rfl
  have hCorr {m : ℕ} (hm : 0 < m) (e : Fin m → CoefficientRgEdge) :=
    physicalPacketFive_uvCorrectionCoefficient_le_of_outerBudgets T.outer T.outerInput T.bulk
    T.spatialWeight T.fieldWeight σ hσ B hB hMarked hρ hκ hCp hx₀ hqx hη G hpoint hScale hs₁ hV
    hNorm hρg hDegree hMargin hCov hm e
  have hC : 0 < C :=
    mul_pos (zero_lt_one.trans_le (le_max_left ..)) (mul_pos (by norm_num) (inv_pos.mpr (mul_pos hPos hσ')))
  refine T.uvSource_hasPowerSeries_of_correctionBound σ hσ hMarked' hC (fun hm e => ?_) E
  refine (hCorr hm e).trans ?_
  dsimp only [C]
  have hExp : Real.exp (-(κ / Real.sqrt 2) * Real.sqrt (s * coefficientRgEdgeTupleDiameter e)) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hκ (Real.sqrt_nonneg _)))
        (Real.sqrt_nonneg _))
  have hR : 0 ≤ 2 * (t * (σ : ℝ))⁻¹ := by positivity
  conv_rhs => rw [mul_pow]
  exact (mul_le_of_le_one_right (by positivity) hExp).trans
    (mul_le_mul_of_nonneg_right ((le_max_right 1 (x₀/η)).trans
      (le_self_pow₀ (le_max_left 1 _) hm.ne')) (pow_nonneg hR _))

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
