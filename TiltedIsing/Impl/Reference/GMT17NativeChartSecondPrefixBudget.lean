-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartSecondTopBudget
import TiltedIsing.Impl.Reference.GMT17NativeChartSamplerSeed
import TiltedIsing.Impl.RG.CommonSignedTreeKernelRootReassembly
import TiltedIsing.Impl.RG.JetKernelLocalBound
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedShellBound
import Mathlib.Tactic

/-! # Both activity budgets on the actual prepared second chart input -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem one_add_inv_norm_le_two {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖(1 + z)⁻¹‖ ≤ 2 := by
  have h := norm_add_le (1 + z) (-z)
  rw [add_neg_cancel_right, norm_neg, norm_one] at h
  rw [norm_inv, inv_le_iff_one_le_mul₀ (by linarith : 0 < ‖1 + z‖)]
  linarith

/-- On the exact calibrated restart, the full prepared kernel is
linear in the size of the history and its sextic-and-higher sectors
are quadratic. The first norm includes the prescribed residual mass,
slope and quartic. The second norm follows through the actual trim
by the high-degree identity. -/
theorem chartCalibratedSecond_prepared_budgets_of_topShellControl
    (D : InfraredShellData) (v : JetFlowLocalVector) {κ b c₁ cΓ : ℝ}
    (hκ : 0 < κ) (hb : 1 ≤ b)
    (P : JetKernelTreeShellControl ((chartTwoStartUnitCandidate D).pair
      (fun _ : Fin 1 => (v, 0))) (Real.sqrt 2 * κ) (infraredScale D 0) c₁ cΓ)
    (hres : (2 : ℝ)^(-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / (2 * b)) ≤ 1)
    (hTrim : ∃ T : ℝ, 0 < T ∧ ∀ K : JetKernel chartCellFermi,
      K.FiniteAt (Real.sqrt 2 * κ) (2 * b) (infraredScale D 1) →
        ((chartCellCandidate D).rem 1 K).normAt κ (2 * b) (infraredScale D 1) ≤
          ENNReal.ofReal T * K.normAt (Real.sqrt 2 * κ) (2 * b) (infraredScale D 1)) :
    ∃ r X Y : ℝ, 0 < r ∧ 0 ≤ X ∧ 0 ≤ Y ∧ ∀ (a : ℝ) (h : Hist 1) (η : ℝ),
      0 ≤ η → η ≤ r → |bareCoordinate a| / 4 ≤ η →
      ‖KernelChart.z h‖ ≤ 1 / 2 →
      (∀ ω, ‖(h (Fin.last 1)).1.1 ω‖ ≤ η) →
      (∀ ω k, ‖(h (Fin.last 1)).1.2.1 ω k‖ ≤ η) →
      ‖(h (Fin.last 1)).1.2.2‖ ≤ 2 * η →
      let C := chartTwoStartUnitCandidate D
      let B := C.step (fun _ : Fin 1 => (v, 0)) (chartCellBare a)
      let V := C.input h (C.next (j := 0) h B)
      V.normAt κ b (infraredScale D 1) ≤ ENNReal.ofReal (X * η) ∧
        (chartHigherDegree V).normAt κ b (infraredScale D 1) ≤ ENNReal.ofReal (Y * η ^ 2) := by
  let θ := Real.sqrt 2 * κ
  let s := infraredScale D 1
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  have hκθ : κ ≤ θ := by
    have h := Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h hκ.le
  obtain ⟨r, C₀, H₀, hr, hC₀, hH₀, hTop⟩ :=
    chartCalibratedTop_budgets_of_shellControl D v hθ (by linarith : 1 ≤ 2 * b) P hres
  obtain ⟨T, hT, HTrim⟩ := hTrim
  obtain ⟨E, hE, HEmbed⟩ := chartCellEmbed_normAt_le_at_scale D 1 κ (2 * b)
  let X := E + 4 * T * C₀ + 2 * b ^ 4
  let Y := 16 * H₀
  refine ⟨r / 4, X, Y, by positivity, by dsimp only [X]; positivity, by dsimp only [Y]; positivity, ?_⟩
  intro a h η hη hηr ha hz hν hv hu C B V
  let l : JetLocalCoefficients := ⟨(h (Fin.last 1)).1.1, (h (Fin.last 1)).1.2.1, 0⟩
  let ξ := 1 + KernelChart.z h
  let R := C.rem 1 B
  let U := C.embed 1 l
  let Q := jetLocalQuartic chartCellFermi (h (Fin.last 1)).1.2.2
  have hh : |bareCoordinate a| ≤ 4 * η := by linarith
  obtain ⟨hB, hBH⟩ := hTop a (by linarith)
  have hR : R.normAt κ (2 * b) s ≤ ENNReal.ofReal (4 * T * C₀ * η) := by
    have h := HTrim B (hB.trans_lt ENNReal.ofReal_lt_top)
    refine h.trans ((mul_le_mul' le_rfl hB).trans ?_)
    rw [← ENNReal.ofReal_mul hT.le]
    exact ENNReal.ofReal_le_ofReal (by
      nlinarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg hT.le hC₀)])
  have hMag : (l.magnitude : ℝ) ≤ η := by
    have hnν (w : Fin 2) : ‖l.nu w‖₊ ≤ Real.toNNReal η := by
      change ‖l.nu w‖ ≤ (Real.toNNReal η : ℝ)
      rw [Real.toNNReal_of_nonneg hη]
      exact hν w
    have hnv (wa : Fin 2 × Fin 2) : ‖l.slope wa.1 wa.2‖₊ ≤ Real.toNNReal η := by
      change ‖l.slope wa.1 wa.2‖ ≤ (Real.toNNReal η : ℝ)
      rw [Real.toNNReal_of_nonneg hη]
      exact hv wa.1 wa.2
    have hu : l.magnitude ≤ Real.toNNReal η := by
      unfold JetLocalCoefficients.magnitude
      exact max_le (max_le (Finset.sup_le fun w _ => hnν w) (Finset.sup_le fun wa _ => hnv wa))
        (by change ‖(0 : ℂ)‖₊ ≤ _; simp)
    have hh : (l.magnitude : ℝ) ≤ (Real.toNNReal η : ℝ) := by exact_mod_cast hu
    rwa [Real.toNNReal_of_nonneg hη] at hh
  have hU : U.normAt κ (2 * b) s ≤ ENNReal.ofReal (E * η) :=
    (HEmbed l).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hMag hE.le))
  have hQ : Q.normAt κ b s ≤ ENNReal.ofReal (2 * b ^ 4 * η) :=
    (jetLocalQuartic_normAt_le _ _ _ _ _ hs).trans
      (ENNReal.ofReal_le_ofReal (by nlinarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ b ^ 4)]))
  have hξ : ‖ξ⁻¹‖ ≤ 2 := one_add_inv_norm_le_two hz
  have hn (K : JetKernel chartCellFermi) : (K.normalize ξ).normAt κ b s ≤ K.normAt κ (2 * b) s := by
    rw [mul_comm]
    exact normalize_normAt_le_of_degree_reserve K ξ (zero_le_one.trans hb) hs.le (by norm_num) hξ
  constructor
  · have he : V = ((U.add R).normalize ξ).add Q := chartCalibratedRestart_input D h B
    rw [he]
    refine (JetKernel.add_normAt_le _ _ κ b s hs.le).trans
      ((add_le_add ((hn (U.add R)).trans ((U.add_normAt_le R κ (2 * b) s hs.le).trans
        (add_le_add hU hR))) hQ).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp only [X]
    ring
  · rw [show chartHigherDegree V = (chartHigherDegree B).normalize ξ from
      chartCalibratedRestart_higherDegree D h B]
    exact (hn (chartHigherDegree B)).trans
      (((chartHigherDegree B).normAt_le_of_spatialWeight_le (ρ := 2 * b) hs.le hκθ).trans
        (hBH.trans (ENNReal.ofReal_le_ofReal (by
          dsimp only [Y]
          nlinarith only [mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) hh 2) hH₀]))))

end TiltedIsing.Impl.Reference.GMT17Native
