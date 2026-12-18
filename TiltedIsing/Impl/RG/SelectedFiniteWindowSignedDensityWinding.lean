-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowResidualWinding
public import TiltedIsing.Impl.Reference.PositionShellRows
import TiltedIsing.Impl.RG.SelectedMovingRatioResidual
import TiltedIsing.Impl.RG.ReferencePlanarShellProductDifference
import Mathlib.Tactic

/-! # Signed placed Wick densities at the finite-window ratio -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3 Packet7R1 GMT20Parameters

/-- Compare the signed torus and planar densities on one placed Wick
history. The line defect is charged once on the tree and the residual
defect carries the spare endpoint and tree length. -/
theorem selectedWindowPlacedHistory_signed_difference_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (zIn : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        let σ := packet7InitialRadius D/2
        ‖zIn‖ < 1/4 → ∀ (L : ℝ), 1 ≤ R*L →
        ∀ {r q n degree : ℕ} (F : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
          (H : JetKernelOneStepWickHistories F.blackVertex F.whiteVertex)
          (z : Fin (q+q+n) → ℝ × ℝ) (χ ψ : Fin q → Bool) (d e : Fin q → List (Fin 2)),
          let S := H.1.val
          let h := H.2.val
          let u l := z (Fin.castAdd n (Fin.castAdd q l))
          let v k := z (Fin.castAdd n (Fin.natAdd q k))
          let T := torusCovarianceAtRatio D zIn j L χ ψ u v d e
          let P₀ := nativeSquarePlanarPlacementCovarianceAtRatio D zIn j χ ψ u v d e
          let tk l := jetKernelOneStepHistoryBlackEmbedding h l
          let pk l := jetKernelOneStepHistoryWhiteEmbedding h l
          let k := (∑ l, (d (contractionResidualBlack h l)).length) +
            ∑ l, (e (contractionResidualWhite h l)).length
          let len := (∑ w, Real.sqrt (R * Metric.diam (Set.range (fun k => z ((F.words w).get k))))) +
            ∑ l : Fin S.toList.length, Real.sqrt (R * dist (u (tk l)) (v (pk l)))
          q - S.toList.length ≤ degree →
          (∀ l, (d l).length ≤ 2) → (∀ k, (e k).length ≤ 2) →
          ∀ (A : Fin S.toList.length → ℝ) (ε : ℝ), 0 ≤ ε →
          (∀ l, ‖T (tk l) (pk l)‖ ≤ A l) → (∀ l, ‖P₀ (tk l) (pk l)‖ ≤ A l) →
          (∀ l, ‖T (tk l) (pk l) - P₀ (tk l) (pk l)‖ ≤ ε * A l) →
          (4/5 : ℝ)^degree *
            ‖nativePositionHistoryDensity F T S h - nativePositionHistoryDensity F P₀ S h‖ ≤
            ((S.toList.length : ℝ) * ε + C * Real.exp (-a*Real.sqrt (R*(σ*L/4))) * Real.exp (a*len)) *
              ((((384/Real.pi^2)*R)^(q-S.toList.length) * (2*R)^k) * ∏ l, A l) := by
  obtain ⟨C, a, hC, ha, hWind⟩ := selectedWindowResidualTree_winding_atRatio P
  refine ⟨C, a, hC, ha, ?_⟩
  intro i zIn j D R σ hz L hrL r q n degree F H z χ ψ d e S h u v T P₀ tk pk k len
    hDeg hD hE A ε hε ht hp hd
  let J (M : Matrix (Fin q) (Fin q) ℂ) :=
    ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S F.blackVertex F.whiteVertex M t h).det
  let b := ((384/Real.pi^2)*R)^(q-S.toList.length) * (2*R)^k
  let η := C * Real.exp (-a*Real.sqrt (R*(σ*L/4))) * Real.exp (a*len)
  let p := (4/5 : ℝ)^degree
  let tx := contractionCovarianceProduct T h
  let px := contractionCovarianceProduct P₀ h
  let sgn := F.wickSign * (contractionHistorySign h : ℂ)
  have hsign : ‖sgn‖ = 1 := by
    obtain ⟨τ, hτ⟩ := F.wickSign_is_unit_sign
    rw [show sgn = F.wickSign * (contractionHistorySign h : ℂ) from rfl, hτ, norm_mul,
      firstTree_unitSign_norm, firstTree_unitSign_norm, one_mul]
  have hJ : ‖J T‖ ≤ b := by
    let I := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
    let : IsFiniteMeasure (volume.restrict I) := ⟨by simp [I, Real.volume_Icc_pi]⟩
    have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    have hL : 0 < L := pos_of_mul_pos_right (zero_lt_one.trans_le hrL) hR.le
    have hz' : ‖zIn‖ ≤ 1/2 := hz.le.trans (by norm_num)
    have h₀ := norm_integral_le_of_norm_le_const (μ := volume.restrict I)
      (Filter.Eventually.of_forall fun t => norm_selectedTorusWickResidualDet_le_atRatio
        D zIn j hL hz' χ ψ u v d e S F.blackVertex F.whiteVertex t h)
    simpa [I, J, b, T, torusCovarianceAtRatio, Real.volume_Icc_pi, Measure.real] using h₀
  have hΔ : p * ‖J T - J P₀‖ ≤ b * η := by
    rw [norm_sub_rev]
    exact hWind i zIn j hz L hrL F H z χ ψ d e hDeg hD hE
  have hLines : ‖tx - px‖ ≤ (S.toList.length : ℝ) * ε * ∏ l, A l := by
    simpa only [tx, px, jetKernelOneStep_history_covariance_prod, Finset.card_univ, Fintype.card_fin] using
      referencePlanar_norm_prod_sub_le_marked Finset.univ (fun l => T (tk l) (pk l))
        (fun l => P₀ (tk l) (pk l)) A ε hε (fun l _ => ht l) (fun l _ => hp l) (fun l _ => hd l)
  have hProd : ‖px‖ ≤ ∏ l, A l := by
    rw [show px = ∏ l, P₀ (tk l) (pk l) from jetKernelOneStep_history_covariance_prod P₀ h, norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun l _ => hp l)
  have hp₀ : 0 ≤ p := by dsimp only [p]; positivity
  have hp₁ : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  change p * ‖sgn * tx * J T - sgn * px * J P₀‖ ≤ _
  rw [show sgn * tx * J T - sgn * px * J P₀ =
    sgn * ((tx-px)*J T + px*(J T-J P₀)) by ring, norm_mul, hsign, one_mul]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hp₀).trans ?_
  rw [mul_add, norm_mul, norm_mul]
  calc
    _ = p*(‖tx-px‖*‖J T‖) + ‖px‖*(p*‖J T-J P₀‖) := by ring
    _ ≤ 1 * (((S.toList.length : ℝ)*ε * ∏ l, A l)*b) + (∏ l, A l)*(b*η) := by
      exact add_le_add
        (mul_le_mul hp₁ (mul_le_mul hLines hJ (norm_nonneg _) ((norm_nonneg _).trans hLines))
          (by positivity) zero_le_one)
        (mul_le_mul hProd hΔ (by positivity) ((norm_nonneg _).trans hProd))
    _ = _ := by change _ = ((S.toList.length : ℝ)*ε+η)*(b*∏ l, A l); ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
