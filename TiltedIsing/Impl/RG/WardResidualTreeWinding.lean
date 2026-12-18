-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardNativeResidualWinding
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFWeights
import TiltedIsing.Impl.Reference.ContinuumSelectedParameters
import Mathlib.Tactic

/-! # Charging native residual winding to the placed tree -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- A long residual displacement is paid for by the diameters of the
incoming words and the lengths of the selected spanning tree edges. -/
theorem selectedWardResidualTree_winding_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        let σ := packet7InitialRadius D/2
        ‖nativeStepRatio D g j‖ ≤ 1/2 → ∀ (L : ℝ), 1 ≤ R*L →
        ∀ {r q n degree : ℕ} (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
          (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
          (z : Fin (q+q+n) → ℝ × ℝ) (χ ψ : Fin q → Bool) (d e : Fin q → List (Fin 2)),
          let S := H.1.val
          let h := H.2.val
          let u l := z (Fin.castAdd n (Fin.castAdd q l))
          let v k := z (Fin.castAdd n (Fin.natAdd q k))
          let T := nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ u v d e
          let P₀ := nativeSquarePlanarPlacementCovariance D g j χ ψ u v d e
          let J (M : Matrix (Fin q) (Fin q) ℂ) :=
            ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
              (wickResidualMatrix S A.blackVertex A.whiteVertex M t h).det
          let k := (∑ l, (d (contractionResidualBlack h l)).length) +
            ∑ k, (e (contractionResidualWhite h k)).length
          let len := (∑ w, Real.sqrt (R * Metric.diam (Set.range (fun k => z ((A.words w).get k))))) +
            ∑ l : Fin S.toList.length, Real.sqrt (R * dist
              (u (jetKernelOneStepHistoryBlackEmbedding h l))
              (v (jetKernelOneStepHistoryWhiteEmbedding h l)))
          q - S.toList.length ≤ degree →
          (∀ l k, (d l).length + (e k).length ≤ 4) →
          (4/5 : ℝ)^degree * ‖J P₀ - J T‖ ≤
            (((384/Real.pi^2)*R)^(q-S.toList.length) * (2*R)^k) *
              (C * Real.exp (-a*Real.sqrt (R*(σ*L/4))) * Real.exp (a*len)) := by
  obtain ⟨C, a, hC, ha, hWind⟩ := selectedWardNativeResidual_winding_le P
  refine ⟨C, a, hC, ha, ?_⟩
  intro i g j D R σ hz L hrL r q n degree A H z χ ψ d e S h u v T P₀ J k len hDeg hDirs
  have hR : 0 < R := by dsimp only [R]; positivity
  have hL : 0 < L := pos_of_mul_pos_right (zero_lt_one.trans_le hrL) hR.le
  have hwidth := packet7C3SelectedChart_gaussianWidth_mem_compact P i
  have hσ : 0 < σ := hwidth.1.trans_le hwidth.2.1
  have hσ₁ : σ ≤ 1/2 := hwidth.2.2
  have hlen : 0 ≤ len := add_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
    (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  refine hWind i g j hz L hrL S A.blackVertex A.whiteVertex H.1.property h hDeg χ ψ u v d e
    (Real.sqrt (R*(σ*L/4))) len ?_ hlen hDirs ?_
  · apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_right hσ₁ hL.le]) hR.le
  · intro hshort l k
    by_contra! hfar
    let p := Fin.castAdd n (Fin.castAdd q (contractionResidualBlack h l))
    let q₀ := Fin.castAdd n (Fin.natAdd q (contractionResidualWhite h k))
    have hdist : σ*L/4 ≤ dist (z p) (z q₀) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hσ).le] at hfar
      rw [dist_comm, dist_eq_norm]
      change σ*L/4 ≤ ‖v (contractionResidualWhite h k) - u (contractionResidualBlack h l)‖
      rw [← div_eq_inv_mul] at hfar
      calc
        _ = (L/4)*σ := by ring
        _ ≤ _ := ((lt_div_iff₀ hσ).mp hfar).le
    exact (not_le_of_gt hshort) (jetBBF_metric_winding_charge A H 0 z R (σ*L/4) hR.le p q₀ hdist)

end TiltedIsing.Impl.RG.Weak51.WardMerger
