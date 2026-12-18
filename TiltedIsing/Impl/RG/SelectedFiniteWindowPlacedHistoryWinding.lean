-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowSignedDensityWinding
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPlacedLineWinding
import all TiltedIsing.Impl.Reference.FreeRun
import Mathlib.Tactic

/-! # Central placed history winding at the actual window ratio -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3 Packet7R1 GMT20Parameters

/-- The differentiated line envelope and residual winding give a
quantitative signed BBF density comparison on the common central
translation domain of a placed history. -/
theorem selectedWindowPlacedHistory_winding_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B d a C : ℝ, 0 < B ∧ 0 < d ∧ 0 < a ∧ 0 < C ∧
      let σ₀ := s.val / (4*(1+b*s.val))
      ∀ (i : W.weights × DressedSourceParameter s.val b) (zIn : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        let σ := packet7InitialRadius D/2
        ‖zIn‖ < 1/4 → ∀ (L : ℝ), 1 ≤ R*L →
        ∀ {r q n degree : ℕ} (F : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
          (H : JetKernelOneStepWickHistories F.blackVertex F.whiteVertex)
          (z : Fin (q+q+n) → ℝ × ℝ) (χ ψ : Fin q → Bool) (p e : Fin q → List (Fin 2)),
          let S := H.1.val
          let h := H.2.val
          let u l := z (Fin.castAdd n (Fin.castAdd q l))
          let v k := z (Fin.castAdd n (Fin.natAdd q k))
          let T := torusCovarianceAtRatio D zIn j L χ ψ u v p e
          let P₀ := nativeSquarePlanarPlacementCovarianceAtRatio D zIn j χ ψ u v p e
          let tk l := jetKernelOneStepHistoryBlackEmbedding h l
          let pk l := jetKernelOneStepHistoryWhiteEmbedding h l
          let x l := v (pk l) - u (tk l)
          let k := (∑ l, (p (contractionResidualBlack h l)).length) +
            ∑ l, (e (contractionResidualWhite h l)).length
          let len := (∑ w, Real.sqrt (R * Metric.diam (Set.range (fun k => z ((F.words w).get k))))) +
            ∑ l : Fin S.toList.length, Real.sqrt (R * dist (u (tk l)) (v (pk l)))
          let A l := B * R^(1+((p (tk l)).length + (e (pk l)).length)) *
            Real.exp (-d*Real.sqrt (R*‖x l‖))
          q - S.toList.length ≤ degree →
          (∀ l, (p l).length ≤ 2) → (∀ k, (e k).length ≤ 2) →
          (∀ l : Fin S.toList.length, ‖x l‖ ≤ σ*L/2) →
          (4/5 : ℝ)^degree *
            ‖nativePositionHistoryDensity F T S h - nativePositionHistoryDensity F P₀ S h‖ ≤
            (((S.toList.length : ℝ) + C * Real.exp (a*len)) *
              Real.exp (-min (d*Real.sqrt σ₀) (a*Real.sqrt (σ₀/4))*Real.sqrt (R*L))) *
              ((((384/Real.pi^2)*R)^(q-S.toList.length) * (2*R)^k) * ∏ l, A l) := by
  obtain ⟨C, a, hC, ha, hHistory⟩ := selectedWindowPlacedHistory_signed_difference_le P
  obtain ⟨B, d, hB, hd, hLine⟩ := selectedWindowPlacedLine_windingEnvelope P
  refine ⟨B, d, a, C, hB, hd, ha, hC, ?_⟩
  intro σ₀ i zIn j D R σ hz L hrL r q n degree F H z χ ψ p e S h u v T P₀ tk pk x k len A
    hDeg hD hE hCentral
  let eps := Real.exp (-d*Real.sqrt (R*(σ*L)))
  have hLine' (l : Fin S.toList.length) :=
    hLine i zIn j (hz.le.trans (by norm_num)) L hrL χ ψ u v p e (tk l) (pk l)
      (Nat.add_le_add (hD _) (hE _))
  have h := hHistory i zIn j hz L hrL F H z χ ψ p e hDeg hD hE A eps (Real.exp_pos _).le
    (fun l => ((hLine' l).2 (hCentral l)).1) (fun l => (hLine' l).1)
    (fun l => (((hLine' l).2 (hCentral l)).2).trans_eq (mul_comm _ _))
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hL : 0 < L := pos_of_mul_pos_right (zero_lt_one.trans_le hrL) hR.le
  have hσ : 0 < σ := half_pos (packet7Radius_pos D)
  let w := Real.exp (-min (d*Real.sqrt σ₀) (a*Real.sqrt (σ₀/4))*Real.sqrt (R*L))
  have hWidth : σ₀ ≤ σ := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2.1
  have he₁ : eps ≤ w := by
    dsimp only [eps, w]
    rw [show R*(σ*L) = σ*(R*L) by ring, Real.sqrt_mul hσ.le]
    apply Real.exp_le_exp.mpr
    rw [← mul_assoc]
    have hRate : min (d*Real.sqrt σ₀) (a*Real.sqrt (σ₀/4)) ≤ d*Real.sqrt σ :=
      (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hWidth) hd.le)
    simpa only [neg_mul] using mul_le_mul_of_nonneg_right (neg_le_neg hRate) (Real.sqrt_nonneg _)
  have he₂ : Real.exp (-a*Real.sqrt (R*(σ*L/4))) ≤ w := by
    rw [show R*(σ*L/4) = (σ/4)*(R*L) by ring, Real.sqrt_mul (by positivity)]
    apply Real.exp_le_exp.mpr
    rw [← mul_assoc]
    have hRate : min (d*Real.sqrt σ₀) (a*Real.sqrt (σ₀/4)) ≤ a*Real.sqrt (σ/4) :=
      (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) ha.le)
    simpa only [neg_mul] using mul_le_mul_of_nonneg_right (neg_le_neg hRate) (Real.sqrt_nonneg (R*L))
  refine h.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · calc
      _ ≤ (S.toList.length : ℝ)*w + C*w*Real.exp (a*len) :=
        add_le_add (mul_le_mul_of_nonneg_left he₁ (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he₂ hC.le) (Real.exp_pos _).le)
      _ = _ := by change _ = ((S.toList.length : ℝ) + C*Real.exp (a*len))*w; ring
  · exact mul_nonneg (by positivity) (Finset.prod_nonneg fun l _ => by dsimp only [A]; positivity)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
