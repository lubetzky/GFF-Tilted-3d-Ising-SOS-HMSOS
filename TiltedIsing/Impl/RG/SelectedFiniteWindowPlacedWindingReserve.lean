-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPlacedHistoryWinding
import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit
import TiltedIsing.Impl.Reference.PositionPlaneLineMass
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryHistoryMoment
import Mathlib.Tactic

/-! # Spatial reserve for window history winding -/

public section

open Filter
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3 Packet7R1 GMT20Parameters

/-- The spatial exponent charged by the signed winding density can be
made smaller than a quarter of the line decay. On configurations exceeding the
winding length, the ordinary absolute density pays for the weakening. -/
theorem selectedWindowPlacedHistory_winding_le_with_lineReserve
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ηmax : ℝ) (hηmax : 0 < ηmax) :
    ∃ B d a c C : ℝ, 0 < B ∧ 0 < d ∧ 0 < a ∧ a ≤ d/4 ∧ a ≤ ηmax ∧ 0 < c ∧ 0 < C ∧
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
            (((S.toList.length : ℝ) + C) * Real.exp (a*len - c*Real.sqrt (R*L))) *
              ((((384/Real.pi^2)*R)^(q-S.toList.length) * (2*R)^k) * ∏ l, A l) := by
  obtain ⟨B₀, d₀, a₀, C₀, hB₀, hd₀, ha₀, hC₀, hHistory⟩ := selectedWindowPlacedHistory_winding_le P
  obtain ⟨B₁, d₁, hB₁, hd₁, hLine⟩ := selectedWindowPlacedLine_windingEnvelope P
  let B := max B₀ B₁
  let d := min d₀ d₁
  let t := min 1 (min (d/(4*a₀)) (ηmax/a₀))
  let a := t*a₀
  let σ₀ := s.val / (4*(1+b*s.val))
  let c₀ := min (d₀*Real.sqrt σ₀) (a₀*Real.sqrt (σ₀/4))
  let c := t*c₀
  let C := max 2 C₀
  have hB : 0 < B := hB₀.trans_le (le_max_left _ _)
  have hd : 0 < d := lt_min hd₀ hd₁
  have ht : 0 < t := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have ht₁ : t ≤ 1 := min_le_left _ _
  have hσ₀ : 0 < σ₀ := by dsimp only [σ₀]; positivity [s.property, P.hb]
  have hc₀ : 0 < c₀ := lt_min (by positivity) (by positivity)
  have ha : 0 < a := mul_pos ht ha₀
  have ha' : a ≤ d/4 := by
    have ht₂ : t ≤ d/(4*a₀) := (min_le_right _ _).trans (min_le_left _ _)
    have h := (le_div_iff₀ (by positivity)).mp ht₂
    dsimp only [a]
    linarith
  have haCap : a ≤ ηmax := (le_div_iff₀ ha₀).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨B,d,a,c,C,hB,hd,ha,ha',haCap,mul_pos ht hc₀,
    (by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _), ?_⟩
  intro i zIn j D R σ hz L hrL r q n degree F H z χ ψ p e S h u v T P₀ tk pk x k len A
    hDeg hD hE hCentral
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hL : 0 < L := pos_of_mul_pos_right (zero_lt_one.trans_le hrL) hR.le
  let A' (l : Fin S.toList.length) (B' d' : ℝ) :=
    B' * R^(1+((p (tk l)).length + (e (pk l)).length)) * Real.exp (-d'*Real.sqrt (R*‖x l‖))
  let M := (((384/Real.pi^2)*R)^(q-S.toList.length) * (2*R)^k) * ∏ l, A l
  have hM : 0 ≤ M := mul_nonneg (by positivity) (Finset.prod_nonneg fun l _ => by dsimp only [A]; positivity)
  have hDom (l : Fin S.toList.length) (B' d' : ℝ) (hB' : B' ≤ B) (hd' : d ≤ d') :
      A' l B' d' ≤ A l := by
    apply mul_le_mul (mul_le_mul_of_nonneg_right hB' (by positivity)) _ (Real.exp_pos _).le (by positivity)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg hd') (Real.sqrt_nonneg _)
  let y := a₀*len-c₀*Real.sqrt (R*L)
  have hy : a*len-c*Real.sqrt (R*L) = t*y := by dsimp only [a,c,y]; ring
  have hlen : 0 ≤ len := add_nonneg (Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _))
    (Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _))
  rw [hy]
  by_cases hy₀ : 0 ≤ y
  · have hz' : ‖zIn‖ ≤ 1/2 := hz.le.trans (by norm_num)
    have hTor (L' : ℝ) (hL' : L ≤ L') :
        ‖nativePositionHistoryDensity F (torusCovarianceAtRatio D zIn j L' χ ψ u v p e) S h‖ ≤ M := by
      have hrL' := hrL.trans (mul_le_mul_of_nonneg_left hL' hR.le)
      have hLine' (l : Fin S.toList.length) :
          ‖torusCovarianceAtRatio D zIn j L' χ ψ u v p e (tk l) (pk l)‖ ≤ A l := by
        have hh := hLine i zIn j hz' L' hrL' χ ψ u v p e (tk l) (pk l)
          (Nat.add_le_add (hD _) (hE _))
        have hCentral' := (hCentral l).trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL' (packet7InitialRadius_half_pos D).le)
            (by norm_num))
        exact ((hh.2 hCentral').1).trans (hDom l B₁ d₁ (le_max_right _ _) (min_le_right _ _))
      have hProd :
          ‖contractionCovarianceProduct (torusCovarianceAtRatio D zIn j L' χ ψ u v p e) h‖ ≤
            ∏ l, A l := by
        rw [jetKernelOneStep_history_covariance_prod, norm_prod]
        exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun l _ => hLine' l)
      have hT := norm_torusHistoryDensity_le_atRatio D zIn j (hL.trans_le hL') hz' F χ ψ u v p e S h
      exact (hT.trans (mul_le_mul_of_nonneg_right hProd (by positivity))).trans_eq (mul_comm _ _)
    have hPlane : ‖nativePositionHistoryDensity F P₀ S h‖ ≤ M := by
      have hMatrix : Tendsto (fun L' : ℝ => torusCovarianceAtRatio D zIn j L' χ ψ u v p e)
          atTop (𝓝 P₀) :=
        selectedTorusWickMatrix_tendsto_of_moving_ratio P i j (fun _ => zIn) zIn
          tendsto_const_nhds hz χ ψ u v p e hD hE
      have hLim := ((continuous_nativePositionHistoryDensity F S H.1.property h).tendsto P₀).comp hMatrix
      exact le_of_tendsto hLim.norm ((eventually_ge_atTop L).mono fun L' hL' => hTor L' hL')
    have hT' := hTor L le_rfl
    calc
      _ ≤ (1 : ℝ)*(M+M) := mul_le_mul (pow_le_one₀ (by norm_num) (by norm_num))
        ((norm_sub_le _ _).trans (add_le_add hT' hPlane)) (norm_nonneg _) zero_le_one
      _ = 2*M := by ring
      _ ≤ ((S.toList.length : ℝ)+C)*M := mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))) hM
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (mul_nonneg ht.le hy₀))) hM
  · have h := hHistory i zIn j hz L hrL F H z χ ψ p e hDeg hD hE hCentral
    have hCoefficient :
        (((S.toList.length : ℝ)+C₀*Real.exp (a₀*len))*Real.exp (-c₀*Real.sqrt (R*L))) ≤
          ((S.toList.length : ℝ)+C)*Real.exp (t*y) := by
      calc
        _ ≤ (((S.toList.length : ℝ)+C)*Real.exp (a₀*len))*Real.exp (-c₀*Real.sqrt (R*L)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          rw [add_mul]
          exact add_le_add
            (le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_exp (mul_nonneg ha₀.le hlen)))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
        _ = ((S.toList.length : ℝ)+C)*Real.exp y := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          dsimp only [y]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (by simpa only [one_mul] using mul_le_mul_of_nonpos_right ht₁ (le_of_not_ge hy₀))) (by positivity)
    exact h.trans (mul_le_mul hCoefficient
      (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
        (fun l _ => by dsimp only [A']; positivity)
        (fun l _ => hDom l B₀ d₀ (le_max_left _ _) (min_le_left _ _))) (by positivity))
      (by positivity) (by positivity))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
