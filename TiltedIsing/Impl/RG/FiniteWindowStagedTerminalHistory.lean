-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedTerminalGram
public import TiltedIsing.Impl.RG.FiniteWindowStagedWordCoord
import TiltedIsing.Impl.RG.FiniteWindowStagedWordTerms
import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveRows
import TiltedIsing.Impl.RG.FiniteWindowStagedMixedLineCost

/-! # Fully contracted history price at the joint stop -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference
open Packet7R1 TwoBlock

/-- The terminal history spends one covariance per pair, including the
residual determinant, and one scale factor per derivative. -/
theorem stagedTerminalHistory_enorm_le
    (w : Window) (hSize : 8 ≤ packet9TorusSize w.D w.L 0) {r q t : ℕ}
    (tt : Fin r → StagedTerm w) (A : GaussianOccurrenceFamily (Fin r) (q+q+t))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (bl wh : Fin q → Σ i, Fin (tt i).f) (y : ∀ i, Pos (tt i).f 0) :
    let j := jointStop w
    let R := stagedScale j
    let G := 169 / (4 * Real.pi)
    let d (a : Σ i, Fin (tt i).f) := ((tt a.1).rdirs a.2).length
    let J (a : Σ i, Fin (tt i).f) := stagedJet w ((tt a.1).β a.2)
      ((tt a.1).rdirs a.2) (y a.1 (.inl a.2))
    let C := Matrix.of fun a b => stagedCovPair (low w j) (J (bl a)) (J (wh b))
    ‖nativePositionHistoryDensity A C H.1.val H.2.val‖ₑ ≤
      ENNReal.ofReal ((G*R)^q * (2*R)^((∑ l, d (bl l)) + ∑ l, d (wh l))) := by
  classical
  intro j R G d J C
  let S := H.1.val
  let h := H.2.val
  let B := contractionResidualBlack h
  let W := contractionResidualWhite h
  let I := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
  have hR : 0 < R := stagedScale_pos _
  have hG : 0 ≤ G := by unfold G; positivity
  have hGram (a : Σ i, Fin (tt i).f) (p : Bool) :
      Real.sqrt (∑ i, ‖low w j i‖ * ‖J a (phiIdx i p)‖ ^ 2) ≤
        Real.sqrt (G*R) * (2*R)^(d a) := by
    have h := stagedLowCov_jet_normSq_le w hSize ((tt a.1).β a.2) ((tt a.1).rdirs a.2)
      ((tt a.1).rdirs_dir a.2) (y a.1 (.inl a.2)) p
    refine (Real.sqrt_le_sqrt h).trans_eq ?_
    change Real.sqrt (G*R*(2*R)^(2*d a)) = _
    rw [Real.sqrt_mul (by positivity), pow_mul', Real.sqrt_sq (by positivity)]
  let E := (∑ l, d (bl (B l))) + ∑ l, d (wh (W l))
  let k := S.toList.length
  have hDet (z : S → ℝ) : ‖(wickResidualMatrix S A.blackVertex A.whiteVertex C z h).det‖ ≤
      (G*R)^(q-k) * (2*R)^E := by
    refine (norm_wickResidualDet_stagedCovPair_le (low w j) (J ∘ bl) (J ∘ wh)
      S A.blackVertex A.whiteVertex z h).trans ?_
    calc
      _ ≤ (∏ l : Fin (q-k), Real.sqrt (G*R) * (2*R)^(d (bl (B l)))) *
          (∏ l : Fin (q-k), Real.sqrt (G*R) * (2*R)^(d (wh (W l)))) := by
        gcongr with l
        · exact hGram _ false
        · exact hGram _ true
      _ = _ := by
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
        let a := ∑ l, d (bl (B l))
        let b := ∑ l, d (wh (W l))
        change (Real.sqrt (G*R)^(q-k) * (2*R)^a) *
          (Real.sqrt (G*R)^(q-k) * (2*R)^b) = (G*R)^(q-k) * (2*R)^(a+b)
        calc
          _ = (Real.sqrt (G*R)^(q-k) * Real.sqrt (G*R)^(q-k)) * ((2*R)^a * (2*R)^b) := by
            ac_rfl
          _ = _ := by rw [← mul_pow, Real.mul_self_sqrt (by positivity), ← pow_add]
  letI : IsFiniteMeasure (volume.restrict I) := ⟨by simp [I, Real.volume_Icc_pi]⟩
  have hIntegral : ‖∫ z in I, (wickResidualMatrix S A.blackVertex A.whiteVertex C z h).det‖ ≤
      (G*R)^(q-k) * (2*R)^E := by
    simpa [I, Measure.real, Real.volume_Icc_pi] using
      norm_integral_le_of_norm_le_const (μ := volume.restrict I) (Filter.Eventually.of_forall hDet)
  let b := jetKernelOneStepHistoryBlackEmbedding h
  let e := jetKernelOneStepHistoryWhiteEmbedding h
  have hLine (l : Fin k) : ‖C (b l) (e l)‖ ≤ (G*R) * (2*R)^(d (bl (b l)) + d (wh (e l))) :=
    stagedLowCovPair_jets_le w hSize _ _ _ _ ((tt _).rdirs_dir _) ((tt _).rdirs_dir _) _ _
  have hProd : ‖contractionCovarianceProduct C h‖ ≤
      (G*R)^k * (2*R)^(∑ l, (d (bl (b l)) + d (wh (e l)))) := by
    rw [jetKernelOneStep_history_covariance_prod, norm_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun l _ => hLine l)).trans_eq ?_
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_pow_eq_pow_sum, mul_pow]
    rfl
  have hSign : ‖A.wickSign‖ = 1 := by
    obtain ⟨ε, hε⟩ := A.wickSign_is_unit_sign
    rw [hε]
    exact firstTree_unitSign_norm ε
  rw [← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  simp only [nativePositionHistoryDensity, norm_mul, hSign, firstTree_unitSign_norm, one_mul]
  refine (mul_le_mul hProd hIntegral (norm_nonneg _) (by positivity)).trans_eq ?_
  have hOrder := stagedMixedContractionDerivativeOrder_eq h (d ∘ bl) (d ∘ wh)
  simp only [Function.comp_apply] at hOrder
  change (∑ l, (d (bl (b l)) + d (wh (e l)))) + E = _ at hOrder
  have hk : k ≤ q := contractionHistory_le h
  rw [mul_mul_mul_comm, ← pow_add, ← pow_add, Nat.add_sub_of_le hk, hOrder]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
