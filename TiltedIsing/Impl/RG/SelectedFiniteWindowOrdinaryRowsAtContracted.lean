-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryRowsAtSuccessor
import all TiltedIsing.Impl.RG.SelectedFiniteWindowNativeRetainedPrice
import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedUnaryEnvelope
import TiltedIsing.Impl.RG.SelectedFiniteWindowTrimBranchPrice

/-! # The proper unary and connected Taylor branches at a common pair of ratios -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The ordinary Taylor branches with a contraction spend the proper
unary reserve and the quadratic connected price at either evaluation
period. The uncontracted carry is excluded by its cut indices. -/
theorem selectedFiniteWindowOrdinaryContractedBranchesAt_le_of_wordPrice
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, ∃ C : ℝ≥0∞, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ C < ⊤ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (S : ℝ) (hS : 0 < S)
      (z ζ : ℂ) (j : ℕ) (κ ρ : ℝ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
      let T := packet7InitialRadius D/2*S
      let hT : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hS⟩
      let hRT : Fact (0 < R*T) := ⟨mul_pos hR hT.out⟩
      let hHalf : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT.out⟩
      0 < κ → κ ≤ κ₀ → 16 * Real.sqrt Γ ≤ ρ → ‖z‖ ≤ 1/2 → 1 ≤ R*S →
      ‖ζ⁻¹‖ ≤ 201/200 →
      ∀ (U : SelectedPlaneWords) (M : PlaneInputIndex → ℝ≥0∞),
      let x := ∑' q, envelopeActivity ρ 1 j M q
      let t := ENNReal.ofReal (2*(B/Γ))
      let I := Σ r, FiniteWindowGroupedCutIndex r
      let K (k : I) := finiteWindowGroupedCut k.2.1 k.2.2
      let trim (k : I) := (K k).trim (fun l => selectedPlaneDirections ∘ (k.2.1 l).2)
        (nativePositionSourceDegree_le 0)
      let ν (k : I) := finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio D z j S) U k.2
      (∀ q, M q < ⊤) →
      (∀ q, haveI := hRT; torusReceivingWordMass T κ j U q ≤ M q) →
      t*(2*x) ≤ (2 : ℝ≥0∞)⁻¹ →
      (haveI := hHalf
       ∑' k : I, if k.1 ≠ 0 ∨ 0 < (K k).pairs then
         ∑' l : (trim k).Branch, nativeJetMass T κ ρ (R/2) (R/2) ((trim k).directions l)
           (ζ⁻¹ ^ ((K k).degree / 2) • (trim k).measure (nativePositionTrimGeometryT T R hR) (ν k) l)
       else 0) ≤
        (32 * ENNReal.ofReal (nativePositionTorusTrimCost κ)) *
          (ENNReal.ofReal (16*Γ/ρ^2)*x + C*t*(2*x)^2) := by
  classical
  obtain ⟨B,Γ,κ₀,hB,hΓ,hκ₀,hCut⟩ := finiteWindowGroupedCut_mass_le_of_retainedPrice P
  obtain ⟨C,hC,hSeries⟩ := finiteWindowGroupedRetainedPrice_series_le
  refine ⟨B,Γ,κ₀,C,hB,hΓ,hκ₀,hC,?_⟩
  intro i S hS z ζ j κ ρ D R hR T hT hRT hHalf hκ hκ₀' hρΓ hz hSide hζ
    U M x t I K trim ν hM hWord hSmall
  letI := hT
  letI := hRT
  letI := hHalf
  have hρ : 0 < ρ := (mul_pos (by norm_num : (0:ℝ) < 16)
    (Real.sqrt_pos.mpr (zero_lt_one.trans_le hΓ))).trans_le hρΓ
  let a := (3/4) * ρ
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hReserve : a + ρ/4 ≤ ρ := by dsimp only [a]; linarith
  have hRes : a + 4*Real.sqrt Γ ≤ ρ := by dsimp only [a]; linarith
  have hGram : Γ ≤ (ρ/4)^2 := by
    rw [← Real.sq_sqrt (zero_le_one.trans hΓ)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg Γ) (by linarith) _
  have hEffective : ρ * Real.sqrt (‖ζ⁻¹‖/2) ≤ a := by
    have h : Real.sqrt (‖ζ⁻¹‖/2) ≤ 3/4 := by
      rw [Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 3/4)]
      linarith
    exact (mul_le_mul_of_nonneg_left h hρ.le).trans_eq (mul_comm _ _)
  let price (k : I) := finiteWindowGroupedRetainedPrice j a B Γ M Fin.elim0 Fin.elim0 k.2.1 k.2.2
  let good (k : I) := k.1 ≠ 0 ∨ 0 < (K k).pairs
  let e (k : I) := if good k then price k else 0
  have hPrice : (∑' k, e k) ≤ ENNReal.ofReal (16*Γ/ρ^2)*x + C*t*(2*x)^2 := by
    have hUnary := finiteWindowGroupedRetainedPrice_properUnary_sourceWeight_le
      (Nat.zero_le 2) j a ρ B Γ 1 ha hρ (zero_le_one.trans hΓ) zero_le_one hReserve hGram M
      Fin.elim0 Fin.elim0
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, ENNReal.ofReal_one, mul_one] at hUnary
    have hSmall' : t * (∑' q, 2 * envelopeActivity ρ 1 j M q) ≤ (2 : ℝ≥0∞)⁻¹ := by
      rwa [ENNReal.tsum_mul_left]
    have hConn := hSeries (Nat.zero_le 2) j a ρ B Γ 1 ha hB.le hΓ zero_le_one hRes M Fin.elim0 hSmall'
    have hAlloc (n : ℕ) (F : (Fin 0 → Fin (n+2)) → ℝ≥0∞) : (∑' b, F b) = F Fin.elim0 := by
      letI : Unique (Fin 0 → Fin (n+2)) := ⟨⟨Fin.elim0⟩, fun _ => Subsingleton.elim _ _⟩
      exact (tsum_fintype F).trans (Fintype.sum_unique F)
    simp only [pow_zero, one_mul, hAlloc, ENNReal.tsum_mul_left] at hConn
    rw [ENNReal.tsum_sigma' e, tsum_eq_zero_add' ENNReal.summable]
    simp only [e, good, K, price, ne_eq, not_true_eq_false, false_or, Nat.succ_ne_zero, not_false_eq_true, true_or, ite_true]
    refine add_le_add hUnary ?_
    change (∑' n : ℕ, ∑' k : FiniteWindowGroupedCutIndex (n+1),
      finiteWindowGroupedRetainedPrice j a B Γ M Fin.elim0 Fin.elim0 k.1 k.2) ≤ C*t*(2*x)^2
    simp_rw [ENNReal.tsum_sigma']
    exact hConn
  let trimCost := 4 * ENNReal.ofReal (nativePositionTorusTrimCost κ)
  have hTrim (k : I) :
      (if good k then ∑' l : (trim k).Branch, nativeJetMass T κ ρ (R/2) (R/2) ((trim k).directions l)
        (ζ⁻¹ ^ ((K k).degree / 2) • (trim k).measure (nativePositionTrimGeometryT T R hR) (ν k) l)
       else 0) ≤ ∑' _ : (trim k).Branch, trimCost * e k := by
    by_cases hk : good k
    · rw [if_pos hk]
      let alloc : Fin 0 → Fin (k.1+1) := Fin.elim0
      have h := hCut i z κ a j S hS hκ.le hκ₀' hz hSide ha U M Fin.elim0 alloc k.2.1 k.2.2
        (fun _ => hM _) (fun _ => hWord _)
      have hEq := allocatedCut_zero_eq_ordinaryCut k.2 (selectedTorusGeometryAtRatio D z j S) U alloc
      dsimp only at h hEq
      rw [hEq] at h
      letI : IsFiniteMeasure (ν k).variation := h.1
      apply ENNReal.tsum_le_tsum
      intro l
      rw [show e k = price k from if_pos hk]
      exact finiteWindowTrimBranch_mass_le_of_pretrimPrice (K k).degree_pos (K k).degree_even (trim k) l
        T κ ρ R a hR hκ hρ.le ζ hEffective (ν k) (price k) h.2
    · exact (ite_eq_right hk).trans_le zero_le
  refine (ENNReal.tsum_le_tsum hTrim).trans ?_
  have hSum := finiteWindowTrimBranchPrice_tsum_le trim κ e
  rw [ENNReal.tsum_sigma' (fun k : NativePositionTrimFamilyLabel trim => trimCost * e k.1)] at hSum
  exact hSum.trans (mul_le_mul' le_rfl hPrice)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
