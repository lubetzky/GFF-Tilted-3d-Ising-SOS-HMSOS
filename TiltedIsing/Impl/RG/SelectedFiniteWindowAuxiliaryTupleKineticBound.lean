-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryWickDensity
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryBareKineticRead
import TiltedIsing.Impl.RG.SelectedFiniteWindowPlacedMass
import TiltedIsing.Impl.Reference.PlaneSubsetCompat
import all TiltedIsing.Impl.Reference.SelectedCenteredVacuumBudget
import TiltedIsing.Impl.RG.ReferenceUVTorusShellCapacity

/-! # Common auxiliary-period kinetic bound for one raw word tuple -/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

private theorem retainedHistories_count_le {r : ℕ} {f : Fin (r+1) → ℕ}
    {β : ∀ i, Fin (f i) → Bool × Bool} (K : NativePositionRetainedSubset f β) :
    Fintype.card (JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex) ≤
      (r+1).factorial * 4^(∑ i, f i) := by
  classical
  let A := K.occurrences
  let q (i : Fin (r+1)) := f i - (K.slots i).card
  have hq (i : Fin (r+1)) :
      Nat.card {a // Sum.elim A.blackVertex A.whiteVertex a = i} = q i := by
    have h := referenceUV_torusPlaced_capacity β K.placement K.balanced i
    have hs : referenceUV_placedSlots K.placement = K.slots :=
      (Classical.choice (centeredProjected_placement_exists K.slots)).property.2
    rw [hs] at h
    exact h
  have hCount := jetKernelOneStep_wick_histories_sum_le_assigned A.blackVertex A.whiteVertex
  simp_rw [hq] at hCount
  rw [← Finset.sum_coe_sort] at hCount
  refine (show Fintype.card (JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) ≤
      Nat.card (JetKernelOneStepAssignedWickTrees q) from ?_).trans
    ((assigned_count_le_factorial_four q).trans ?_)
  · simpa only [JetKernelOneStepWickHistories, Fintype.card_sigma,
      JetKernelOneStepCompatibleHistories, Fintype.card_coe, Finset.card_eq_sum_ones] using hCount
  · rw [Finset.prod_pow_eq_pow_sum]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (Finset.sum_le_sum fun i _ => Nat.sub_le _ _))

/-- One common polynomial word budget bounds the signed kinetic test
of a raw derivative-free auxiliary tuple. The Gaussian period can vary
with the incoming ratio anywhere in the guarded disc. -/
theorem selectedAuxiliaryBareKineticTuple_enorm_le_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ A B : ℝ, 1 ≤ A ∧ 0 < B ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (L : ℝ) (hL : 0 < L),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T := c/2*L
      let Q := packet7C3Parameters D
      let a : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
      ∀ [Fact (0 < T)], ‖z‖ ≤ 1/2 → 1 ≤ L → 2 * Real.pi / c ≤ L →
        ∀ {r : ℕ} {f : Fin (r+1) → ℕ} (hf : ∀ k, Even (f k))
          (β : ∀ k, Fin (f k) → Bool × Bool)
          (U : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          [∀ k, IsFiniteMeasure (U k).variation],
          let M k := ∫⁻ y, referenceUV_torusSteinerWeight T 0 y ∂(U k).variation
          let X k := nativeSuccessorPairedJetWord c L T a (β k) (fun _ => []) (U k)
          (∀ k, M k < ⊤) →
          ‖((r+1).factorial : ℂ)⁻¹ * nativeKineticTestTwo c L
            (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal (Q.shellCovariance c L 0 z))
              (fun k => splitAlg (substitute (X k)))) )‖ₑ ≤
            ENNReal.ofReal Q.sqrtDisc * ENNReal.ofReal (B^r) *
              ∏ k, ENNReal.ofReal (A^(f k)) * M k := by
  classical
  obtain ⟨B,κ₀,hB,hκ,H⟩ := selectedPositionTorusPlacedHistory_weightedMass_atRatio P
  let Γ : ℝ := max 1 (384/Real.pi^2)
  have hΓ : 1 ≤ Γ := le_max_left _ _
  refine ⟨8*Γ,B,by linarith,hB,?_⟩
  intro i z L hL D c T Q a _ hz hLarge hSize r f hf β U _ M X hM
  let G := selectedTorusGeometryAtRatio D z 0 L
  let Good := {S : ∀ k, Finset (Fin (f k)) // 0 < ∑ k, (S k).card ∧ NativePositionSlotsBalanced β S}
  let K (S : Good) := nativePositionRetainedSubsetOfSlots hf β S
  let Hist (S : Good) := JetKernelOneStepWickHistories (K S).occurrences.blackVertex (K S).occurrences.whiteVertex
  let χ (S : Good) (l : Fin (K S).pairs) := (β ((K S).pick (.inl l)).1 ((K S).pick (.inl l)).2).1
  let ψ (S : Good) (l : Fin (K S).pairs) :=
    (β ((K S).pick (.inr (.inl l))).1 ((K S).pick (.inr (.inl l))).2).1
  let row (S : Good) (H : Hist S) :=
    nativePositionPlacedHistoryRow G (K S).occurrences (K S).pick H 0 (χ S) (ψ S)
      (fun _ _ => []) (Fin.elim0 : Fin 0 → Σ k, Fin 0) (.inl ⟨0,(K S).degree_pos⟩) U 1
  let val (S : Good) (H : Hist S) := nativeKineticTestTwo c L
    (nativeSuccessorPairedJetWord c L T a (K S).colors (fun _ => []) (row S H))
  let F := ∑ k, f k
  let C := ENNReal.ofReal Q.sqrtDisc * ENNReal.ofReal (B^r) * (∏ k, M k) *
    ENNReal.ofReal (Γ^F)
  have hEach (S : Good) (J : Hist S) : ‖val S J‖ₑ ≤ C := by
    let : Fact (0 < ((2 : ℝ)^0)⁻¹ * T) := ⟨by simpa using (Fact.out : 0 < T)⟩
    have hJ := H i z 0 hz hL (by simpa using hLarge) 0 le_rfl hκ.le
      (K S).occurrences (K S).pick
      (funext (K S).pick_black_vertex).symm (funext (K S).pick_white_vertex).symm
      J 0 (χ S) (ψ S) (fun _ _ => []) (by simp)
      (Fin.elim0 : Fin 0 → Σ k, Fin 0) (.inl ⟨0,(K S).degree_pos⟩) U 1
      (by simpa only [pow_zero, inv_one, one_mul, one_smul] using hM)
    simp only [pow_zero, inv_one, one_mul, one_smul, Nat.cast_zero, div_one,
      List.length_nil, Finset.sum_const_zero, add_zero, enorm_one] at hJ
    have hRaw : (∫⁻ y, referenceUV_torusSteinerWeight T 0 y ∂(row S J).variation) ≤
        (∏ k, M k) * (ENNReal.ofReal (B^r) *
          ENNReal.ofReal ((384/Real.pi^2)^((K S).pairs-r))) := by
      simpa only [mul_one, ENNReal.ofReal_one, ENNReal.ofReal_pow hB.le] using hJ
    have hU : Nonempty (Fin (K S).degree ⊕ Fin 0) := ⟨.inl ⟨0,(K S).degree_pos⟩⟩
    have hPairs : (K S).pairs ≤ F := by
      have h := Fintype.card_congr (K S).pick
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, F] at h ⊢
      omega
    have hΓ' : ENNReal.ofReal ((384/Real.pi^2)^((K S).pairs-r)) ≤ ENNReal.ofReal (Γ^F) :=
      ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (by positivity) (show 384/Real.pi^2 ≤ Γ from le_max_right _ _) _).trans
        (pow_le_pow_right₀ hΓ ((Nat.sub_le (K S).pairs r).trans hPairs)))
    have hRaw' := hRaw.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl hΓ'))
    let : IsFiniteMeasure (row S J).variation := ⟨by
      rw [← lintegral_one]
      exact ((lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le T 0 le_rfl x).trans
        hRaw').trans_lt (ENNReal.mul_lt_top (ENNReal.prod_lt_top fun k _ => hM k)
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))⟩
    exact (auxiliaryBareRow_kinetic_enorm_le D hL hSize (K S).colors (row S J)).trans
      ((mul_le_mul' le_rfl hRaw').trans_eq (by unfold C; ac_rfl))
  have hGood : Fintype.card Good ≤ 2^F := by
    refine (Fintype.card_subtype_le _).trans_eq ?_
    simp only [Fintype.card_pi, Fintype.card_finset, Fintype.card_fin, F, Finset.prod_pow_eq_pow_sum]
  have hSum (S : Good) : ‖∑ J, val S J‖ₑ ≤ ((r+1).factorial : ℝ≥0∞)*4^F*C := by
    refine ((enorm_sum_le _ _).trans (Finset.sum_le_sum fun J _ => hEach S J)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hN := retainedHistories_count_le (K S)
    have hN' : ((Fintype.card (Hist S) : ℕ) : ℝ≥0∞) ≤
        (((r+1).factorial * 4^F : ℕ) : ℝ≥0∞) := by exact_mod_cast hN
    exact mul_le_mul' (by simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hN')
      (le_rfl : C ≤ C)
  have hAll : ‖∑ S : Good, ∑ J, val S J‖ₑ ≤
      (2 : ℝ≥0∞)^F * (((r+1).factorial : ℝ≥0∞)*4^F*C) := by
    refine ((enorm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => hSum S)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hG : ((Fintype.card Good : ℕ) : ℝ≥0∞) ≤ ((2^F : ℕ) : ℝ≥0∞) := by
      exact_mod_cast hGood
    exact mul_le_mul' (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hG) le_rfl
  rw [auxiliaryOrdinaryTuple_kinetic_eq_positiveHistories_atRatio D L hL z 0 hf β (fun _ _ => []) U]
  change ‖((r+1).factorial : ℂ)⁻¹ * (∑ S : Good, ∑ J, val S J)‖ₑ ≤ _
  rw [enorm_mul, ← ofReal_norm, norm_inv, Complex.norm_natCast, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_natCast]
  refine (mul_le_mul' le_rfl hAll).trans_eq ?_
  have hFact : ((r+1).factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (r+1)).ne'
  rw [show (((r+1).factorial : ℝ≥0∞)⁻¹) * (2^F * (((r+1).factorial : ℝ≥0∞)*4^F*C)) =
    ((((r+1).factorial : ℝ≥0∞)⁻¹) * ((r+1).factorial : ℝ≥0∞)) * ((2*4)^F*C)
    from by rw [mul_pow]; ac_rfl,
    ENNReal.inv_mul_cancel hFact (ENNReal.natCast_ne_top _), one_mul]
  have hA : 0 ≤ 8*Γ := mul_nonneg (by norm_num) (by linarith)
  have hPow : ENNReal.ofReal ((8*Γ)^F) = (2*4 : ℝ≥0∞)^F * ENNReal.ofReal (Γ^F) := by
    rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg (by norm_num : (0 : ℝ) ≤ 8) _),
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 8)]
    norm_num
  have hProd : (∏ k : Fin (r+1), ENNReal.ofReal ((8*Γ)^(f k))) =
      ENNReal.ofReal ((8*Γ)^F) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ => pow_nonneg hA (f k)),
      Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_mul_distrib, hProd, hPow]
  unfold C
  ac_rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
