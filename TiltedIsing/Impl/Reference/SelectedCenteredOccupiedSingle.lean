-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredOccupiedArity
import TiltedIsing.Impl.RG.JetKernelOneStepAbstractSelf
import TiltedIsing.Impl.RG.FirstTreesCumulant
import TiltedIsing.Impl.RG.TruncatedExpectationNode
import Mathlib.Tactic

/-! # Degree reserve for the single incoming ordinary block -/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters

/-- The arity-one outgoing pair has the same degree reserve as the
nonlinear arities. The empty tree has at most one compatible history,
and every contracted pair is paid by the centered residual Gram bound. -/
theorem selectedCenteredZeroOccupiedPair_single_placements_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ : ℝ, 1 ≤ Γ ∧ 0 < κ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ)
        {L : ℝ}, 0 < L → ∀ (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ),
        let D := packet7C3SelectedChart P i
        let Q := packet7C3Parameters D
        let c := packet7InitialRadius D
        let t := c/2
        let T := t*L
        ‖nativeStepRatio D g 0‖ ≤ 1/2 → ‖adaptedMode L (0,0)‖ ≤ c →
        ‖τ‖ * ((‖x.1‖ + ‖x.2‖) * (continuumSourceJetWeight κ 1 x).toReal) ≤ 1 →
        ((0 : ℤ), (0 : ℤ)) ∈ irModes c L →
        ∀ [Fact (0 < T)] (f : Fin 1 → ℕ) (β : ∀ i, Fin (f i) → Bool × Bool)
          (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          [∀ i, IsFiniteMeasure (U i).variation],
        ∀ A : ℝ, 1 + 4 * Real.sqrt Γ ≤ A →
          letI : DecidablePred (fun k : ∀ i, Fin (f i) → Option (Fin 2) =>
            referenceUV_hasUniquePlacementLabels k) := Classical.decPred _
          (∑ k : {k : (∀ i, Fin (f i) → Option (Fin 2)) // referenceUV_hasUniquePlacementLabels k},
            nativeCenteredRestoredPairPlacementMass D g w L 0 x τ β k U) ≤
            ENNReal.ofReal (‖nativeCarry D 0 g‖ * (t*Q.sqrtDisc)) *
              (ENNReal.ofReal (A^(f 0)) * (U 0).variation Set.univ) := by
  classical
  obtain ⟨Γ, μ, κ, hΓ, hμ, hκ, H⟩ := selectedCenteredOccupiedPair_historySum_le P
  refine ⟨Γ, κ, hΓ, hκ, ?_⟩
  intro i g w L hL x τ D Q c t T hz hp hτ hn _ f β U _ A hA
  let Places := {k : (∀ i, Fin (f i) → Option (Fin 2)) // referenceUV_hasUniquePlacementLabels k}
  let R := Real.sqrt Γ
  have hΓ₀ : 0 ≤ Γ := zero_le_one.trans hΓ
  have hR : 1 ≤ R := by dsimp only [R]; simpa using Real.sqrt_le_sqrt hΓ
  let M := ENNReal.ofReal (‖nativeCarry D 0 g‖ * (t*Q.sqrtDisc)) * (U 0).variation Set.univ
  have hplace (k : Places) :
      nativeCenteredRestoredPairPlacementMass D g w L 0 x τ β k U ≤ M * ENNReal.ofReal (R^(f 0)) := by
    unfold nativeCenteredRestoredPairPlacementMass
    dsimp only
    split_ifs with hb
    · let role := referenceUV_torusPlacedRole β k.val
      let m := firstTreeRoleCount role .fastBlack
      let r := firstTreeRoleCount role .external
      let σ := firstTreeBalancedRoleEnum role hb
      let slot := (jetKernelOneStepInputEnum f).symm ∘ σ
      let F := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) σ
      let u (i : Fin m) := slot (Fin.castAdd r (Fin.castAdd m i))
      let v (i : Fin m) := slot (Fin.castAdd r (Fin.natAdd m i))
      let χ (i : Fin m) := (β (u i).1 (u i).2).1
      let ψ (i : Fin m) := (β (v i).1 (v i).2).1
      let e := referenceUV_placedSlotEquiv k.val k.property
      let keep (l : Fin 2) : Σ i, Fin (f i) := ⟨(e l).1,(e l).2.val⟩
      let capacity (i : Fin 1) := f i - (referenceUV_placedSlots k.val i).card
      have hc (i : Fin 1) :
          Nat.card {l : Fin m ⊕ Fin m // Sum.elim (fun l => (u l).1) (fun l => (v l).1) l = i} =
            capacity i := referenceUV_torusPlaced_capacity β k.val hb i
      have hh := H i g w hL 0 x τ hz (by simpa using hp) (by simpa using hτ) hn
        u v χ ψ keep (fun l => β (keep l).1 (keep l).2) U capacity hc
        (fun S H => F.wickSign * (contractionHistorySign H.val : ℂ)) (by
          intro S H
          obtain ⟨ε, hε⟩ := F.wickSign_is_unit_sign
          rw [norm_mul, hε, firstTree_unitSign_norm, firstTree_unitSign_norm, mul_one])
      have hcap : capacity 0 = 2*m := by
        have h := referenceUV_torusPlaced_sum_capacity β k.val hb
        change ∑ l, capacity l = 2*m at h
        simpa only [Fin.sum_univ_one] using h
      have hm : 2*m ≤ f 0 := by
        rw [← hcap]
        exact Nat.sub_le _ _
      have hPow : Γ^m ≤ R^(f 0) := by
        calc
          _ = R^(2*m) := by
            dsimp only [R]
            rw [pow_mul, Real.sq_sqrt hΓ₀]
          _ ≤ _ := pow_le_pow_right₀ hR hm
      have hcount : (Nat.card (JetKernelOneStepAssignedWickTrees capacity) : ℝ≥0∞) ≤ 1 := by
        exact_mod_cast jetKernelOneStep_single_assignment_count capacity
      have hprod : (∏ k : Fin 1, (U k).variation Set.univ) = (U 0).variation Set.univ :=
        Fin.prod_univ_one _
      rw [hprod] at hh
      simp only [pow_zero, inv_one, mul_one, Nat.sub_zero, ENNReal.ofReal_one] at hh
      refine hh.trans ?_
      change M * _ ≤ M * _
      exact mul_le_mul' le_rfl
        ((mul_le_mul' hcount (ENNReal.ofReal_le_ofReal hPow)).trans_eq (one_mul _))
    · exact zero_le
  have hc : (Fintype.card Places : ℝ≥0∞) ≤ (3 : ℝ≥0∞)^(f 0) := by
    have h := Fintype.card_subtype_le (fun k : ∀ i, Fin (f i) → Option (Fin 2) =>
      referenceUV_hasUniquePlacementLabels k)
    change Fintype.card Places ≤ Fintype.card (∀ i : Fin 1, Fin (f i) → Option (Fin 2)) at h
    rw [Fintype.card_pi, Fin.prod_univ_one, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_option, Fintype.card_fin] at h
    exact_mod_cast h
  have hR₀ := zero_le_one.trans hR
  have hscale : 3*R ≤ A := by linarith only [hA, hR₀]
  calc
    _ ≤ ∑ _ : Places, M * ENNReal.ofReal (R^(f 0)) :=
      Finset.sum_le_sum fun k _ => hplace k
    _ ≤ M * ((3 : ℝ≥0∞)^(f 0) * ENNReal.ofReal (R^(f 0))) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [mul_left_comm]
      exact mul_le_mul' le_rfl (mul_le_mul' hc le_rfl)
    _ ≤ M * ENNReal.ofReal (A^(f 0)) := by
      have hthree : ENNReal.ofReal (3 : ℝ) = 3 := by norm_num
      rw [← hthree, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 3),
        ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hscale _))
    _ = _ := by dsimp only [M]; ac_rfl

end TiltedIsing.Impl.Reference.Packet7R1
