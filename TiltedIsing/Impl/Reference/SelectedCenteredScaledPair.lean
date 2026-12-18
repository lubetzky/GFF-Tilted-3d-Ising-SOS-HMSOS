-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredOccupiedArity
import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementCount
import all TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.RG.ReferenceUVTorusShellBranchingWeights
import TiltedIsing.Impl.RG.JetKernelOneStepAbstractSelf
import TiltedIsing.Impl.RG.FirstTreesCumulant
import TiltedIsing.Impl.RG.TruncatedExpectationNode
import Mathlib.Tactic

/-! # Engineering-scale bound for the selected centered pair -/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters

/-- For a fixed ordinary tuple on the centered covariance pencil,
the placement sum costs one factor of the shell radius after assigning
the engineering weight `r^(f/2) / r^2` to each word of degree `f`.
The two retained slots determine the total number of contracted pairs. -/
theorem selectedCenteredOccupiedPair_placements_scaled_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ μ κ : ℝ, 1 ≤ Γ ∧ 0 < μ ∧ 0 < κ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ)
        {L : ℝ}, 0 < L → ∀ (j : ℕ) (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ),
        let D := packet7C3SelectedChart P i
        let Q := packet7C3Parameters D
        let c := packet7InitialRadius D
        let t := c/2
        let T := t*L
        let r := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/2 → ‖adaptedMode L (0,0)‖ ≤ c*r →
        ‖τ‖ * ((‖x.1‖ + ‖x.2‖) * (continuumSourceJetWeight κ r x).toReal) ≤ 1 →
        ((0 : ℤ), (0 : ℤ)) ∈ irModes c L →
        ∀ [Fact (0 < T)] (n : ℕ) (f : Fin (n+2) → ℕ) (_hf : ∀ i, Even (f i))
          (β : ∀ i, Fin (f i) → Bool × Bool)
          (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          [∀ i, IsFiniteMeasure (U i).variation],
        ∀ A : ℝ, 1 + 4 * Real.sqrt Γ ≤ A →
          letI : DecidablePred (fun k : ∀ i, Fin (f i) → Option (Fin 2) =>
            referenceUV_hasUniquePlacementLabels k) := Classical.decPred _
          (∑ k : {k : (∀ i, Fin (f i) → Option (Fin 2)) // referenceUV_hasUniquePlacementLabels k},
            nativeCenteredRestoredPairPlacementMass D g w L j x τ β k U) ≤
            (ENNReal.ofReal (‖nativeCarry D j g‖ * (t*Q.sqrtDisc) * r) * ∏ l,
              ENNReal.ofReal (A^(f l) * (r^(f l/2) / r^2)) * (U l).variation Set.univ) *
                ENNReal.ofReal (2 * (n.factorial : ℝ) / (4 : ℝ)^(n+2) * (μ/Γ)^(n+1)) := by
  classical
  obtain ⟨Γ, μ, κ, hΓ, hμ, hκ, H⟩ := selectedCenteredOccupiedPair_historySum_le P
  refine ⟨Γ, μ, κ, hΓ, hμ, hκ, ?_⟩
  intro i g w L hL j x τ D Q c t T r hz hp hτ hn _ n f hf β U _ A hA
  let Places := {k : (∀ i, Fin (f i) → Option (Fin 2)) // referenceUV_hasUniquePlacementLabels k}
  let S (place : ∀ i, Finset (Fin (f i))) :=
    (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - (place i).card)) : ℝ≥0∞) *
      (ENNReal.ofReal μ)^(n+1) *
      ENNReal.ofReal (Γ^((∑ i, (f i - (place i).card))/2 - (n+1)))
  let E := ‖nativeCarry D j g‖ * (t*Q.sqrtDisc)
  let R := r * ∏ i, (r^(f i/2) / r^2)
  let M := ENNReal.ofReal E * ∏ l, (U l).variation Set.univ
  have hr : 0 < r := by dsimp only [r]; positivity
  have hr₁ : r ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hR : 0 ≤ R := by positivity
  have hplace (k : Places) :
      nativeCenteredRestoredPairPlacementMass D g w L j x τ β k U ≤ M * (ENNReal.ofReal R * S (referenceUV_placedSlots k.val)) := by
    unfold nativeCenteredRestoredPairPlacementMass
    dsimp only
    split_ifs with hb
    · let role := referenceUV_torusPlacedRole β k.val
      let m := firstTreeRoleCount role .fastBlack
      let ext := firstTreeRoleCount role .external
      let σ := firstTreeBalancedRoleEnum role hb
      let slot := (jetKernelOneStepInputEnum f).symm ∘ σ
      let F := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) σ
      let u (i : Fin m) := slot (Fin.castAdd ext (Fin.castAdd m i))
      let v (i : Fin m) := slot (Fin.castAdd ext (Fin.natAdd m i))
      let χ (i : Fin m) := (β (u i).1 (u i).2).1
      let ψ (i : Fin m) := (β (v i).1 (v i).2).1
      let e := referenceUV_placedSlotEquiv k.val k.property
      let keep (l : Fin 2) : Σ i, Fin (f i) := ⟨(e l).1,(e l).2.val⟩
      let capacity (i : Fin (n+2)) := f i - (referenceUV_placedSlots k.val i).card
      have hc (i : Fin (n+2)) :
          Nat.card {l : Fin m ⊕ Fin m // Sum.elim (fun l => (u l).1) (fun l => (v l).1) l = i} =
            capacity i := referenceUV_torusPlaced_capacity β k.val hb i
      have hh := H i g w hL j x τ hz hp hτ hn
        u v χ ψ keep (fun l => β (keep l).1 (keep l).2) U capacity hc
        (fun S H => F.wickSign * (contractionHistorySign H.val : ℂ)) (by
          intro S H
          obtain ⟨ε, hε⟩ := F.wickSign_is_unit_sign
          rw [norm_mul, hε, firstTree_unitSign_norm, firstTree_unitSign_norm, mul_one])
      refine hh.trans ?_
      have hcap : (∑ l, capacity l) / 2 = m := by
        have h := referenceUV_torusPlaced_sum_capacity β k.val hb
        change ∑ l, capacity l = 2 * m at h
        omega
      have hdeg : ∑ i, f i = 2 * (∑ i, f i / 2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by obtain ⟨k,hk⟩ := hf i; omega
      have hslots := referenceUV_placedSlots_sum_card k.val k.property
      have hparts : (∑ i, capacity i) + (∑ i, (referenceUV_placedSlots k.val i).card) =
          ∑ i, f i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel ?_
        simpa only [Fintype.card_fin] using Finset.card_le_univ (referenceUV_placedSlots k.val i)
      have hm : (∑ i, f i/2) = m+1 := by
        rw [hslots] at hparts
        omega
      have hpow : r^(m-(n+1)) * (μ/r)^(n+1) ≤ R * μ^(n+1) := by
        have hR' : R = r^(m+2) / r^(2*(n+2)) := by
          dsimp only [R]
          rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hm, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin, ← pow_mul, ← mul_div_assoc, ← pow_succ']
        rw [hR', div_pow, ← mul_div_assoc, div_mul_eq_mul_div,
          div_le_div_iff₀ (pow_pos hr _) (pow_pos hr _)]
        calc
          _ = (r^(m-(n+1)) * r^(2*(n+2))) * μ^(n+1) := by ring
          _ ≤ (r^(m+2) * r^(n+1)) * μ^(n+1) := by
            rw [← pow_add, ← pow_add]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr.le hr₁ (by omega))
              (pow_nonneg hμ.le _)
          _ = _ := by ring
      change M * _ ≤ M * _
      apply mul_le_mul' le_rfl
      dsimp only [S]
      rw [show (∑ i, (f i - (referenceUV_placedSlots k.val i).card))/2 = m from hcap,
        mul_pow, ENNReal.ofReal_mul (pow_nonneg (zero_le_one.trans hΓ) _),
        ← ENNReal.ofReal_pow hμ.le]
      calc
        _ = ((Nat.card (JetKernelOneStepAssignedWickTrees capacity) : ℝ≥0∞) *
            ENNReal.ofReal (Γ^(m-(n+1)))) *
            ENNReal.ofReal (r^(m-(n+1)) * (μ/r)^(n+1)) := by
          rw [ENNReal.ofReal_mul (pow_nonneg hr.le _)]
          ring
        _ ≤ _ := by
          refine (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hpow)).trans_eq ?_
          rw [ENNReal.ofReal_mul hR]
          ring
    · exact zero_le
  have hreserve := referenceUV_torusRetainedSubsetBudget_sum_degree_le_sharp
    (by omega : 2 ≤ n+2) f {2} Γ μ 1 A hΓ hμ.le zero_le_one hA
  have hbound : referenceUV_torusRetainedSubsetBudget f 2 Γ (ENNReal.ofReal μ) ≤
      ENNReal.ofReal (((n.factorial : ℝ) / (4 : ℝ)^(n+2)) * (μ/Γ)^(n+1) * A^(∑ i, f i)) := by
    simpa only [Finset.sum_singleton, one_pow, ENNReal.ofReal_one, one_mul,
      show n+2-2 = n by omega, show n+2-1 = n+1 by omega] using hreserve
  have hA₀ : 0 ≤ A := (by positivity : (0 : ℝ) ≤ 1 + 4 * Real.sqrt Γ).trans hA
  have hΓpos : 0 < Γ := zero_lt_one.trans_le hΓ
  have hfactor : 0 ≤ ((n.factorial : ℝ) / (4 : ℝ)^(n+2)) * (μ/Γ)^(n+1) := by positivity
  calc
    _ ≤ ∑ k : Places, M * (ENNReal.ofReal R * S (referenceUV_placedSlots k.val)) :=
      Finset.sum_le_sum fun k _ => hplace k
    _ = M * (ENNReal.ofReal R * ((2 : ℝ≥0∞) *
        referenceUV_torusRetainedSubsetBudget f 2 Γ (ENNReal.ofReal μ))) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, referenceUV_sum_placements_eq_factorial S]
      simp only [S, referenceUV_torusRetainedSubsetBudget, show n+2-1 = n+1 by omega]
      norm_num
    _ ≤ M * (ENNReal.ofReal R * (2 * ENNReal.ofReal (((n.factorial : ℝ) / (4 : ℝ)^(n+2)) *
        (μ/Γ)^(n+1) * A^(∑ i, f i)))) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hbound))
    _ = _ := by
      rw [ENNReal.ofReal_mul hfactor]
      have hDegree : ENNReal.ofReal (A^(∑ i, f i)) = ∏ i, ENNReal.ofReal (A^(f i)) := by
        rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => pow_nonneg hA₀ _),
          Finset.prod_pow_eq_pow_sum]
      rw [hDegree]
      have hc : ENNReal.ofReal (2*((n.factorial : ℝ) / (4 : ℝ)^(n+2) * (μ/Γ)^(n+1))) =
          ENNReal.ofReal (2 * (n.factorial : ℝ) / (4 : ℝ)^(n+2) * (μ/Γ)^(n+1)) := by
        congr 1
        ring
      have htwo : ENNReal.ofReal 2 = 2 := by norm_num
      rw [← hc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), htwo]
      have hE : 0 ≤ E := by positivity [packet7Radius_pos D, Q.sqrtDisc_pos]
      rw [show ENNReal.ofReal R = ENNReal.ofReal r *
        ∏ i, ENNReal.ofReal (r^(f i/2) / r^2) by
          unfold R
          rw [ENNReal.ofReal_mul hr.le, ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity)]]
      simp only [ENNReal.ofReal_mul hE, ENNReal.ofReal_mul (pow_nonneg hA₀ _),
        Finset.prod_mul_distrib, M, E]
      ac_rfl

/-- The arity-one outgoing pair has the same degree reserve as the
nonlinear arities. The empty tree has at most one compatible history,
and every contracted pair is paid by the centered residual Gram bound. -/
theorem selectedCenteredOccupiedPair_single_placements_scaled_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ : ℝ, 1 ≤ Γ ∧ 0 < κ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ)
        {L : ℝ}, 0 < L → ∀ (j : ℕ) (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ),
        let D := packet7C3SelectedChart P i
        let Q := packet7C3Parameters D
        let c := packet7InitialRadius D
        let t := c/2
        let T := t*L
        let r := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/2 → ‖adaptedMode L (0,0)‖ ≤ c*r →
        ‖τ‖ * ((‖x.1‖ + ‖x.2‖) * (continuumSourceJetWeight κ r x).toReal) ≤ 1 →
        ((0 : ℤ), (0 : ℤ)) ∈ irModes c L →
        ∀ [Fact (0 < T)] (f : Fin 1 → ℕ) (β : ∀ i, Fin (f i) → Bool × Bool)
          (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          [∀ i, IsFiniteMeasure (U i).variation],
        ∀ A : ℝ, 1 + 4 * Real.sqrt Γ ≤ A →
          letI : DecidablePred (fun k : ∀ i, Fin (f i) → Option (Fin 2) =>
            referenceUV_hasUniquePlacementLabels k) := Classical.decPred _
          (∑ k : {k : (∀ i, Fin (f i) → Option (Fin 2)) // referenceUV_hasUniquePlacementLabels k},
            nativeCenteredRestoredPairPlacementMass D g w L j x τ β k U) ≤
            ENNReal.ofReal (‖nativeCarry D j g‖ * (t*Q.sqrtDisc) * r) *
              (ENNReal.ofReal (A^(f 0) * (r^(f 0/2) / r^2)) * (U 0).variation Set.univ) := by
  classical
  obtain ⟨Γ, μ, κ, hΓ, hμ, hκ, H⟩ := selectedCenteredOccupiedPair_historySum_le P
  refine ⟨Γ, κ, hΓ, hκ, ?_⟩
  intro i g w L hL j x τ D Q c t T r hz hp hτ hn _ f β U _ A hA
  let Places := {k : (∀ i, Fin (f i) → Option (Fin 2)) // referenceUV_hasUniquePlacementLabels k}
  let R := Real.sqrt Γ
  have hΓ₀ : 0 ≤ Γ := zero_le_one.trans hΓ
  have hR : 1 ≤ R := by dsimp only [R]; simpa using Real.sqrt_le_sqrt hΓ
  let E := ‖nativeCarry D j g‖ * (t*Q.sqrtDisc)
  let M := ENNReal.ofReal E * (U 0).variation Set.univ
  let scale := r^(f 0/2) / r
  have hr : 0 < r := by dsimp only [r]; positivity
  have hscale₀ : 0 ≤ scale := by positivity
  have hplace (k : Places) :
      nativeCenteredRestoredPairPlacementMass D g w L j x τ β k U ≤ M * ENNReal.ofReal (R^(f 0) * scale) := by
    unfold nativeCenteredRestoredPairPlacementMass
    dsimp only
    split_ifs with hb
    · let role := referenceUV_torusPlacedRole β k.val
      let m := firstTreeRoleCount role .fastBlack
      let ext := firstTreeRoleCount role .external
      let σ := firstTreeBalancedRoleEnum role hb
      let slot := (jetKernelOneStepInputEnum f).symm ∘ σ
      let F := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) σ
      let u (i : Fin m) := slot (Fin.castAdd ext (Fin.castAdd m i))
      let v (i : Fin m) := slot (Fin.castAdd ext (Fin.natAdd m i))
      let χ (i : Fin m) := (β (u i).1 (u i).2).1
      let ψ (i : Fin m) := (β (v i).1 (v i).2).1
      let e := referenceUV_placedSlotEquiv k.val k.property
      let keep (l : Fin 2) : Σ i, Fin (f i) := ⟨(e l).1,(e l).2.val⟩
      let capacity (i : Fin 1) := f i - (referenceUV_placedSlots k.val i).card
      have hc (i : Fin 1) :
          Nat.card {l : Fin m ⊕ Fin m // Sum.elim (fun l => (u l).1) (fun l => (v l).1) l = i} =
            capacity i := referenceUV_torusPlaced_capacity β k.val hb i
      have hh := H i g w hL j x τ hz hp hτ hn
        u v χ ψ keep (fun l => β (keep l).1 (keep l).2) U capacity hc
        (fun S H => F.wickSign * (contractionHistorySign H.val : ℂ)) (by
          intro S H
          obtain ⟨ε, hε⟩ := F.wickSign_is_unit_sign
          rw [norm_mul, hε, firstTree_unitSign_norm, firstTree_unitSign_norm, mul_one])
      have hcap : capacity 0 = 2*m := by
        have h := referenceUV_torusPlaced_sum_capacity β k.val hb
        change ∑ l, capacity l = 2*m at h
        simpa only [Fin.sum_univ_one] using h
      have hslots : (referenceUV_placedSlots k.val 0).card = 2 := by
        simpa only [Fin.sum_univ_one] using referenceUV_placedSlots_sum_card k.val k.property
      have hcard : (referenceUV_placedSlots k.val 0).card ≤ f 0 := by
        simpa only [Fintype.card_fin] using Finset.card_le_univ (referenceUV_placedSlots k.val 0)
      have hdeg : f 0 / 2 = m + 1 := by
        dsimp only [capacity] at hcap
        omega
      have hm : 2*m ≤ f 0 := by omega
      have hs : r^m = scale := by
        dsimp only [scale]
        rw [hdeg, pow_succ, mul_div_cancel_right₀ _ hr.ne']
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
      simp only [pow_zero, mul_one, Nat.sub_zero, ENNReal.ofReal_one] at hh
      refine hh.trans ?_
      change M * _ ≤ M * _
      rw [mul_pow, hs, ENNReal.ofReal_mul (pow_nonneg hΓ₀ _), ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul' le_rfl
        ((mul_le_mul' hcount (mul_le_mul' (ENNReal.ofReal_le_ofReal hPow) le_rfl)).trans_eq
          (one_mul _))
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
    _ ≤ ∑ _ : Places, M * ENNReal.ofReal (R^(f 0) * scale) :=
      Finset.sum_le_sum fun k _ => hplace k
    _ ≤ M * ((3 : ℝ≥0∞)^(f 0) * ENNReal.ofReal (R^(f 0) * scale)) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [mul_left_comm]
      exact mul_le_mul' le_rfl (mul_le_mul' hc le_rfl)
    _ ≤ M * ENNReal.ofReal (A^(f 0) * scale) := by
      have hthree : ENNReal.ofReal (3 : ℝ) = 3 := by norm_num
      rw [← hthree, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 3),
        ← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← mul_pow]
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hscale _) hscale₀))
    _ = _ := by
      have hE : 0 ≤ E := by positivity [packet7Radius_pos D, Q.sqrtDisc_pos]
      have hA₀ : 0 ≤ A := (by positivity : 0 ≤ 1 + 4 * Real.sqrt Γ).trans hA
      have hscale' : scale = r * (r^(f 0/2) / r^2) := by
        dsimp only [scale]
        field_simp [hr.ne']
      rw [hscale']
      change ENNReal.ofReal E * (U 0).variation Set.univ *
          ENNReal.ofReal (A^(f 0) * (r * (r^(f 0/2) / r^2))) =
        ENNReal.ofReal (E*r) * (ENNReal.ofReal (A^(f 0) * (r^(f 0/2) / r^2)) *
          (U 0).variation Set.univ)
      rw [ENNReal.ofReal_mul hE, ENNReal.ofReal_mul (pow_nonneg hA₀ _),
        ENNReal.ofReal_mul (pow_nonneg hA₀ _), ENNReal.ofReal_mul hr.le]
      ring

end TiltedIsing.Impl.Reference.Packet7R1
