-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredOccupiedPair
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellCapacity
import TiltedIsing.Impl.RG.ReferenceUVTorusShellBranchingWeights
import TiltedIsing.Impl.RG.FirstTreesCumulant
import TiltedIsing.Impl.RG.TruncatedExpectationNode
import Mathlib.Tactic

/-! # Degree reserve for the occupied centered pair at shell zero -/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters

/-- The absolute sum for one labeled placement in an occupied tuple.
The label order selects the outgoing pair. Changing that order only
changes the sign of the retained exterior word. -/
@[expose] noncomputable def nativeCenteredRestoredPairPlacementMass
    {n : ℕ} {f : Fin (n+1) → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ)
    (j : ℕ) (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ)
    [Fact (0 < (packet7InitialRadius D / 2)*L)]
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (k : {k : (∀ i, Fin (f i) → Option (Fin 2)) // referenceUV_hasUniquePlacementLabels k})
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] : ℝ≥0∞ := by
  classical
  let role := referenceUV_torusPlacedRole β k.val
  exact if h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then
    let m := firstTreeRoleCount role .fastBlack
    let t := firstTreeRoleCount role .external
    let σ := firstTreeBalancedRoleEnum role h
    let slot := (jetKernelOneStepInputEnum f).symm ∘ σ
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) σ
    let u (i : Fin m) := slot (Fin.castAdd t (Fin.castAdd m i))
    let v (i : Fin m) := slot (Fin.castAdd t (Fin.natAdd m i))
    let χ (i : Fin m) := (β (u i).1 (u i).2).1
    let ψ (i : Fin m) := (β (v i).1 (v i).2).1
    let e := referenceUV_placedSlotEquiv k.val k.property
    let keep (l : Fin 2) : Σ i, Fin (f i) := ⟨(e l).1,(e l).2.val⟩
    let trees := wickSpanningTrees (V := Fin (n+1))
    ∑ S : trees, ∑ H : JetKernelOneStepCompatibleHistories S.val.toList
      (fun i => (u i).1) (fun i => (v i).1),
      ‖(A.wickSign * (contractionHistorySign H.val : ℂ)) *
        nativeCenteredRestoredPairHistory D g w L j x τ u v χ ψ keep
          (fun l => β (keep l).1 (keep l).2) S.val H.val U‖ₑ
  else 0

/-- After summing the placements of the outgoing pair for a fixed
occupied tuple, the shifted determinant and line costs fit one
degree reserve per incoming block. The Haar area has already
canceled against the actual outgoing probe on this shell. -/
theorem selectedCenteredZeroOccupiedPair_placements_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ μ κ : ℝ, 1 ≤ Γ ∧ 0 < μ ∧ 0 < κ ∧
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
        ∀ [Fact (0 < T)] (n : ℕ) (f : Fin (n+2) → ℕ)
          (β : ∀ i, Fin (f i) → Bool × Bool)
          (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          [∀ i, IsFiniteMeasure (U i).variation],
        ∀ A : ℝ, 1 + 4 * Real.sqrt Γ ≤ A →
          letI : DecidablePred (fun k : ∀ i, Fin (f i) → Option (Fin 2) =>
            referenceUV_hasUniquePlacementLabels k) := Classical.decPred _
          (∑ k : {k : (∀ i, Fin (f i) → Option (Fin 2)) // referenceUV_hasUniquePlacementLabels k},
            nativeCenteredRestoredPairPlacementMass D g w L 0 x τ β k U) ≤
            (ENNReal.ofReal (‖nativeCarry D 0 g‖ * (t*Q.sqrtDisc)) * ∏ l,
              ENNReal.ofReal (A^(f l)) * (U l).variation Set.univ) *
                ENNReal.ofReal (2 * (n.factorial : ℝ) / (4 : ℝ)^(n+2) * (μ/Γ)^(n+1)) := by
  classical
  obtain ⟨Γ, μ, κ, hΓ, hμ, hκ, H⟩ := selectedCenteredOccupiedPair_historySum_le P
  refine ⟨Γ, μ, κ, hΓ, hμ, hκ, ?_⟩
  intro i g w L hL x τ D Q c t T hz hp hτ hn _ n f β U _ A hA
  let Places := {k : (∀ i, Fin (f i) → Option (Fin 2)) // referenceUV_hasUniquePlacementLabels k}
  let S (place : ∀ i, Finset (Fin (f i))) :=
    (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - (place i).card)) : ℝ≥0∞) *
      (ENNReal.ofReal μ)^(n+1) *
      ENNReal.ofReal (Γ^((∑ i, (f i - (place i).card))/2 - (n+1)))
  let M := ENNReal.ofReal (‖nativeCarry D 0 g‖ * (t*Q.sqrtDisc)) * ∏ l, (U l).variation Set.univ
  have hplace (k : Places) :
      nativeCenteredRestoredPairPlacementMass D g w L 0 x τ β k U ≤ M * S (referenceUV_placedSlots k.val) := by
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
      let capacity (i : Fin (n+2)) := f i - (referenceUV_placedSlots k.val i).card
      have hc (i : Fin (n+2)) :
          Nat.card {l : Fin m ⊕ Fin m // Sum.elim (fun l => (u l).1) (fun l => (v l).1) l = i} =
            capacity i := referenceUV_torusPlaced_capacity β k.val hb i
      have hh := H i g w hL 0 x τ hz (by simpa using hp) (by simpa using hτ) hn
        u v χ ψ keep (fun l => β (keep l).1 (keep l).2) U capacity hc
        (fun S H => F.wickSign * (contractionHistorySign H.val : ℂ)) (by
          intro S H
          obtain ⟨ε, hε⟩ := F.wickSign_is_unit_sign
          rw [norm_mul, hε, firstTree_unitSign_norm, firstTree_unitSign_norm, mul_one])
      refine hh.trans_eq ?_
      have hcap : (∑ l, capacity l) / 2 = m := by
        have h := referenceUV_torusPlaced_sum_capacity β k.val hb
        change ∑ l, capacity l = 2 * m at h
        omega
      change M * _ = M * _
      dsimp only [S]
      rw [show (∑ i, (f i - (referenceUV_placedSlots k.val i).card))/2 = m from hcap]
      simp only [pow_zero, inv_one, mul_one, div_one, ENNReal.ofReal_pow hμ.le]
      ac_rfl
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
    _ ≤ ∑ k : Places, M * S (referenceUV_placedSlots k.val) :=
      Finset.sum_le_sum fun k _ => hplace k
    _ = M * ((2 : ℝ≥0∞) * referenceUV_torusRetainedSubsetBudget f 2 Γ (ENNReal.ofReal μ)) := by
      rw [← Finset.mul_sum, referenceUV_sum_placements_eq_factorial S]
      simp only [S, referenceUV_torusRetainedSubsetBudget, show n+2-1 = n+1 by omega] <;> norm_num
    _ ≤ M * (2 * ENNReal.ofReal (((n.factorial : ℝ) / (4 : ℝ)^(n+2)) *
        (μ/Γ)^(n+1) * A^(∑ i, f i))) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hbound)
    _ = _ := by
      rw [ENNReal.ofReal_mul hfactor, Finset.prod_mul_distrib, ← ENNReal.ofReal_prod_of_nonneg
        (fun i _ => pow_nonneg hA₀ _), Finset.prod_pow_eq_pow_sum]
      have hc : ENNReal.ofReal (2*((n.factorial : ℝ) / (4 : ℝ)^(n+2) * (μ/Γ)^(n+1))) =
          ENNReal.ofReal (2 * (n.factorial : ℝ) / (4 : ℝ)^(n+2) * (μ/Γ)^(n+1)) := by
        congr 1
        ring
      have htwo : ENNReal.ofReal 2 = 2 := by norm_num
      rw [← hc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), htwo]
      dsimp only [M]
      ac_rfl

end TiltedIsing.Impl.Reference.Packet7R1
