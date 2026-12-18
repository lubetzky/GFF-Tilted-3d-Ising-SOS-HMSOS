-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.EntropyTorusMarkov
import Mathlib.Tactic

/-!
# The finite-torus collar Markov property

The matching constraint has nearest-neighbor range in black-orientation coordinates. The
conditional filling law therefore depends on an exterior record only through its contact collar
(the proof of Lemma 5.3 [`lem:entropy-patch`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open scoped BigOperators

/-- The exterior-record law uses the source carrier `{q // q ∉ B}` directly. -/
@[expose] noncomputable def squareTorusExteriorJointRecordLaw (n : ℕ)
    (w : LiquidHoneycombWeights)
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n)) :
    (B → Fin 3) ×
      ({q : HexCoord ⧸ squareHoneycombPeriod n // q ∉ B} → Fin 3) → ℝ :=
  entropyPush (squareTorusMatchingRealMass n w)
    (fun M => (squareTorusBlackRecord B M, squareTorusMatchingExteriorRecord B M))

/-- Recode a record on the attached complement as a record on the exterior subtype. -/
@[expose] noncomputable def squareTorusExteriorRecordEquiv {n : ℕ}
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n)) :
    ((↥((Finset.univ : Finset (HexCoord ⧸ squareHoneycombPeriod n)) \ B)) → Fin 3) ≃
      ({q : HexCoord ⧸ squareHoneycombPeriod n // q ∉ B} → Fin 3) where
  toFun f q := f ⟨q.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, q.2⟩⟩
  invFun f q := f ⟨q.1, (Finset.mem_sdiff.mp q.2).2⟩
  left_inv f := by
    funext q
    congr 1
  right_inv f := by
    funext q
    congr 1

/-- The source complement-record law and the direct exterior-subtype law have identical
conditional entropies, since their second coordinates differ only by an equivalence. -/
theorem squareTorusConditionalRecordEntropy_eq_exteriorLaw (n : ℕ)
    (w : LiquidHoneycombWeights)
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n)) :
    squareTorusConditionalRecordEntropy n w B
        ((Finset.univ : Finset (HexCoord ⧸ squareHoneycombPeriod n)) \ B) =
      conditionalShannonEntropy (squareTorusExteriorJointRecordLaw n w B) := by
  classical
  let T := (Finset.univ : Finset (HexCoord ⧸ squareHoneycombPeriod n)) \ B
  let p := squareTorusJointRecordLaw n w B T
  let f := squareTorusExteriorRecordEquiv B
  have hpush : entropyPush p (fun z => (z.1, f z.2)) =
      squareTorusExteriorJointRecordLaw n w B := by
    unfold p f squareTorusJointRecordLaw squareTorusExteriorJointRecordLaw
    rw [entropyPush_comp]
    congr 1
  have hcond := conditionalShannonEntropy_push_right_injective p f f.injective
  unfold squareTorusConditionalRecordEntropy
  rw [← hpush]
  exact hcond.symm

/-- Restrict an exterior black-orientation record to the contact collar of a block. -/
@[expose] def squareTorusExteriorCollarRecord {n : ℕ}
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (ξ : {q : HexCoord ⧸ squareHoneycombPeriod n // q ∉ B} → Fin 3) :
    squareTorusBlackContactBoundary n B → Fin 3 :=
  fun q => ξ ⟨q.1, (Finset.mem_filter.mp q.2).2.1⟩

private theorem squareTorusBlackRecord_exterior_eq_matchingExterior {n : ℕ}
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (M : SquareTorusOrientationMatching n) :
    squareTorusExteriorRecordEquiv B
        (squareTorusBlackRecord
          ((Finset.univ : Finset (HexCoord ⧸ squareHoneycombPeriod n)) \ B) M) =
      squareTorusMatchingExteriorRecord B M := by
  funext q
  rfl

/-- The joint law atom is the corresponding block/exterior event mass. -/
theorem squareTorusJointExteriorLaw_atom_eq_eventMass (n : ℕ)
    (w : LiquidHoneycombWeights)
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (ξ : {q : HexCoord ⧸ squareHoneycombPeriod n // q ∉ B} → Fin 3)
    (η : B → Fin 3) :
    squareTorusExteriorJointRecordLaw n w B (η, ξ) =
      squareTorusBlockPMFEventMass n w B ξ η := by
  classical
  letI := squareTorusOrientationMatchingFintype n
  unfold squareTorusExteriorJointRecordLaw squareTorusBlockPMFEventMass entropyPush
  apply Finset.sum_congr rfl
  intro M hM
  simp [Prod.mk.injEq, and_comm]

/-- The second marginal of the joint block/exterior record law is the exterior event mass. -/
theorem squareTorusJointExteriorLaw_marginal_eq_eventMass (n : ℕ)
    (w : LiquidHoneycombWeights)
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (ξ : {q : HexCoord ⧸ squareHoneycombPeriod n // q ∉ B} → Fin 3) :
    entropyMarginalRight
        (squareTorusExteriorJointRecordLaw n w B) ξ =
      squareTorusExteriorPMFEventMass n w B ξ := by
  classical
  letI := squareTorusOrientationMatchingFintype n
  calc
    entropyMarginalRight (squareTorusExteriorJointRecordLaw n w B) ξ =
        entropyPush (squareTorusExteriorJointRecordLaw n w B) Prod.snd ξ := by
          exact congrFun (entropyMarginalRight_eq_push_snd _) ξ
    _ = entropyPush (squareTorusMatchingRealMass n w)
        (squareTorusMatchingExteriorRecord B) ξ := by
          unfold squareTorusExteriorJointRecordLaw
          rw [entropyPush_comp]
          rfl
    _ = squareTorusExteriorPMFEventMass n w B ξ := by
          unfold squareTorusExteriorPMFEventMass entropyPush
          apply Finset.sum_congr rfl
          intro M hM
          by_cases heq : squareTorusMatchingExteriorRecord B M = ξ <;> simp [heq]

private theorem squareTorusExteriorWeightFactor_pos {n : ℕ}
    (w : LiquidHoneycombWeights)
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (ξ : {q : HexCoord ⧸ squareHoneycombPeriod n // q ∉ B} → Fin 3) :
    0 < squareTorusExteriorWeightFactor w B ξ := by
  classical
  unfold squareTorusExteriorWeightFactor
  apply Finset.prod_pos
  intro q hq
  have hnot : q ∉ B := (Finset.mem_filter.mp hq).2
  simp [hnot]
  exact planeOrientationWeight_pos w (ξ ⟨q, hnot⟩)

private theorem squareTorusBlockFillingWeight_nonneg {n : ℕ}
    (w : LiquidHoneycombWeights)
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (ξ : {q : HexCoord ⧸ squareHoneycombPeriod n // q ∉ B} → Fin 3)
    (η : B → Fin 3) : 0 ≤ squareTorusBlockFillingWeight w B ξ η := by
  unfold squareTorusBlockFillingWeight
  split_ifs
  · exact le_of_lt (Finset.prod_pos fun q hq => planeOrientationWeight_pos w (η q))
  · exact le_rfl

/-- At every exterior record of positive probability, the conditional block law is the
normalized compatible-filling weight law. This is the finite Gibbs event-ratio identity for an
arbitrary exterior assignment (the proof of Lemma 5.3 [`lem:entropy-patch`]). -/
theorem squareTorusConditionalBlockLaw_eq_filling_of_positiveExterior (n : ℕ)
    (w : LiquidHoneycombWeights)
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (ξ : {q : HexCoord ⧸ squareHoneycombPeriod n // q ∉ B} → Fin 3)
    (hext : 0 < squareTorusExteriorPMFEventMass n w B ξ)
    (η : B → Fin 3) :
    squareTorusBlockConditionalFillingProbability w B ξ η =
      squareTorusBlockPMFEventMass n w B ξ η /
        squareTorusExteriorPMFEventMass n w B ξ := by
  classical
  let c := squareTorusExteriorWeightFactor w B ξ /
    squareTorusPartitionFunction n w
  have hc : 0 < c := by
    dsimp [c]
    exact div_pos (squareTorusExteriorWeightFactor_pos w B ξ)
      (squareTorusPartitionFunction_pos n w)
  have hnum := squareTorusBlockPMFEventMass_eq_factor_mul_filling n w B ξ η
  have hden : squareTorusExteriorPMFEventMass n w B ξ =
      c * ∑ ζ : B → Fin 3, squareTorusBlockFillingWeight w B ξ ζ := by
    rw [← sum_squareTorusBlockPMFEventMass_eq_exterior]
    simp_rw [squareTorusBlockPMFEventMass_eq_factor_mul_filling]
    change (∑ ζ : B → Fin 3,
        (squareTorusExteriorWeightFactor w B ξ /
          squareTorusPartitionFunction n w) * squareTorusBlockFillingWeight w B ξ ζ) = _
    rw [Finset.mul_sum]
  have hsumNonneg :
      0 ≤ ∑ ζ : B → Fin 3, squareTorusBlockFillingWeight w B ξ ζ :=
    Finset.sum_nonneg fun ζ hζ => squareTorusBlockFillingWeight_nonneg w B ξ ζ
  have hsumPos :
      0 < ∑ ζ : B → Fin 3, squareTorusBlockFillingWeight w B ξ ζ := by
    by_contra hnot
    have hsumLe :
        ∑ ζ : B → Fin 3, squareTorusBlockFillingWeight w B ξ ζ ≤ 0 := le_of_not_gt hnot
    have hprodLe : c *
        (∑ ζ : B → Fin 3, squareTorusBlockFillingWeight w B ξ ζ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc.le hsumLe
    rw [← hden] at hprodLe
    exact (not_lt_of_ge hprodLe) hext
  unfold squareTorusBlockConditionalFillingProbability
  rw [hnum, hden]
  dsimp [c]
  field_simp [(squareTorusExteriorWeightFactor_pos w B ξ).ne',
    (squareTorusPartitionFunction_pos n w).ne', hsumPos.ne'] <;> ring

private theorem squareTorusBlockFillingWitness_of_positiveExterior {n : ℕ}
    (w : LiquidHoneycombWeights)
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (ξ : {q : HexCoord ⧸ squareHoneycombPeriod n // q ∉ B} → Fin 3)
    (hext : 0 < squareTorusExteriorPMFEventMass n w B ξ) :
    ∃ η : B → Fin 3, 0 < squareTorusBlockFillingWeight w B ξ η := by
  classical
  let c := squareTorusExteriorWeightFactor w B ξ /
    squareTorusPartitionFunction n w
  have hc : 0 < c := by
    dsimp [c]
    exact div_pos (squareTorusExteriorWeightFactor_pos w B ξ)
      (squareTorusPartitionFunction_pos n w)
  have hden : squareTorusExteriorPMFEventMass n w B ξ =
      c * ∑ ζ : B → Fin 3, squareTorusBlockFillingWeight w B ξ ζ := by
    rw [← sum_squareTorusBlockPMFEventMass_eq_exterior]
    simp_rw [squareTorusBlockPMFEventMass_eq_factor_mul_filling]
    change (∑ ζ : B → Fin 3,
        (squareTorusExteriorWeightFactor w B ξ /
          squareTorusPartitionFunction n w) * squareTorusBlockFillingWeight w B ξ ζ) = _
    rw [Finset.mul_sum]
  have hsumPos :
      0 < ∑ ζ : B → Fin 3, squareTorusBlockFillingWeight w B ξ ζ := by
    by_contra hnot
    have hsumLe :
        ∑ ζ : B → Fin 3, squareTorusBlockFillingWeight w B ξ ζ ≤ 0 := le_of_not_gt hnot
    have hprodLe : c *
        (∑ ζ : B → Fin 3, squareTorusBlockFillingWeight w B ξ ζ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc.le hsumLe
    rw [← hden] at hprodLe
    exact (not_lt_of_ge hprodLe) hext
  by_contra hnone
  have hzero (η : B → Fin 3) : squareTorusBlockFillingWeight w B ξ η = 0 := by
    apply le_antisymm
    · exact le_of_not_gt (fun hpos => hnone ⟨η, hpos⟩)
    · exact squareTorusBlockFillingWeight_nonneg w B ξ η
  have hsumZero :
      (∑ η : B → Fin 3, squareTorusBlockFillingWeight w B ξ η) = 0 := by
    apply Finset.sum_eq_zero
    intro η hη
    exact hzero η
  linarith

private theorem squareTorusExteriorCollisionFree_of_positiveExterior {n : ℕ}
    (w : LiquidHoneycombWeights)
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (ξ : {q : HexCoord ⧸ squareHoneycombPeriod n // q ∉ B} → Fin 3)
    (hext : 0 < squareTorusExteriorPMFEventMass n w B ξ) :
    ∀ η : B → Fin 3, ∀ q r, q ∉ B → r ∉ B →
      squareTorusBlackToWhite n (squareTorusGlueBlackAssignment B η ξ) q =
        squareTorusBlackToWhite n (squareTorusGlueBlackAssignment B η ξ) r → q = r := by
  classical
  obtain ⟨η₀, hη₀⟩ := squareTorusBlockFillingWitness_of_positiveExterior w B ξ hext
  have hinj : Function.Injective
      (squareTorusBlackToWhite n (squareTorusGlueBlackAssignment B η₀ ξ)) := by
    unfold squareTorusBlockFillingWeight at hη₀
    split_ifs at hη₀ with hinj
    · exact hinj
    · norm_num at hη₀
  intro η q r hq hr hqr
  have hqeq : squareTorusGlueBlackAssignment B η ξ q =
      squareTorusGlueBlackAssignment B η₀ ξ q := by
    simp [squareTorusGlueBlackAssignment, hq]
  have hreq : squareTorusGlueBlackAssignment B η ξ r =
      squareTorusGlueBlackAssignment B η₀ ξ r := by
    simp [squareTorusGlueBlackAssignment, hr]
  apply hinj
  change q + QuotientAddGroup.mk
      (honeycombOffset (squareTorusGlueBlackAssignment B η₀ ξ q)) =
    r + QuotientAddGroup.mk
      (honeycombOffset (squareTorusGlueBlackAssignment B η₀ ξ r))
  change q + QuotientAddGroup.mk
      (honeycombOffset (squareTorusGlueBlackAssignment B η ξ q)) =
    r + QuotientAddGroup.mk
      (honeycombOffset (squareTorusGlueBlackAssignment B η ξ r)) at hqr
  rw [← hqeq, ← hreq]
  exact hqr

/-- The full-exterior conditional kernel is constant on fibers of the contact-collar record. -/
theorem squareTorusFullExteriorKernel_constant_on_collar (n : ℕ)
    (w : LiquidHoneycombWeights)
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n)) :
    ∀ ξ ξ' : {q : HexCoord ⧸ squareHoneycombPeriod n // q ∉ B} → Fin 3,
      entropyMarginalRight
          (squareTorusExteriorJointRecordLaw n w B) ξ ≠ 0 →
      entropyMarginalRight
          (squareTorusExteriorJointRecordLaw n w B) ξ' ≠ 0 →
      squareTorusExteriorCollarRecord B ξ = squareTorusExteriorCollarRecord B ξ' →
      finiteConditionalLaw
          (squareTorusExteriorJointRecordLaw n w B) ξ =
        finiteConditionalLaw
          (squareTorusExteriorJointRecordLaw n w B) ξ' := by
  classical
  intro ξ ξ' hξ hξ' hcollar
  let p := squareTorusExteriorJointRecordLaw n w B
  have hp : IsFiniteProbability p := by
    exact (squareTorusMatchingRealMass_probability n w).push _
  have hExtPos : 0 < squareTorusExteriorPMFEventMass n w B ξ := by
    have hmpos : 0 < entropyMarginalRight p ξ :=
      lt_of_le_of_ne (hp.marginalRight.1 ξ) (Ne.symm hξ)
    simpa [p, squareTorusJointExteriorLaw_marginal_eq_eventMass] using hmpos
  have hExtPos' : 0 < squareTorusExteriorPMFEventMass n w B ξ' := by
    have hmpos : 0 < entropyMarginalRight p ξ' :=
      lt_of_le_of_ne (hp.marginalRight.1 ξ') (Ne.symm hξ')
    simpa [p, squareTorusJointExteriorLaw_marginal_eq_eventMass] using hmpos
  have hcollar' : ∀ q (hq : q ∈ squareTorusBlackContactBoundary n B),
      squareTorusExteriorValue B ξ q (Finset.mem_filter.mp hq |>.2.1) =
        squareTorusExteriorValue B ξ' q (Finset.mem_filter.mp hq |>.2.1) := by
    intro q hq
    have heq := congrFun hcollar ⟨q, hq⟩
    simpa [squareTorusExteriorCollarRecord, squareTorusExteriorValue] using heq
  have hfill : ∀ η : B → Fin 3,
      squareTorusBlockConditionalFillingProbability w B ξ η =
        squareTorusBlockConditionalFillingProbability w B ξ' η := by
    intro η
    have hout := squareTorusExteriorCollisionFree_of_positiveExterior w B ξ hExtPos
    have hout' := squareTorusExteriorCollisionFree_of_positiveExterior w B ξ' hExtPos'
    exact squareTorusBlockConditionalFillingProbability_eq_of_same_collar
      w B ξ ξ' hcollar' hout hout' η
  have hkernel (ζ : ({q : HexCoord ⧸ squareHoneycombPeriod n // q ∉ B} → Fin 3))
      (hζ : entropyMarginalRight p ζ ≠ 0) (η : B → Fin 3) :
      finiteConditionalLaw p ζ η =
        squareTorusBlockConditionalFillingProbability w B ζ η := by
    have hζpos : 0 < squareTorusExteriorPMFEventMass n w B ζ := by
      have hpMarg : IsFiniteProbability p := hp
      have hmpos : 0 < entropyMarginalRight p ζ :=
        lt_of_le_of_ne (hpMarg.marginalRight.1 ζ) (Ne.symm hζ)
      simpa [p, squareTorusJointExteriorLaw_marginal_eq_eventMass] using hmpos
    have hAtom := squareTorusJointExteriorLaw_atom_eq_eventMass n w B ζ η
    have hMarg := squareTorusJointExteriorLaw_marginal_eq_eventMass n w B ζ
    have hRatio := squareTorusConditionalBlockLaw_eq_filling_of_positiveExterior
      n w B ζ hζpos η
    change squareTorusExteriorJointRecordLaw n w B (η, ζ) /
      entropyMarginalRight (squareTorusExteriorJointRecordLaw n w B) ζ = _
    rw [hAtom, hMarg]
    exact hRatio.symm
  funext η
  calc
    finiteConditionalLaw p ξ η =
        squareTorusBlockConditionalFillingProbability w B ξ η := hkernel ξ hξ η
    _ = squareTorusBlockConditionalFillingProbability w B ξ' η := hfill η
    _ = finiteConditionalLaw p ξ' η := (hkernel ξ' hξ' η).symm

/-- Conditioning a square-torus block on its whole exterior is equivalent to conditioning on its
contact collar, by the finite matching Markov property (the proof of Lemma 5.3 [`lem:entropy-patch`]). -/
theorem squareTorusConditionalRecordEntropy_fullExterior_eq_contactCollar (n : ℕ)
    (w : LiquidHoneycombWeights)
    (B : Finset (HexCoord ⧸ squareHoneycombPeriod n)) :
    squareTorusConditionalRecordEntropy n w B
        ((Finset.univ : Finset (HexCoord ⧸ squareHoneycombPeriod n)) \ B) =
      conditionalShannonEntropy (squareTorusBlockContactCollarLaw n w B) := by
  classical
  let p := squareTorusExteriorJointRecordLaw n w B
  let g := squareTorusExteriorCollarRecord B
  have hp : IsFiniteProbability p := (squareTorusMatchingRealMass_probability n w).push _
  have hconstant := squareTorusFullExteriorKernel_constant_on_collar n w B
  have hmarkov := conditionalShannonEntropy_eq_of_kernel_constant_on_fibers p hp g hconstant
  have hpush : entropyPush p (fun z => (z.1, g z.2)) =
      squareTorusBlockContactCollarLaw n w B := by
    unfold p g squareTorusExteriorJointRecordLaw squareTorusBlockContactCollarLaw
    rw [entropyPush_comp]
    congr 1
  have hsource := squareTorusConditionalRecordEntropy_eq_exteriorLaw n w B
  calc
    squareTorusConditionalRecordEntropy n w B
        ((Finset.univ : Finset (HexCoord ⧸ squareHoneycombPeriod n)) \ B) =
        conditionalShannonEntropy (squareTorusExteriorJointRecordLaw n w B) := hsource
    _ = conditionalShannonEntropy (entropyPush p fun z => (z.1, g z.2)) := hmarkov
    _ = conditionalShannonEntropy (squareTorusBlockContactCollarLaw n w B) := by rw [hpush]

end TiltedIsing.Impl.Dimers

end
