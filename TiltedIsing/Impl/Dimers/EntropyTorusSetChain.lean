-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.EntropyTorusChainRule
public import TiltedIsing.Impl.Dimers.EntropyTorusFinite
public import TiltedIsing.External.Defs.LiquidHoneycombWeights
import Mathlib.Tactic

/-!
# Chain inequalities for finite torus records

The finite-volume lower entropy estimate is organized by conditioning a block record on the
records in the rest of the torus (the proof of Lemma 5.3 [`lem:entropy-patch`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.RG
open scoped BigOperators

/-- Joint torus record law for two finite sets of black vertices. -/
@[expose] noncomputable def squareTorusJointRecordLaw (n : ℕ)
    (w : LiquidHoneycombWeights)
    (S T : Finset (HexCoord ⧸ squareHoneycombPeriod n)) :
    (S → Fin 3) × (T → Fin 3) → ℝ :=
  entropyPush (squareTorusMatchingRealMass n w)
    (fun M => (squareTorusBlackRecord S M, squareTorusBlackRecord T M))

/-- Conditional entropy of the record on `S` given the record on `T`. -/
@[expose] noncomputable def squareTorusConditionalRecordEntropy (n : ℕ)
    (w : LiquidHoneycombWeights)
    (S T : Finset (HexCoord ⧸ squareHoneycombPeriod n)) : ℝ :=
  conditionalShannonEntropy (squareTorusJointRecordLaw n w S T)

/-- The pair of records on `S` and `T` is an injective recoding of the record on their union. -/
private def squareTorusUnionRecordMap {V : Type*} [DecidableEq V] (S T : Finset V) :
    (↥(S ∪ T) → Fin 3) → (S → Fin 3) × (T → Fin 3) :=
  fun η => (fun q => η ⟨q.1, Finset.mem_union.mpr (Or.inl q.2)⟩,
    fun q => η ⟨q.1, Finset.mem_union.mpr (Or.inr q.2)⟩)

private theorem squareTorusUnionRecordMap_injective {V : Type*} [DecidableEq V]
    (S T : Finset V) :
    Function.Injective (squareTorusUnionRecordMap S T) := by
  intro η ζ h
  funext q
  have hq := Finset.mem_union.mp q.2
  rcases hq with hS | hT
  · have hval := congrFun (congrArg Prod.fst h) ⟨q.1, hS⟩
    exact hval
  · have hval := congrFun (congrArg Prod.snd h) ⟨q.1, hT⟩
    exact hval

/-- The record on a union has the same entropy as the joint records on its two pieces. -/
theorem squareTorusRecordEntropy_joint_eq_union (n : ℕ) (w : LiquidHoneycombWeights)
    (S T : Finset (HexCoord ⧸ squareHoneycombPeriod n)) :
    shannonEntropy (squareTorusJointRecordLaw n w S T) =
      squareTorusRecordEntropy n w (S ∪ T) := by
  classical
  let f := squareTorusUnionRecordMap S T
  have hrecord :
      (fun M => (squareTorusBlackRecord S M, squareTorusBlackRecord T M)) =
        f ∘ squareTorusBlackRecord (S ∪ T) := by
    funext M
    apply Prod.ext <;> funext q <;> rfl
  have hpush : squareTorusJointRecordLaw n w S T =
      entropyPush (entropyPush (squareTorusMatchingRealMass n w)
        (squareTorusBlackRecord (S ∪ T))) f := by
    unfold squareTorusJointRecordLaw
    rw [entropyPush_comp, hrecord]
  rw [hpush]
  unfold squareTorusRecordEntropy
  exact shannonEntropy_push_injective
    (entropyPush (squareTorusMatchingRealMass n w)
      (squareTorusBlackRecord (S ∪ T))) f
    (squareTorusUnionRecordMap_injective S T)

/-- Splitting off the entropy of a conditioning record gives an exact chain identity. -/
theorem squareTorusRecordEntropy_union_chain (n : ℕ) (w : LiquidHoneycombWeights)
    (S T : Finset (HexCoord ⧸ squareHoneycombPeriod n)) :
    squareTorusRecordEntropy n w (S ∪ T) =
      squareTorusConditionalRecordEntropy n w S T +
        squareTorusRecordEntropy n w T := by
  have hmarg : entropyMarginalRight (squareTorusJointRecordLaw n w S T) =
      entropyPush (squareTorusMatchingRealMass n w) (squareTorusBlackRecord T) := by
    calc
      entropyMarginalRight (squareTorusJointRecordLaw n w S T) =
          entropyPush (squareTorusJointRecordLaw n w S T) Prod.snd :=
        entropyMarginalRight_eq_push_snd _
      _ = entropyPush (squareTorusMatchingRealMass n w)
          (Prod.snd ∘ fun M =>
            (squareTorusBlackRecord S M, squareTorusBlackRecord T M)) :=
        entropyPush_comp _ _ _
      _ = _ := rfl
  have hjoint := squareTorusRecordEntropy_joint_eq_union n w S T
  unfold squareTorusConditionalRecordEntropy conditionalShannonEntropy
    squareTorusRecordEntropy
  rw [hmarg]
  unfold squareTorusRecordEntropy at hjoint
  rw [← hjoint]
  ring

/-- Adding another finite record to the conditioning data cannot increase conditional entropy.
This is the set-record form of finite conditional Shannon monotonicity. -/
theorem squareTorusConditionalRecordEntropy_union_right_le (n : ℕ)
    (w : LiquidHoneycombWeights)
    (S T U : Finset (HexCoord ⧸ squareHoneycombPeriod n)) :
    squareTorusConditionalRecordEntropy n w S (T ∪ U) ≤
      squareTorusConditionalRecordEntropy n w S T := by
  classical
  let fTU := squareTorusUnionRecordMap T U
  let pU : (S → Fin 3) × (↥(T ∪ U) → Fin 3) → ℝ :=
    entropyPush (squareTorusMatchingRealMass n w)
      (fun M => (squareTorusBlackRecord S M, squareTorusBlackRecord (T ∪ U) M))
  let p : (S → Fin 3) × ((T → Fin 3) × (U → Fin 3)) → ℝ :=
    entropyPush (squareTorusMatchingRealMass n w)
      (fun M => (squareTorusBlackRecord S M,
        (squareTorusBlackRecord T M, squareTorusBlackRecord U M)))
  have hrecordFactor :
      (fun M => (squareTorusBlackRecord S M,
        (squareTorusBlackRecord T M, squareTorusBlackRecord U M))) =
          (fun M => (squareTorusBlackRecord S M,
            fTU (squareTorusBlackRecord (T ∪ U) M))) := by
    funext M
    apply Prod.ext
    · rfl
    · apply Prod.ext <;> funext q <;> rfl
  have hpush : entropyPush pU (fun z => (z.1, fTU z.2)) = p := by
    change entropyPush
        (entropyPush (squareTorusMatchingRealMass n w)
          (fun M => (squareTorusBlackRecord S M,
            squareTorusBlackRecord (T ∪ U) M)))
        (fun z => (z.1, fTU z.2)) = _
    rw [entropyPush_comp]
    congr 1
  have hp : IsFiniteProbability p :=
    (squareTorusMatchingRealMass_probability n w).push _
  have hmono := conditionalShannonEntropy_mono_conditioning hp
  have hleft :
      conditionalShannonEntropy p = squareTorusConditionalRecordEntropy n w S (T ∪ U) := by
    unfold squareTorusConditionalRecordEntropy squareTorusJointRecordLaw
    rw [← hpush]
    exact conditionalShannonEntropy_push_right_injective pU fTU
      (squareTorusUnionRecordMap_injective T U)
  have hright :
      entropyPush p (fun z => (z.1, z.2.1)) =
        squareTorusJointRecordLaw n w S T := by
    unfold p squareTorusJointRecordLaw
    change entropyPush
        (entropyPush (squareTorusMatchingRealMass n w)
          (fun M => (squareTorusBlackRecord S M,
            (squareTorusBlackRecord T M, squareTorusBlackRecord U M))))
        (fun z => (z.1, z.2.1)) = _
    rw [entropyPush_comp]
    rfl
  rw [← hleft]
  change conditionalShannonEntropy p ≤
    conditionalShannonEntropy (squareTorusJointRecordLaw n w S T)
  rw [← hright]
  exact hmono

/-- Finite-family conditional chain lower bound. Each block is conditioned on the union of the
other blocks and the leftover record. No disjointness assumption is needed for the entropy
inequality itself; disjointness is used by the grid-cover instantiation (the proof of Lemma 5.3 [`lem:entropy-patch`]). -/
theorem squareTorusRecordEntropy_biUnion_ge_conditional (n : ℕ)
    (w : LiquidHoneycombWeights) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset ι)
    (B : ι → Finset (HexCoord ⧸ squareHoneycombPeriod n))
    (R : Finset (HexCoord ⧸ squareHoneycombPeriod n)) :
    squareTorusRecordEntropy n w (I.biUnion B ∪ R) ≥
      (∑ i ∈ I, squareTorusConditionalRecordEntropy n w (B i)
        ((I.erase i).biUnion B ∪ R)) + squareTorusRecordEntropy n w R := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
      let T := I.biUnion B ∪ R
      have hset : (insert a I).biUnion B ∪ R = B a ∪ T := by
        simp [T, Finset.biUnion_insert, ha, Finset.union_assoc]
      have hchain := squareTorusRecordEntropy_union_chain n w (B a) T
      have hsum :
          (∑ i ∈ I, squareTorusConditionalRecordEntropy n w (B i)
            ((I.erase i).biUnion B ∪ R)) + squareTorusRecordEntropy n w R ≤
          squareTorusRecordEntropy n w T := ih
      have hterm (i : ι) (hi : i ∈ I) :
          squareTorusConditionalRecordEntropy n w (B i)
              ((I.erase i).biUnion B ∪ R) ≥
            squareTorusConditionalRecordEntropy n w (B i)
              (((insert a I).erase i).biUnion B ∪ R) := by
        have hsub : ((insert a I).erase i).biUnion B ∪ R =
            B a ∪ ((I.erase i).biUnion B ∪ R) := by
          have hai : a ≠ i := by
            intro h
            subst i
            exact ha hi
          rw [Finset.erase_insert_of_ne hai, Finset.biUnion_insert]
          simp [Finset.union_assoc]
        rw [hsub]
        have hmono := squareTorusConditionalRecordEntropy_union_right_le n w (B i)
          ((I.erase i).biUnion B ∪ R) (B a)
        have hcomm : B a ∪ ((I.erase i).biUnion B ∪ R) =
            ((I.erase i).biUnion B ∪ R) ∪ B a := Finset.union_comm _ _
        rw [hcomm]
        exact hmono
      have hsum' :
          (∑ i ∈ I, squareTorusConditionalRecordEntropy n w (B i)
            (((insert a I).erase i).biUnion B ∪ R)) + squareTorusRecordEntropy n w R ≤
          squareTorusRecordEntropy n w T := by
        have hterms := Finset.sum_le_sum fun i hi => hterm i hi
        calc
          (∑ i ∈ I, squareTorusConditionalRecordEntropy n w (B i)
              (((insert a I).erase i).biUnion B ∪ R)) +
              squareTorusRecordEntropy n w R ≤
            (∑ i ∈ I, squareTorusConditionalRecordEntropy n w (B i)
              ((I.erase i).biUnion B ∪ R)) +
              squareTorusRecordEntropy n w R := by
                have h := add_le_add_left hterms (squareTorusRecordEntropy n w R)
                simpa [add_comm] using h
          _ ≤ squareTorusRecordEntropy n w T := hsum
      rw [hset]
      rw [hchain]
      have hsumInsert :
          (∑ i ∈ insert a I,
            squareTorusConditionalRecordEntropy n w (B i)
              (((insert a I).erase i).biUnion B ∪ R)) =
            squareTorusConditionalRecordEntropy n w (B a) T +
              (∑ i ∈ I,
                squareTorusConditionalRecordEntropy n w (B i)
                  (((insert a I).erase i).biUnion B ∪ R)) := by
        simp [T, ha, Finset.sum_insert, Finset.erase_insert, add_comm]
      rw [hsumInsert]
      linarith

end TiltedIsing.Impl.Dimers

end
