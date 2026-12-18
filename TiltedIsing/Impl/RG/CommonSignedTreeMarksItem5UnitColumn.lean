-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Bilinear

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Repeated
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SineCutoff
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteShell
import Mathlib.Tactic

/-! # Unit columns and common-cutoff tests for item 5 -/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- The finite chronological switch uses a common cutoff on the carry and the
read. The outgoing factor is evaluated on the same prescribed table. -/
theorem jointFiniteBilinearIncrement_sub_eq_telescope (X Y : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (P : Finset (Fin 2 → Pt)) (j : ℕ)
    (e : CoefficientRgEdge) (v w : Fin 2) :
    let observe (B : Item5PrimitivePrefix D) := B.jointFiniteBilinearIncrement F P j e v w
    observe Y - observe X =
      (observe (X.replaceBefore Y 0) - observe X) +
        ∑ t ∈ Finset.range (j + 1),
          (observe (X.replaceBefore Y (t + 1)) - observe (X.replaceBefore Y t)) := by
  intro observe
  let N := X.replaceBefore Y (j + 1)
  have hp : N.paired j = Y.paired j := ite_eq_left (Nat.lt_succ_self j)
  have hz : N.outgoing j = Y.outgoing j := ite_eq_left (Nat.lt_succ_self j)
  have hs : N.source j = Y.source j := ite_eq_left (Nat.lt_succ_self j)
  have hi := X.replaceBefore_jointFiniteInput Y F (Nat.lt_succ_self j)
  have he : observe N = observe Y := by
    simp only [observe, jointFiniteBilinearIncrement, jointFiniteOneSourceRead,
      jointFiniteSourceCarry, hp, hz, hs, show N.jointFiniteInput F j = _ from hi,
      show N.initial = Y.initial from rfl]
  have he' : observe (X.replaceBefore Y (j + 1)) = observe Y := he
  have h := X.replaceBefore_telescope Y j observe
  rw [he'] at h
  exact h

/-- A column of the one-source recursion is the response to a single
local basis insertion with the forcing endpoint set to zero. -/
noncomputable def unitMatrix (B : Item5PrimitivePrefix D) (j k : ℕ)
    (e : CoefficientRgEdge) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun output input =>
    (B.withUnitSource k e input.1 input.2).bilinearIncrement j e output.1 output.2

/-- The direct carry of a basis insertion is the flavor identity in its
birth shell. This includes the actual endpoint read at shell zero. -/
theorem withUnitSource_sourceCarry (B : Item5PrimitivePrefix D) (j k : ℕ)
    (e : CoefficientRgEdge) (v w v' w' : Fin 2) :
    (B.withUnitSource k e v w).sourceCarry j e v' w' =
      if j = k ∧ v' = v ∧ w' = w then 1 else 0 := by
  cases j with
  | zero =>
    by_cases hk : k = 0
    · subst k
      simp [sourceCarry, withUnitSource, item5_sourceLocal_read]
    · have hk' : 0 ≠ k := Ne.symm hk
      simp [sourceCarry, withUnitSource, hk, hk', sourceBilinearSymbol, bilinear]
  | succ j =>
    by_cases h : j + 1 = k
    · subst k
      simp [sourceCarry, withUnitSource]
    · simp [sourceCarry, withUnitSource, h]

/-- The corresponding entry in the affine recursion is the generated
bilinear read of the unit insertion, with the identity term removed
before the outgoing division. -/
theorem unitMatrix_apply (B : Item5PrimitivePrefix D) (j k : ℕ)
    (e : CoefficientRgEdge) (v w v' w' : Fin 2) :
    B.unitMatrix j k e (v', w') (v, w) =
      ((B.withUnitSource k e v w).bilinearRead j e v' w' -
        (if j = k ∧ v' = v ∧ w' = w then 1 else 0)) / (1 + B.outgoing j) := by
  unfold unitMatrix bilinearIncrement
  rw [withUnitSource_sourceCarry]
  rfl

/-- On a production history the unit column agrees with the original
one-source recursion, using the zero-source reference divisor. -/
theorem ofExpansion_unitMatrix_apply (B : Item5Expansion D) (ref : ReferenceScalar)
    (j k : ℕ) (e : CoefficientRgEdge) (v w v' w' : Fin 2) :
    (ofExpansion B ref).unitMatrix j k e (v', w') (v, w) =
      B.oneSourceRecursion ref j k e v w v' w' := by
  let Q := ((ofExpansion B ref).withUnitSource k e v w).toItem5Expansion
  have hQ : ofExpansion Q ref = (ofExpansion B ref).withUnitSource k e v w := rfl
  have hs : Q.state = B.state := funext fun _ => rfl
  rw [unitMatrix_apply, ← hQ, ofExpansion_bilinearRead, hs]
  by_cases h : j = k <;>
    simp [Q, withUnitSource, Item5Expansion.oneSourceRecursion, ofExpansion, h]

/-- The finite counterpart retains the identity only if the observation
includes the source origin. In particular a cutoff with no observed placements
has zero response. -/
theorem withUnitSource_jointFiniteSourceCarry (B : Item5PrimitivePrefix D)
    (P : Finset (Fin 2 → Pt)) (j k : ℕ) (e : CoefficientRgEdge) (v w v' w' : Fin 2) :
    (B.withUnitSource k e v w).jointFiniteSourceCarry P j e v' w' =
      if 0 ∈ P ∧ j = k ∧ v' = v ∧ w' = w then 1 else 0 := by
  classical
  cases j with
  | zero =>
    by_cases hk : k = 0
    · subst k
      simp only [jointFiniteSourceCarry, ite_true, withUnitSource, and_self,
        bilinear, item5_sourceLocal_coefficient]
      rw [Finset.sum_ite_eq']
      by_cases h₀ : 0 ∈ P <;> simp [h₀]
    · have hk' : 0 ≠ k := Ne.symm hk
      simp [jointFiniteSourceCarry, withUnitSource, hk, hk', bilinear]
  | succ j =>
    by_cases hk : j + 1 = k
    · subst k
      by_cases hp : 0 ∈ P <;> simp [jointFiniteSourceCarry, withUnitSource, hp]
    · simp [jointFiniteSourceCarry, withUnitSource, hk]

/-- Matrix columns on a common truncated prefix, using the same projection as
the finite positive-source increment. -/
noncomputable def jointFiniteUnitMatrix (B : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (P : Finset (Fin 2 → Pt)) (j k : ℕ)
    (e : CoefficientRgEdge) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun output input => (B.withUnitSource k e input.1 input.2).jointFiniteBilinearIncrement
    F P j e output.1 output.2

/-- The self and branching contributions to the finite bilinear read,
after removing the identity step. -/
noncomputable def jointFiniteBilinearContractions (B : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (P : Finset (Fin 2 → Pt)) (j : ℕ)
    (e : CoefficientRgEdge) (v w : Fin 2) : ℂ :=
  let a : Fin 2 → JetLeg :=
    fun i => ((![jetBlackLabel v, jetWhiteLabel w] : Fin 2 → Fin 4) i, JetMultiIndex.zero)
  let L := F.lattice j
  let g := (B.paired j).value
  let U := B.jointFiniteInput F j
  ∑ x ∈ P,
    ((∑ d ∈ L.self 2, item5FiniteColor d.val.datum L g U [e]
      (fun i => a (Fin.cast d.property i)) (fun i => x (Fin.cast d.property i) + anchor e)) +
    ∑ d ∈ L.branch 2, item5FiniteColor d.2.val L g U [e]
      (fun i => a (Fin.cast d.2.property i)) (fun i => x (Fin.cast d.2.property i) + anchor e))

/-- On every common placement cutoff, the finite direct carry cancels exactly,
leaving the signed self and branching contractions divided in outgoing units. -/
theorem jointFiniteBilinearIncrement_eq_contractions (B : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (P : Finset (Fin 2 → Pt)) (j : ℕ)
    (hz : (B.history 0).2 = 0) (e : CoefficientRgEdge) (v w : Fin 2) :
    B.jointFiniteBilinearIncrement F P j e v w =
      B.jointFiniteBilinearContractions F P j e v w / (1 + B.outgoing j) := by
  have h₀ : B.jointFiniteSourceCarry P j e v w =
      ∑ x ∈ P, bilinear e (B.jointFiniteInput F j [e])
        ![jetBlackLabel v, jetWhiteLabel w] (fun _ => JetMultiIndex.zero) x := by
    cases j with
    | zero => exact B.jointFiniteSourceCarry_zero_eq_input F P hz e v w
    | succ j => exact B.jointFiniteSourceCarry_succ_eq_input F P j e v w
  unfold jointFiniteBilinearIncrement jointFiniteOneSourceRead
  rw [h₀]
  congr 1
  simp only [bilinear, item5FiniteOrderedField, jointFiniteBilinearContractions, Finset.sum_add_distrib]
  abel

/-- The finite matrix coefficient is read directly from the contracted rows of
the unit insertion, including when the insertion is in shell zero or at the root. -/
theorem jointFiniteUnitMatrix_apply (B : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (P : Finset (Fin 2 → Pt)) (j k : ℕ)
    (hz : (B.history 0).2 = 0) (e : CoefficientRgEdge) (v w v' w' : Fin 2) :
    B.jointFiniteUnitMatrix F P j k e (v', w') (v, w) =
      (B.withUnitSource k e v w).jointFiniteBilinearContractions F P j e v' w' /
        (1 + B.outgoing j) :=
  (B.withUnitSource k e v w).jointFiniteBilinearIncrement_eq_contractions F P j hz e v' w'

/-- An empty readout cutoff yields the zero unit matrix, even when the
insertion is at the current shell. -/
theorem jointFiniteUnitMatrix_empty (B : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (j k : ℕ) (e : CoefficientRgEdge) :
    B.jointFiniteUnitMatrix F ∅ j k e = 0 := by
  ext ⟨v', w'⟩ ⟨v, w⟩
  simp [jointFiniteUnitMatrix, jointFiniteBilinearIncrement, jointFiniteOneSourceRead,
    withUnitSource_jointFiniteSourceCarry]

/-- Once the cutoff includes the origin, the former finite unit read and
the common-cutoff matrix have the same entry. -/
theorem jointFiniteUnitMatrix_apply_of_origin_mem (B : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (P : Finset (Fin 2 → Pt)) (hp : 0 ∈ P)
    (j k : ℕ) (e : CoefficientRgEdge) (v w v' w' : Fin 2) :
    B.jointFiniteUnitMatrix F P j k e (v', w') (v, w) =
      B.jointFiniteOneSourceRecursion F P j k e v w v' w' := by
  unfold jointFiniteUnitMatrix jointFiniteBilinearIncrement
  rw [withUnitSource_jointFiniteSourceCarry]
  simp only [hp, true_and]
  rfl

/-- The old finite unit convention has a spurious carry on an empty readout
cutoff. The present convention cancels this carry before division. -/
theorem jointFiniteOneSourceRecursion_empty_birth (B : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (j : ℕ) (e : CoefficientRgEdge) (v w : Fin 2) :
    B.jointFiniteOneSourceRecursion F ∅ j j e v w v w = -1 / (1 + B.outgoing j) := by
  simp [jointFiniteOneSourceRecursion, jointFiniteOneSourceRead]

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

namespace TiltedIsing.Impl.RG.Packet3

end TiltedIsing.Impl.RG.Packet3
