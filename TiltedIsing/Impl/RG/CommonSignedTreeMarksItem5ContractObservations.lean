-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredObservations

import Mathlib.Tactic

/-! # Observations and chronological marks

Lemma 5.32 [`lem:marked-source-comparison`]. The centered finite
prefix and the prescribed untruncated prefix have the same four
coefficient queries.
-/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- A coefficient of one of the four item-5 outputs. The bilinear is
read in the black–white orientation before its embedding by `sourceLocal`. -/
inductive Item5Observation
  | scalar (e : PosWord)
  | remainder (e : PosWord) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt)
  | bilinear (e : CoefficientRgEdge) (v w : Fin 2)
  | unit (k : ℕ) (e : CoefficientRgEdge) (v w v' w' : Fin 2)

namespace Item5Observation

variable {D : KernelChart}

/-- The production observations of the prescribed independent tables.
The source-local read and the unit column use the outgoing reference
divisor of that same prescribed expansion. -/
noncomputable def production (B : Item5PrimitivePrefix D) (j : ℕ) : Item5Observation → ℂ
  | .scalar e => connectedScalar (B.paired j) (B.sourcePrepared j) (e.1 :: e.2)
  | .remainder e n a x => B.sourcePrefix (j + 1) e n a x
  | .bilinear e v w => B.bilinearIncrement j e v w
  | .unit k e v w v' w' => B.unitMatrix j k e (v', w') (v, w)

/-- The very same queries on one common centered finite cutoff. In the
bilinear and unit cases the probe window includes the carry subtraction. -/
noncomputable def finite (B : Item5PrimitivePrefix D) (F : Item5JointWindow)
    (P : Finset (Fin 2 → Pt)) (j : ℕ) : Item5Observation → ℂ
  | .scalar e => B.centeredScalar F j e
  | .remainder e n a x => (B.centeredPrefix F (j + 1)).source e n a x
  | .bilinear e v w => B.centeredBilinearIncrement F P j e v w
  | .unit k e v w v' w' => B.centeredUnitMatrix F P j k e v w v' w'

/-- Embed a positive observation in its coefficient carrier. A source
scalar has field degree zero. The local observation is the singleton
bilinear at degree two. -/
noncomputable def kernel (read : Item5Observation → ℂ) :
    Fin 3 → SourceWord → Raw
  | 0, [] => fun _ _ _ => 0
  | 0, e :: es => sourceRGRawSector (n := 0) (fun _ _ => read (.scalar (e, es)))
  | 1, [] => fun _ _ _ => 0
  | 1, e :: es => fun n a x => read (.remainder (e, es) n a x)
  | 2, [e] => sourceLocal e (fun v w => read (.bilinear e v w))
  | 2, _ => fun _ _ _ => 0

/-- One chronological switch. The initial mark is separate from a
shell-zero covariance, local or normalization mark. -/
def switch (X Y : Item5PrimitivePrefix D) {j : ℕ}
    (read : Item5PrimitivePrefix D → Item5Observation → ℂ)
    (q : Item5Observation) : Option (Fin (j + 1)) → ℂ
  | none => read (X.replaceBefore Y 0) q - read X q
  | some t => read (X.replaceBefore Y (t.val + 1)) q - read (X.replaceBefore Y t.val) q

/-- On a common finite cutoff the endpoint and every visited shell
give the signed chronological comparison of all four observations. -/
theorem sum_switch_finite (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow)
    (P : Finset (Fin 2 → Pt)) (j : ℕ) (q : Item5Observation) :
    (∑ t : Option (Fin (j + 1)), switch X Y (fun B => finite B F P j) q t) =
      finite Y F P j q - finite X F P j q := by
  rw [Fintype.sum_option]
  simp only [switch]
  rw [Fin.sum_univ_eq_sum_range (fun t : ℕ =>
    finite (X.replaceBefore Y (t + 1)) F P j q - finite (X.replaceBefore Y t) F P j q)]
  cases q with
  | scalar e => exact (X.centeredScalar_sub_eq_telescope Y F j e).symm
  | remainder e n a x => exact (X.centeredSource_sub_eq_telescope Y F j e n a x).symm
  | bilinear e v w => exact (X.centeredBilinearIncrement_sub_eq_telescope Y F P j e v w).symm
  | unit k e v w v' w' =>
    exact (X.centeredUnitMatrix_sub_eq_telescope Y F P j k e v w v' w').symm

private theorem replaceBefore_sourcePrepared (X Y : Item5PrimitivePrefix D)
    {j t : ℕ} (ht : j < t) :
    (X.replaceBefore Y t).sourcePrepared j = Y.sourcePrepared j := by
  have hH : (fun i : Fin (j + 1) => (X.replaceBefore Y t).history i.val) =
      fun i => Y.history i.val := by
    funext i
    exact ite_eq_left (i.isLt.trans_le ht)
  have hstate : (X.replaceBefore Y t).state j = Y.state j := by
    simp only [Item5PrimitivePrefix.state, hH, X.replaceBefore_ordinaryPrefix Y ht]
  have hsource : (X.replaceBefore Y t).source j = Y.source j := ite_eq_left ht
  simp only [Item5PrimitivePrefix.sourcePrepared, hstate,
    X.replaceBefore_sourcePrefix Y ht.le, hsource]

private theorem replaceBefore_bilinear (X Y : Item5PrimitivePrefix D)
    {j t : ℕ} (ht : j < t) (e : CoefficientRgEdge) (v w : Fin 2) :
    (X.replaceBefore Y t).bilinearIncrement j e v w = Y.bilinearIncrement j e v w := by
  have hp : (X.replaceBefore Y t).paired j = Y.paired j := ite_eq_left ht
  have ho : (X.replaceBefore Y t).outgoing j = Y.outgoing j := ite_eq_left ht
  have hs : (X.replaceBefore Y t).source j = Y.source j := ite_eq_left ht
  simp only [Item5PrimitivePrefix.bilinearIncrement, Item5PrimitivePrefix.bilinearRead,
    Item5PrimitivePrefix.sourceCarry, hp, ho, hs, replaceBefore_sourcePrepared X Y ht]
  rfl

/-- All four prescribed observations have switched to the new expansion
once the cursor has passed the root. The source injection for the unit
column commutes with that cursor. -/
theorem replaceBefore_production (X Y : Item5PrimitivePrefix D)
    {j t : ℕ} (ht : j < t) (q : Item5Observation) :
    production (X.replaceBefore Y t) j q = production Y j q := by
  cases q with
  | scalar e =>
    have hp : (X.replaceBefore Y t).paired j = Y.paired j := ite_eq_left ht
    simp only [production, hp, replaceBefore_sourcePrepared X Y ht]
  | remainder e n a x =>
    simp only [production, X.replaceBefore_sourcePrefix Y (Nat.succ_le_of_lt ht)]
  | bilinear e v w => exact replaceBefore_bilinear X Y ht e v w
  | unit k e v w v' w' =>
    simp only [production, Item5PrimitivePrefix.unitMatrix, Item5PrimitivePrefix.withUnitSource_replaceBefore]
    exact replaceBefore_bilinear _ _ ht e v' w'

/-- The production observations share the same signed chronological
grouping as their finite counterparts. -/
theorem sum_switch_production (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (q : Item5Observation) :
    (∑ t : Option (Fin (j + 1)), switch X Y (fun B => production B j) q t) =
      production Y j q - production X j q := by
  rw [Fintype.sum_option]
  simp only [switch]
  rw [Fin.sum_univ_eq_sum_range (fun t : ℕ =>
    production (X.replaceBefore Y (t + 1)) j q - production (X.replaceBefore Y t) j q)]
  have h := (X.replaceBefore_telescope Y j (fun B => production B j q)).symm
  simpa only [replaceBefore_production X Y (Nat.lt_succ_self j)] using h

end Item5Observation

end TiltedIsing.Impl.RG.Packet3
