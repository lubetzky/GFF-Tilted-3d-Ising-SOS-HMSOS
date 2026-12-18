-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusSourceRelabeling
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-! # Reindexing a marked coupling or density word -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann

/-- Place the marked label last and retain the enumeration of the
unmarked labels on the remaining slots. -/
@[expose] noncomputable def referenceUV_markedLabelEquiv
    {V : Type*} [DecidableEq V] {r : ℕ} (S : Finset V) (p : V) (hp : p ∉ S)
    (e : Fin r ≃ S) : Fin (r+1) ≃ (insert p S : Finset V) :=
  (finSuccEquiv' (Fin.last r)).trans ((Equiv.optionCongr e).trans
    (Finset.subtypeInsertEquivOption hp).symm)

theorem referenceUV_markedLabelEquiv_last
    {V : Type*} [DecidableEq V] {r : ℕ} (S : Finset V) (p : V) (hp : p ∉ S)
    (e : Fin r ≃ S) : (referenceUV_markedLabelEquiv S p hp e (Fin.last r)).val = p := by
  unfold referenceUV_markedLabelEquiv
  simp only [Equiv.trans_apply, finSuccEquiv'_at]
  rfl

theorem referenceUV_markedLabelEquiv_castSucc
    {V : Type*} [DecidableEq V] {r : ℕ} (S : Finset V) (p : V) (hp : p ∉ S)
    (e : Fin r ≃ S) (i : Fin r) :
    (referenceUV_markedLabelEquiv S p hp e (Fin.castSucc i)).val = (e i).val := by
  unfold referenceUV_markedLabelEquiv
  rw [Equiv.trans_apply, finSuccEquiv'_below (Fin.castSucc_lt_last i)]
  rfl

/-- A marked label can be read at the end of the cumulant word.
All factorials come from the number of vertices and the same labels
are present on both sides. -/
theorem referenceUV_gaussianCovarianceJointCumulant_insert_last
    {V : Type*} [LinearOrder V] {r n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ)
    (S : Finset V) (p : V) (hp : p ∉ S) (e : Fin r ≃ S)
    (X : V → GaussianExternalAlgebra n d) (hX : ∀ i j, Commute (X i) (X j)) :
    gaussianCovarianceJointCumulant C (fun i : ↥(insert p S) => X i) =
      gaussianCovarianceJointCumulant C (Fin.lastCases (X p) (fun i => X (e i))) := by
  let E := referenceUV_markedLabelEquiv S p hp e
  have he : (fun (i : ↥(insert p S)) => X i) ∘ E =
      Fin.lastCases (X p) (fun i => X (e i)) := by
    funext i
    refine Fin.lastCases (motive := fun i => ((fun (j : ↥(insert p S)) => X j) ∘ E) i =
      Fin.lastCases (X p) (fun i => X (e i)) i) ?_ ?_ i
    · simp only [Function.comp_apply, E, referenceUV_markedLabelEquiv_last, Fin.lastCases_last]
    · intro j
      simp only [Function.comp_apply, E, referenceUV_markedLabelEquiv_castSucc, Fin.lastCases_castSucc]
  rw [← he]
  exact (referenceUV_gaussianCovarianceJointCumulant_equiv C (fun i : ↥(insert p S) => X i) (fun i j => hX i j) E).symm

/-- Put two distinguished labels at the end of a list of constant
base words, preserving their order. -/
theorem referenceUV_gaussianCovarianceJointCumulant_insert_two_last
    {V : Type*} [LinearOrder V] {r n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ)
    (S : Finset V) (p m : V) (hp : p ∉ S) (hm : m ∉ S) (hpm : p ≠ m)
    (e : Fin r ≃ S) (X : V → GaussianExternalAlgebra n d)
    (hX : ∀ i j, Commute (X i) (X j))
    (Y : GaussianExternalAlgebra n d) (hY : ∀ i : S, X i = Y) :
    gaussianCovarianceJointCumulant C (fun i : ↥(insert m (insert p S)) => X i) =
      gaussianCovarianceJointCumulant C
        (Fin.lastCases (X m) (Fin.lastCases (X p) (fun _ : Fin r => Y))) := by
  let E := referenceUV_markedLabelEquiv S p hp e
  have hm' : m ∉ insert p S := fun ha => (Finset.mem_insert.mp ha).elim hpm.symm hm
  rw [referenceUV_gaussianCovarianceJointCumulant_insert_last C (insert p S) m hm' E X hX]
  apply congrArg (gaussianCovarianceJointCumulant C)
  apply congrArg (fun a : Fin (r+1) → GaussianExternalAlgebra n d =>
    Fin.lastCases (motive := fun _ => GaussianExternalAlgebra n d) (X m) a)
  funext i
  refine Fin.lastCases (motive := fun i =>
    X (E i) = Fin.lastCases (X p) (fun _ : Fin r => Y) i) ?_ ?_ i
  · simp only [E, referenceUV_markedLabelEquiv_last, Fin.lastCases_last]
  · intro j
    simp only [E, referenceUV_markedLabelEquiv_castSucc, Fin.lastCases_castSucc]
    exact hY (e j)

end TiltedIsing.Impl.RG
