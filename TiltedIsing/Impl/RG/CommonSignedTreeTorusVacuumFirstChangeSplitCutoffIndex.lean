-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitExceptionalCutoffs
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitSum
import Mathlib.Data.Finite.Sigma
import Mathlib.Tactic

/-! # The disjoint split with the exceptional endpoint evaluated cutoff by cutoff -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer
open scoped Classical

/-- The rows common to both descriptions of the exceptional cutoffs. -/
@[expose] def PhysicalVacuumTreeSplitIndex.keepsCutoffRow
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {T : RGTorusShape} {hT : T ∈ D.tori}
    {E : Finset CoefficientRgEdge} {m k : ℕ} {word : Fin (m+1) → E} :
    PhysicalVacuumTreeSplitIndex D hT word k → Prop
  | .exceptional .. => False
  | _ => True

/-- The short and long regular and omitted rows keep their indices.
An exceptional row records its first large torus endpoint and one of
the two original cutoff labels. -/
abbrev PhysicalVacuumTreeSplitCutoffIndex
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {m : ℕ} (word : Fin (m+1) → E) (k : ℕ) :=
  {i : PhysicalVacuumTreeSplitIndex D hT word k // i.keepsCutoffRow} ⊕
    (Σ owner : Fin (m+1) → Fin (k+1), PhysicalVacuumExceptionalCutoffIndex D T word owner × Fin 2)

/-- Evaluate the revised row directly on its contraction and cutoff. -/
@[expose] noncomputable def physicalVacuumTreeSplitCutoffRow
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ)
    {E : Finset CoefficientRgEdge} {m k : ℕ} (word : Fin (m+1) → E) :
    PhysicalVacuumTreeSplitCutoffIndex D hT word k → ℂ
  | .inl i => physicalVacuumTreeSplitRow D β ξ hT G cut S O r word i.val
  | .inr i => physicalVacuumExceptionalCutoffRow D β ξ hT G cut S O r word i.1 i.2.2 i.2.1

private def exceptionalChangesEquiv
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {m : ℕ} (word : Fin (m+1) → E) (k : ℕ) :
    (Σ owner : Fin (m+1) → Fin (k+1), Σ i : PhysicalVacuumExceptionalCutoffIndex D T word owner,
      PhysicalVacuumCovarianceChange i.1.val) ≃
      {z : PhysicalVacuumTreeSplitIndex D hT word k // ¬z.keepsCutoffRow} where
  toFun i := ⟨.exceptional i.2.1.1.val i.1 i.2.1.1.property i.2.1.2 i.2.2, id⟩
  invFun
    | ⟨.exceptional i owner hi mark change,_⟩ => ⟨owner,⟨⟨⟨i,hi⟩,mark⟩,change⟩⟩
    | ⟨.short ..,h⟩ | ⟨.longTorus ..,h⟩ | ⟨.longPlane ..,h⟩ | ⟨.omitted ..,h⟩ => (h trivial).elim
  left_inv := by rintro ⟨_,⟨⟨⟨_,_⟩,_⟩,_⟩⟩; rfl
  right_inv := by
    rintro ⟨z,h⟩
    cases z
    case exceptional => rfl
    all_goals exact (h trivial).elim

private theorem tsum_cutoff_eq {O : Type} {I : O → Type} {C : (o : O) → I o → Type}
    [Fintype O] [∀ o, Fintype (I o)] [∀ o i, Fintype (C o i)]
    (f : (o : O) → I o → Fin 2 → ℂ) (g : (o : O) → (i : I o) → C o i → ℂ)
    (h : ∀ o i, (∑ j, f o i j) = ∑ j, g o i j) :
    (∑' x : Σ o, I o × Fin 2, f x.1 x.2.1 x.2.2) =
      ∑' x : Σ o, Σ i, C o i, g x.1 x.2.1 x.2.2 := by
  classical
  simp only [tsum_fintype, Fintype.sum_sigma, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun i _ => h o i

/-- At each connected order the revised index has the same signed sum.
The comparison holds before summing in connected order, with the
original allocation and first exceptional endpoint visible. -/
theorem physicalVacuumTreeSplitCutoff_hasSum_order_of_splitMass
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ)
    {E : Finset CoefficientRgEdge} {m k : ℕ} (word : Fin (m+1) → E) (value : ℂ) :
    let old := physicalVacuumTreeSplitRow D β ξ hT G cut S O r word (k := k)
    let row := physicalVacuumTreeSplitCutoffRow D β ξ hT G cut S O r word (k := k)
    Summable (fun i => ‖old i‖) → HasSum old value →
    Summable (fun i => ‖row i‖) ∧ HasSum row value := by
  classical
  intro old row hnorm hold
  let I := PhysicalVacuumTreeSplitIndex D hT word k
  let R : Set I := {i | i.keepsCutoffRow}
  let Q := Σ owner : Fin (m+1) → Fin (k+1), PhysicalVacuumExceptionalCutoffIndex D T word owner × Fin 2
  let P := Σ owner : Fin (m+1) → Fin (k+1), Σ i : PhysicalVacuumExceptionalCutoffIndex D T word owner,
    PhysicalVacuumCovarianceChange i.1.val
  letI finiteExceptional (owner : Fin (m+1) → Fin (k+1)) :
      Fintype (PhysicalVacuumExceptionalCutoffIndex D T word owner) := by
    unfold PhysicalVacuumExceptionalCutoffIndex
    infer_instance
  letI finiteQ : Fintype Q := by unfold Q; infer_instance
  letI finiteP : Fintype P := by unfold P; infer_instance
  let exception := exceptionalChangesEquiv D hT word k
  let f (i : Q) := physicalVacuumExceptionalCutoffRow D β ξ hT G cut S O r word i.1 i.2.2 i.2.1
  have hR : Summable (fun i : R => ‖old i.val‖) := hnorm.comp_injective Subtype.val_injective
  have hQ : Summable (fun i => ‖f i‖) := Summable.of_finite
  have hn : Summable (fun i => ‖row i‖) := Summable.sum _ hR hQ
  refine ⟨hn,hn.of_norm.hasSum_iff.mpr ?_⟩
  have heq : (∑' i : Q, f i) = ∑' i : (Rᶜ : Set I), old i.val := by
    change (∑' i : Q, f i) = ∑' i : {z : I // ¬z.keepsCutoffRow}, old i.val
    rw [← exception.tsum_eq (fun i : {z : I // ¬z.keepsCutoffRow} => old i.val)]
    change (∑' i : Q, f i) = ∑' i : P, old (exception i).val
    exact tsum_cutoff_eq
      (fun owner i j => physicalVacuumExceptionalCutoffRow D β ξ hT G cut S O r word owner j i)
      (fun owner i ch => physicalVacuumTreeSplitRow D β ξ hT G cut S O r word
        (.exceptional i.1.val owner i.1.property i.2 ch))
      (physicalVacuumExceptionalCutoffRow_sum_eq_changes D β ξ hT G cut S O r word)
  rw [Summable.tsum_sum (f := row) hR.of_norm hQ.of_norm]
  change (∑' i : R, old i.val) + (∑' i : Q, f i) = _
  rw [heq, hnorm.of_norm.tsum_subtype_add_tsum_subtype_compl R, hold.tsum_eq]

end TiltedIsing.Impl.RG.Packet3

