-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesSupportActivity
public import TiltedIsing.Impl.RG.FirstTreesSupportSeries
import Mathlib.Tactic

/-! # Exact tuple aggregation of actual patterns on their supports

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Different input patterns sharing a support are summed
with multiplicity. Nonnegative Fubini identifies their complete labelled
tree sum with the support-tree series, without a convergence
premise or an injective support map.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

/-- Nonnegative finite products commute with independent infinite sums. -/
theorem firstTreePiProduct_tsum (n : ℕ) (P : Fin n → Type*)
    (a : ∀ i, P i → ℝ≥0∞) :
    (∑' f : ∀ i, P i, ∏ i, a i (f i)) = ∏ i, ∑' p, a i p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv P).tsum_eq,ENNReal.tsum_prod']
    change (∑' p : P 0, ∑' f : ∀ i : Fin n, P i.succ,
      ∏ i, a i (Fin.cons p f i)) = _
    simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
    simp_rw [ENNReal.tsum_mul_left,ih]
    rw [ENNReal.tsum_mul_right]

/-- Fibre of a tuple's support map is the product of its actual input
support fibres. No physical disjointness between inputs is required. -/
noncomputable def firstTreeSupportTupleFibre {P X : Type*} {n : ℕ}
    (support : P → Finset X) (T : Fin n → Finset X) :
    {p : Fin n → P // (fun i => support (p i)) = T} ≃
      (∀ i, {p : P // support p = T i}) where
  toFun p i := ⟨p.val i,congrFun p.property i⟩
  invFun p := ⟨fun i => (p i).val,funext (fun i => (p i).property)⟩
  left_inv p := by apply Subtype.ext; rfl
  right_inv p := by funext i; apply Subtype.ext; rfl

/-- Exact support pushforward of the full independent input tuple sum.
`H` can be the product of all actual tree support-edge weights. -/
theorem firstTreePatternTuple_tsum {P X : Type*} (n : ℕ)
    (support : P → Finset X) (activity : P → ℝ≥0∞)
    (H : (Fin n → Finset X) → ℝ≥0∞) :
    (∑' p : Fin n → P, (∏ i, activity (p i))*H (fun i => support (p i))) =
      ∑' T : Fin n → Finset X,
        (∏ i, firstTreeSupportActivity support activity (T i))*H T := by
  rw [← ENNReal.tsum_fiberwise
    (fun p : Fin n → P => (∏ i, activity (p i))*H (fun i => support (p i)))
    (fun p i => support (p i))]
  apply tsum_congr
  intro T
  have he (p : {p : Fin n → P // (fun i => support (p i)) = T}) :
      H (fun i => support (p.val i)) = H T := congrArg H p.property
  change (∑' p : {p : Fin n → P // (fun i => support (p i)) = T},
    (∏ i, activity (p.val i))*H (fun i => support (p.val i))) = _
  simp_rw [he]
  rw [ENNReal.tsum_mul_right]
  congr 1
  calc
    _ = ∑' p : ∀ i : Fin n, {p : P // support p = T i},
        ∏ i, activity (p i).val :=
      (firstTreeSupportTupleFibre support T).tsum_eq (fun p => ∏ i, activity (p i).val)
    _ = ∏ i, ∑' p : {p : P // support p = T i}, activity p.val :=
      firstTreePiProduct_tsum n (fun i => {p : P // support p = T i})
        (fun i p => activity p.val)
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i hi
      let e : {p : P // support p = T i} ≃ (support ⁻¹' {T i}) :=
        { toFun := fun p => ⟨p.val,Set.mem_singleton_iff.mpr p.property⟩
          invFun := fun p => ⟨p.val,Set.mem_singleton_iff.mp p.property⟩
          left_inv := fun p => rfl
          right_inv := fun p => rfl }
      exact e.tsum_eq (fun p => activity p.val)

/-- The original labelled pattern-tree term, including root membership.
It is an explicit product on actual inputs, not a recursive majorant. -/
noncomputable def firstTreePatternParentTerm {P X : Type*} {r : ℕ}
    (parent : Fin r → Fin (r+1)) (support : P → Finset X)
    (activity : P → ℝ≥0∞) (k : X → X → ℝ≥0∞) (x : X)
    (p : Fin (r+1) → P) : ℝ≥0∞ :=
  (if x ∈ support (p 0) then ∏ i, activity (p i) else 0) *
    ∏ j : Fin r, firstTreeSupportEdge k
      (support (p (parent j))) (support (p j.succ))

/-- Exact aggregation of every input pattern tuple for a fixed labelled
contraction tree. The root and all attachment multiplicities are retained. -/
theorem firstTreePatternParentTerm_tsum {P X : Type*} {r : ℕ}
    (parent : Fin r → Fin (r+1)) (support : P → Finset X)
    (activity : P → ℝ≥0∞) (k : X → X → ℝ≥0∞) (x : X) :
    (∑' p : Fin (r+1) → P,
      firstTreePatternParentTerm parent support activity k x p) =
      ∑' T, firstTreeParentSupportTerm parent
        (firstTreeSupportActivity support activity) k x T := by
  have h := firstTreePatternTuple_tsum (r+1) support activity
    (fun T => (if x ∈ T 0 then 1 else 0) *
      ∏ j : Fin r, firstTreeSupportEdge k (T (parent j)) (T j.succ))
  convert h using 1
  · apply tsum_congr
    intro p
    unfold firstTreePatternParentTerm
    split_ifs <;> simp [mul_assoc]
  · apply tsum_congr
    intro T
    unfold firstTreeParentSupportTerm
    split_ifs <;> simp [mul_assoc]

end TiltedIsing.Impl.RG
