-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceContractedSeries

/-! # The contracted part of the generated ordinary cut series -/

public section

open Set
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- Restrict the generated conserved cut series to positive contraction
count and extend the resulting receiver by zero off the tested degree. -/
theorem packet9RouteB_groupedContractedReceiver_hasSum
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords)
    {f : ℕ} (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane) :
    let Q := Σ r, FiniteWindowGroupedCutIndex r
    let K (q : Q) := finiteWindowGroupedCut q.2.1 q.2.2
    let A := {q : Q // (K q).degree = f}
    let read (q : A) := packet9RouteB_ordinaryCutRemainder D g j U q.val
      (cast (congrArg (fun n => Fin n → Bool × Bool) q.property.symm) α)
      (cast (congrArg (fun n => Slots n 0 → Plane) q.property.symm) μ)
    let J := Σ r : ℕ, Σ p : Fin (r+1) → SelectedScalarInputWord, ContractedCut p
    let G (q : J) := packet9RouteB_groupedParentCutReceiver D g j α μ q.2.1 q.2.2
      (fun k => U (q.2.1 k).1.val 0 (q.2.1 k).2 Fin.elim0)
    Summable read →
      HasSum G (∑' q : {q : A // 0 < (K q.val).pairs}, read q.val) := by
  classical
  intro Q K A read J G hs
  let q (x : J) : Q := ⟨x.1,x.2.1,x.2.2.val⟩
  let Jf := {x : J // (K (q x)).degree = f}
  let e : Jf ≃ {x : A // 0 < (K x.val).pairs} :=
    { toFun := fun x => ⟨⟨q x.val,x.property⟩,x.val.2.2.property⟩
      invFun := fun x => ⟨⟨x.val.val.1,x.val.val.2.1,⟨x.val.val.2.2,x.property⟩⟩,x.val.property⟩
      left_inv := by rintro ⟨⟨r,p,b⟩,h⟩; rfl
      right_inv := by rintro ⟨⟨⟨r,p,b⟩,h⟩,hb⟩; rfl }
  have h := e.hasSum_iff.mpr (hs.comp_injective Subtype.val_injective).hasSum
  have h₁ : HasSum (fun x : Jf => G x.val) (∑' q : {q : A // 0 < (K q.val).pairs}, read q.val) := by
    refine h.congr_fun (fun x => ?_)
    obtain ⟨⟨r,p,b⟩,hx⟩ := x
    have hdegree : (finiteWindowGroupedCut p b.val).degree = f := hx
    change G ⟨r,p,b⟩ = read (e ⟨⟨r,p,b⟩,hx⟩).val
    have he : (e ⟨⟨r,p,b⟩,hx⟩).val = (⟨⟨r,p,b.val⟩,hdegree⟩ : A) := rfl
    rw [he]
    simp only [G, packet9RouteB_groupedParentCutReceiver, packet9RouteB_retainedCutReceiver,
      dite_eq_left hdegree, read, packet9RouteB_ordinaryCutRemainder, Nat.cast_add, Nat.cast_one]
    rfl
  let incl : Jf → J := Subtype.val
  have hi : Function.Injective incl := Subtype.val_injective
  have hz (x : J) (hx : x ∉ range incl) : G x = 0 := by
    have hn : (finiteWindowGroupedCut x.2.1 x.2.2.val).degree ≠ f :=
      fun he => hx ⟨⟨x,he⟩,rfl⟩
    simp only [G, packet9RouteB_groupedParentCutReceiver, packet9RouteB_retainedCutReceiver,
      dite_eq_right hn]
  exact (Function.Injective.hasSum_iff hi hz).mp h₁

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
