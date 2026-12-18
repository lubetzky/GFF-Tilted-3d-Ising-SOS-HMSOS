-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondParentPermutation
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondProjectionResponse
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondTopResponse
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondResolveParent
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.Tactic

/-! # The finite signed parent as a response to one prepared child -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- The complete signed sum over ordered retained embeddings of the parent. -/
noncomputable def secondParentMultilinear {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (C : Leg → Leg → ℂ)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    MultilinearMap ℂ (fun _ : PlaneSlot degree => PlaneField) ℂ :=
  ∑ e, parentOrderedMultilinear C e c k

/-- The multilinear response retains every ordered embedding exactly once. -/
theorem secondParentMultilinear_apply {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (C : Leg → Leg → ℂ) (c : Fin (2 * (d + 1)) → Fin 4)
    (k : Fin (2 * (d + 1)) → Momentum) (F : PlaneSlot degree → PlaneField) :
    secondParentMultilinear C c k F = ∑ e, parentOrderedSymbol C F e c k := by
  simp only [secondParentMultilinear, _root_.sum_apply]
  rfl

/-- The retained and internal permutations transport simultaneously
even when the fields are finite sums or differences of point fields. -/
theorem secondParentMultilinear_permute {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (C : Leg → Leg → ℂ) (hC : ∀ x y, C x y = -C y x)
    (F : PlaneSlot degree → PlaneField) (σ : ∀ i, Equiv.Perm (Fin (2 * (degree i + 1))))
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    let p := Equiv.sigmaCongrRight σ
    secondParentMultilinear C c k (F ∘ p) =
      (∏ i, ((Equiv.Perm.sign (σ i) : ℤ) : ℂ)) * secondParentMultilinear C c k F := by
  intro p
  let P := secondParentMultilinear (degree := degree) C c k
  let S : ℂ := ∏ i, ((Equiv.Perm.sign (σ i) : ℤ) : ℂ)
  have h : P.domDomCongr p = S • P := by
    apply Module.Basis.ext_multilinear (fun _ => Finsupp.basisSingleOne)
    intro u
    change P (fun i => planeFieldAt (u (p i))) = S * P (fun i => planeFieldAt (u i))
    simp only [P, secondParentMultilinear_apply]
    exact secondParent_sum_ordered_permute_inputs C hC u σ c k
  exact congrArg (fun M : MultilinearMap ℂ (fun _ : PlaneSlot degree => PlaneField) ℂ => M F) h

private def childSlotEquiv {s : ℕ} (degree : Fin (s + 1) → ℕ) (i : Fin (s + 1)) :
    {b : PlaneSlot degree // b.1 = i} ≃ Fin (2 * (degree i + 1)) where
  toFun b := b.property ▸ b.val.2
  invFun j := ⟨⟨i, j⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨j, b⟩, h⟩
    change j = i at h
    subst j
    rfl
  right_inv _ := rfl

/-- Hold the other child slots fixed and view the signed parent contraction
as a multilinear response to the indicated child. -/
noncomputable def secondParentChildResponse {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (C : Leg → Leg → ℂ) (c : Fin (2 * (d + 1)) → Fin 4)
    (k : Fin (2 * (d + 1)) → Momentum) (i : Fin (s + 1)) (F : PlaneSlot degree → PlaneField) :
    MultilinearMap ℂ (fun _ : Fin (2 * (degree i + 1)) => PlaneField) ℂ :=
  ((secondParentMultilinear C c k).domDomRestrict (fun b => b.1 = i) (fun b => F b.val))
    |>.domDomCongr (childSlotEquiv degree i)

/-- Insert the selected child fields in their original parent slots. -/
theorem secondParentChildResponse_apply {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (C : Leg → Leg → ℂ) (c : Fin (2 * (d + 1)) → Fin 4)
    (k : Fin (2 * (d + 1)) → Momentum) (i : Fin (s + 1)) (F : PlaneSlot degree → PlaneField)
    (V : Fin (2 * (degree i + 1)) → PlaneField) :
    secondParentChildResponse C c k i F V =
      secondParentMultilinear C c k (fun b => if h : b.1 = i then V (h ▸ b.2) else F b) := by
  simp only [secondParentChildResponse, MultilinearMap.domDomCongr_apply,
    MultilinearMap.domDomRestrict_apply, childSlotEquiv, Equiv.coe_fn_mk]

/-- A quadratic child's six point terms and a quartic child's two point
terms give the full finite response to their printed remainders. The
chosen child can belong to a unary or a branching second vertex. -/
theorem secondParentChildResponse_remainder {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (C : Leg → Leg → ℂ) (c : Fin (2 * (d + 1)) → Fin 4)
    (k : Fin (2 * (d + 1)) → Momentum) (i : Fin (s + 1)) (F : PlaneSlot degree → PlaneField)
    (A : ℂ) (u : Fin (2 * (degree i + 1)) → Leg) :
    let R := secondParentChildResponse C c k i F
    (remainderAt (degree i) A u).response (degree i) R =
      A * ∑ j : Fin (secondRemainderTermCount (degree i)),
        secondRemainderTermWeight (degree i) u j *
          R (fun b => planeFieldAt (secondRemainderTermWord (degree i) u j b)) := by
  classical
  intro R
  suffices h : ∀ (m : ℕ) (G : MultilinearMap ℂ (fun _ : Fin (2 * (m + 1)) => PlaneField) ℂ)
      (v : Fin (2 * (m + 1)) → Leg),
      (remainderAt m A v).response m G =
        A * ∑ j : Fin (secondRemainderTermCount m), secondRemainderTermWeight m v j *
          G (fun b => planeFieldAt (secondRemainderTermWord m v j b)) from h _ R u
  intro m G v
  rcases m with _ | _ | m
  · simpa only [remainderAt, TreeWords.response, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, dite_true] using
      congrArg (A * ·) (secondQuadraticRemainder_response_eq_resolved G v)
  · simp only [remainderAt, TreeWords.response, List.map_ofFn, List.sum_ofFn,
      Function.comp_apply, dite_true, ← Finset.mul_sum]
    exact congrArg (A * ·) (secondQuarticRemainder_response_eq_resolved G v)
  · simp only [remainderAt, TreeWords.response, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, dite_true, secondRemainderTermCount, secondRemainderTermWeight,
      secondRemainderTermWord, one_mul]
    change _ = A * ∑ _j : Fin 1, G (fun i => planeFieldAt (v i))
    rw [Fin.sum_univ_one]

end TiltedIsing.Impl.Reference.GMT17Printed
