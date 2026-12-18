-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesExternalWords

/-! # Output-order and rooted leg sums for a marked BBF term

The output permutation can be replaced by a bijection onto the output
set. After pinning one slot at the root, allowing arbitrary choices of
the other outputs gives a product of one-leg sums (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
-/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical ENNReal

/-- The joint mass of finitely many independent images factors into
the product of their positive one-line masses. -/
theorem torusFirstStep_imageProduct_tsum {A : Type*} {n : ℕ}
    (f : Fin n → A → ℝ≥0∞) :
    (∑' a : Fin n → A, ∏ i, f i (a i)) = ∏ i, ∑' x, f i x := by
  induction n with
  | zero =>
      rw [tsum_eq_single (Fin.elim0 : Fin 0 → A)]
      · simp
      · intro a ha
        exact (ha (funext fun i => Fin.elim0 i)).elim
  | succ n ih =>
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => A)).tsum_eq, ENNReal.tsum_prod']
      simp_rw [Fin.prod_univ_succ]
      change (∑' x : A, ∑' a : Fin n → A, f 0 x * ∏ i, f i.succ (a i)) = _
      simp_rw [ENNReal.tsum_mul_left]
      rw [ih (fun i => f i.succ), ENNReal.tsum_mul_right]

/-- Wick and history signs cost at most one upon taking the
absolute value of an exterior coordinate of a basis word. -/
theorem torusFirstStep_signedOutputFactor_norm_le_one {d t : ℕ}
    (f : Fin t → Fin (2 * d)) (U : Finset (Fin (2 * d)))
    (wick : ℂ) (hw : ‖wick‖ = 1) (sign : ℤˣ) :
    ‖(wick * (sign : ℂ)) * (Grassmann.monomialBasis d).coord U
      (ExteriorAlgebra.ιMulti ℂ t (fun j => Pi.single (f j) 1))‖ ≤ 1 := by
  have hf : (fun j => Pi.single (f j) (1 : ℂ)) =
      (Pi.basisFun ℂ (Fin (2 * d))) ∘ f := by
    funext j
    simp [Pi.basisFun_apply]
  rw [hf, norm_mul, norm_mul, hw, firstTree_unitSign_norm, one_mul, one_mul]
  exact (firstTreeExternalBasisWord_coord_norm f U).trans (by split <;> norm_num)

/-- The sum of the leg products over all output orderings depends only
on the output set. -/
theorem torusFirstStep_outputOrdering_sum_eq
    {I J O : Type*} [Fintype I] [Fintype J] [DecidableEq O] (U : Finset O)
    (q : J → O) (hq : Function.Injective q) (hU : Finset.univ.image q = U)
    (leg : I → O → ℝ≥0∞) :
    (∑ σ : I ≃ J, ∏ j, leg j (q (σ j))) =
      ∑ τ : I ≃ ↥U, ∏ j, leg j (τ j) := by
  let e : J ≃ ↥U := Equiv.ofBijective
    (fun j => ⟨q j, hU ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
    ⟨fun _ _ h => hq (congrArg Subtype.val h), by
      intro u
      have hu : u.val ∈ Finset.univ.image q := hU.symm ▸ u.property
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hu
      exact ⟨j, Subtype.ext hj⟩⟩
  exact Equiv.sum_comp (Equiv.equivCongr (Equiv.refl I) e)
    (fun τ : I ≃ ↥U => ∏ j, leg j (τ j))

/-- The sum over output sets containing the root and bijections onto
them is bounded by the sum of the contributions with one specified
slot pinned to that root. -/
theorem torusFirstStep_rootedOutputLeg_sum_le
    {I O : Type*} [Fintype I] [Fintype O] (root : O) (leg : I → O → ℝ≥0∞) :
    (∑ U : Finset O, if root ∈ U then
      (∑ τ : I ≃ ↥U, ∏ j, leg j (τ j)) else 0) ≤
      ∑ i, leg i root * ∏ j ∈ Finset.univ.erase i, ∑ o, leg j o := by
  let A := Σ U : Finset O, I ≃ ↥U
  let out : A → I → O := fun a j => (a.2 j).val
  have hout : Function.Injective out := by
    rintro ⟨U, f⟩ ⟨V, g⟩ h
    have image (a : A) : Finset.univ.image (out a) = a.1 := by
      ext o
      constructor
      · rintro ho
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ho
        exact (a.2 j).property
      · intro ho
        let j := a.2.symm ⟨o, ho⟩
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, congrArg Subtype.val
          (a.2.apply_symm_apply ⟨o, ho⟩)⟩
    have he : U = V := (image ⟨U, f⟩).symm.trans ((congrArg (Finset.image · Finset.univ) h).trans
      (image ⟨V, g⟩))
    subst V
    have hfg : f = g := Equiv.ext fun j => Subtype.ext (congrFun h j)
    subst g
    rfl
  let pinned (i : I) (j : I) (o : O) : ℝ≥0∞ :=
    if j = i ∧ o ≠ root then 0 else leg j o
  let weight (a : A) : ℝ≥0∞ := if root ∈ a.1 then ∏ j, leg j (out a j) else 0
  have hweight (a : A) : weight a ≤ ∑ i, ∏ j, pinned i j (out a j) := by
    by_cases hr : root ∈ a.1
    · let i := a.2.symm ⟨root, hr⟩
      have hi : out a i = root := congrArg Subtype.val (a.2.apply_symm_apply ⟨root, hr⟩)
      have he : (∏ j, pinned i j (out a j)) = ∏ j, leg j (out a j) := by
        apply Finset.prod_congr rfl
        intro j _
        by_cases h : j = i
        · subst j
          simp [pinned, hi]
        · simp [pinned, h]
      change (if root ∈ a.1 then ∏ j, leg j (out a j) else 0) ≤ _
      rw [ite_eq_left hr, ← he]
      exact Finset.single_le_sum (f := fun j => ∏ k, pinned j k (out a k))
        (fun _ _ => zero_le) (Finset.mem_univ i)
    · simp [weight, hr]
  have hpin (i : I) : (∑ f : I → O, ∏ j, pinned i j (f j)) =
      leg i root * ∏ j ∈ Finset.univ.erase i, ∑ o, leg j o := by
    rw [← Fintype.prod_sum, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · rw [Finset.sum_eq_single root]
      · simp [pinned]
      · intro o _ ho
        simp [pinned, ho]
      · simp
    · apply Finset.prod_congr rfl
      intro j hj
      simp [pinned, (Finset.mem_erase.mp hj).1]
  calc
    _ = ∑ a : A, weight a := by
      rw [Fintype.sum_sigma weight]
      apply Finset.sum_congr rfl
      intro U _
      by_cases h : root ∈ U <;> simp [h, out, weight]
    _ ≤ ∑ a : A, ∑ i, ∏ j, pinned i j (out a j) := Finset.sum_le_sum fun a _ => hweight a
    _ = ∑ i, ∑ a : A, ∏ j, pinned i j (out a j) := Finset.sum_comm
    _ ≤ ∑ i, ∑ f : I → O, ∏ j, pinned i j (f j) := by
      apply Finset.sum_le_sum
      intro i _
      let fweight (f : I → O) := ∏ j, pinned i j (f j)
      calc
        _ = ∑ f ∈ Finset.univ.image out, fweight f :=
          (Finset.sum_image hout.injOn).symm
        _ ≤ ∑ f : I → O, fweight f := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = _ := Finset.sum_congr rfl fun i _ => hpin i

end TiltedIsing.Impl.RG
