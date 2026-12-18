-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondMixedParentTest
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondRepinnedPermutation
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondTopRepin
import Mathlib.Tactic

/-! # Signed averages in the joint parent sum -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private def secondRootedChildPerm {m : ℕ} (σ : Equiv.Perm (Fin (2 * (m + 1)))) :
    Equiv.Perm (RootedTopWord m) where
  toFun u := rootedParentInput (u.val ∘ σ)
  invFun u := rootedParentInput (u.val ∘ σ.symm)
  left_inv u := by
    change rootedParentInput ((rootedParentInput (u.val ∘ σ)).val ∘ σ.symm) = u
    rw [rootedParentInput_perm_repinned, show (u.val ∘ σ) ∘ σ.symm = u.val from
      funext fun i => congrArg u.val (σ.apply_symm_apply i), rootedParentInput_idem]
  right_inv u := by
    change rootedParentInput ((rootedParentInput (u.val ∘ σ.symm)).val ∘ σ) = u
    rw [rootedParentInput_perm_repinned, show (u.val ∘ σ.symm) ∘ σ = u.val from
      funext fun i => congrArg u.val (σ.symm_apply_apply i), rootedParentInput_idem]

/-- Antisymmetrize one child's point coefficients after rooting the
permuted word. The quadratic row already uses the native stencil. -/
noncomputable def secondSignedChildAverage (K : PlaneKernel) : PlaneKernel := fun m v =>
  if m = 0 then K m v else
    ((2 * (m + 1)).factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin (2 * (m + 1))),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * K m (rootedParentInput (d := m) (v ∘ σ)).val

private def secondParentDegreeSplit (n d : ℕ) :
    (Σ degree : Fin (n + 1) → ℕ,
      (∀ i, RootedTopWord (degree i)) ×
        ((Fin n → Position) × (Fin (2 * (d + 1)) ↪ PlaneSlot degree))) ≃
      SecondParentRelativeDatum n d where
  toFun A := ⟨fun i => ⟨A.1 i, A.2.1 i⟩, A.2.2⟩
  invFun A := ⟨fun i => (A.1 i).1, (fun i => (A.1 i).2), A.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem secondParentFixedDegrees_tsum_eq_signedAverage {n d : ℕ}
    (K L : Fin (n + 1) → PlaneKernel) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (q : Probe 2 (2 * (d + 1))) (degree : Fin (n + 1) → ℕ)
    (hsK : Summable (secondMixedRelativeTest K z q))
    (hsL : Summable (secondMixedRelativeTest L z q))
    (hL : ∀ i (v : RootedTopWord (degree i)),
      L i (degree i) v.val = secondSignedChildAverage (K i) (degree i) v.val) :
    (∑' A, secondMixedRelativeTest K z q (secondParentDegreeSplit n d ⟨degree, A⟩)) =
      ∑' A, secondMixedRelativeTest L z q (secondParentDegreeSplit n d ⟨degree, A⟩) := by
  classical
  let W := ∀ i, RootedTopWord (degree i)
  let T := (Fin n → Position) × (Fin (2 * (d + 1)) ↪ PlaneSlot degree)
  let F (K' : Fin (n + 1) → PlaneKernel) (u : W) :=
    (∏ i, K' i (degree i) (u i).val) * secondPhasedRelativeTupleTest z q (fun i => (u i).val)
  let J (K' : Fin (n + 1) → PlaneKernel) (A : W × T) :=
    secondMixedRelativeTest K' z q (secondParentDegreeSplit n d ⟨degree, A⟩)
  have hj (K' : Fin (n + 1) → PlaneKernel) (h : Summable (secondMixedRelativeTest K' z q)) :
      Summable (J K') := ((secondParentDegreeSplit n d).summable_iff.mpr h).sigma_factor degree
  have hslice (K' : Fin (n + 1) → PlaneKernel) (h : Summable (J K')) (u : W) :
      HasSum (fun A : T => J K' (u, A)) (((n + 1).factorial : ℂ)⁻¹ * F K' u) := by
    have hU := h.prod_factor u
    convert hU.hasSum using 1
    rw [hU.tsum_prod' (fun t => hU.prod_factor t)]
    let A : ℂ := ((n + 1).factorial : ℂ)⁻¹
    let C : ℂ := ∏ i, K' i (degree i) (u i).val
    let g (t : Fin n → Position) (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree) :=
      torusPairing q (secondPhasedParentSymbol z
        (secondParentPlacedLegs (fun b => (u b.1).val b.2) t) e q.color)
    change A * (C * (∑' t, ∑ e, g t e)) = ∑' t, ∑' e, (A * C) * g t e
    simp only [tsum_fintype, ← Finset.mul_sum, ← tsum_mul_left, mul_assoc]
  have htsum (K' : Fin (n + 1) → PlaneKernel) (h : Summable (J K')) :
      (∑' A, J K' A) = ((n + 1).factorial : ℂ)⁻¹ * ∑' u, F K' u := by
    rw [h.tsum_prod' (fun u => (hslice K' h u).summable)]
    simp_rw [fun u => (hslice K' h u).tsum_eq, tsum_mul_left]
  have hf : Summable (F K) := by
    let B : ℂ := ((n + 1).factorial : ℂ)
    have hB : B ≠ 0 := by
      dsimp only [B]
      exact_mod_cast Nat.factorial_ne_zero (n + 1)
    have h := (hj K hsK).prod
    refine (h.mul_left B).congr fun u => ?_
    change B * (∑' t : T, J K (u, t)) = F K u
    rw [(hslice K (hj K hsK) u).tsum_eq, ← mul_assoc, mul_inv_cancel₀ hB, one_mul]
  let Perms := ∀ i, Equiv.Perm (Fin (2 * (degree i + 1)))
  let p (σ : Perms) (i : Fin (n + 1)) := if degree i = 0 then 1 else σ i
  let R (σ : Perms) : Equiv.Perm W := Equiv.piCongrRight (fun i => secondRootedChildPerm (p σ i))
  let B : ℂ := ∏ i, ((2 * (degree i + 1)).factorial : ℂ)⁻¹
  have hcard : B * (Fintype.card Perms : ℂ) = 1 := by
    rw [Fintype.card_pi, Nat.cast_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by
      rw [Fintype.card_perm, Fintype.card_fin, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero _)]
  have hrow (i : Fin (n + 1)) (u : W) :
      L i (degree i) (u i).val = ((2 * (degree i + 1)).factorial : ℂ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin (2 * (degree i + 1))),
          ((Equiv.Perm.sign (if degree i = 0 then 1 else σ) : ℤ) : ℂ) *
            K i (degree i) (secondRootedChildPerm (if degree i = 0 then 1 else σ) (u i)).val := by
    rw [hL, secondSignedChildAverage]
    by_cases hi : degree i = 0
    · simp only [ite_eq_left hi, Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul]
      have h₀ : secondRootedChildPerm (1 : Equiv.Perm (Fin (2 * (degree i + 1)))) (u i) = u i :=
        rootedParentInput_idem _
      have hfac : ((2 * (degree i + 1)).factorial : ℂ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero (2 * (degree i + 1))
      simp only [h₀, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hfac,
        one_mul]
    · rw [ite_eq_right hi]
      simp only [ite_eq_right hi]
      rfl
  have hterm (u : W) : F L u = B * ∑ σ : Perms, F K (R σ u) := by
    unfold F
    simp only [hrow, Finset.prod_mul_distrib, Fintype.prod_sum, mul_assoc, Finset.sum_mul]
    apply congrArg (B * ·)
    apply Finset.sum_congr rfl
    intro σ _
    have h := secondPhasedRelativeTupleTest_repinned_permute z hz q (fun i => (u i).val) (p σ)
    change secondPhasedRelativeTupleTest z q (fun i => (R σ u i).val) = _ at h
    rw [h]
    show (∏ i, ((Equiv.Perm.sign (p σ i) : ℤ) : ℂ)) *
      ((∏ i, K i (degree i) (R σ u i).val) * secondPhasedRelativeTupleTest z q (fun i => (u i).val)) = _
    ac_rfl
  have hsum :
      (∑' u, F L u) = B * ∑ σ : Perms, ∑' u, F K (R σ u) := by
    rw [tsum_congr hterm, tsum_mul_left]
    apply congrArg (B * ·)
    exact Summable.tsum_finsetSum (fun σ _ => (R σ).summable_iff.mpr hf)
  rw [show (∑' A, J K A) = _ from htsum K (hj K hsK),
      show (∑' A, J L A) = _ from htsum L (hj L hsL), hsum]
  simp_rw [fun σ => (R σ).tsum_eq (F K), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_assoc B, hcard, one_mul]

/-- Positive-degree child coefficients may be antisymmetrized inside the
joint translated parent. Absolute summability is used in the original
and replacement parent sums, at the fixed insertion count. -/
theorem secondMixedRelativeTest_tsum_eq_of_signedAverage {n d : ℕ}
    (K L : Fin (n + 1) → PlaneKernel) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (q : Probe 2 (2 * (d + 1)))
    (hsK : Summable (secondMixedRelativeTest K z q))
    (hsL : Summable (secondMixedRelativeTest L z q))
    (hL : ∀ i m (v : RootedTopWord m),
      L i m v.val = secondSignedChildAverage (K i) m v.val) :
    (∑' A, secondMixedRelativeTest K z q A) = ∑' A, secondMixedRelativeTest L z q A := by
  let E := secondParentDegreeSplit n d
  rw [← E.tsum_eq (secondMixedRelativeTest K z q), ← E.tsum_eq (secondMixedRelativeTest L z q)]
  have hK := E.summable_iff.mpr hsK
  have hL' := E.summable_iff.mpr hsL
  change (∑' A, (secondMixedRelativeTest K z q ∘ E) A) =
    ∑' A, (secondMixedRelativeTest L z q ∘ E) A
  rw [hK.tsum_sigma, hL'.tsum_sigma]
  exact tsum_congr fun degree =>
    secondParentFixedDegrees_tsum_eq_signedAverage K L z hz q degree hsK hsL (fun i => hL i _)

end TiltedIsing.Impl.Reference.GMT17Printed
