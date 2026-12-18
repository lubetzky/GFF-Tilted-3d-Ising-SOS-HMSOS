-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairWords
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBarePrintedAnchor
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondUnaryFastResponse
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBarePrintedAnchor
import TiltedIsing.Impl.Reference.GMT17PrintedTopWordSum
import Mathlib.Tactic

/-! # Ordered printed selection of a top pair followed by an inner pair -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

private theorem secondUnaryFastResponse_alternates (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (m d : ℕ) (γ : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum)
    (W : Fin (2 * (m + 1)) → PlaneField) (σ : Equiv.Perm (Fin (2 * (m + 1)))) :
    secondUnaryFastResponse z m γ k (W ∘ σ) =
      (Equiv.Perm.sign σ : ℂ) * secondUnaryFastResponse z m γ k W := by
  let D : Fin 1 → ℕ := fun _ => m
  let F (b : PlaneSlot D) := W b.2
  have hC : ∀ u v, dressedLine 1 z u v = -dressedLine 1 z v u :=
    planeCovariance_skew_of_norm_lt_one 1 hz
  have h := secondParentMultilinear_permute (dressedLine 1 z) hC F (fun _ => σ) γ k
  simp only [secondParentMultilinear_apply] at h
  rw [secondUnaryFastResponse_apply, secondUnaryFastResponse_apply]
  rw [Fin.prod_univ_one] at h
  exact h

private theorem contour_filter_symbol_eq_rescale_mul_response
    (z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (P : TreeWords) (d m : ℕ)
    (γ : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    (contractFastChildren 1 z
      (fun _ : Fin 1 => (P.filter (fun N => N.1 == m)).flatMap (prepareWord z))).symbol d γ k =
      rescaleEven z m * P.response m (secondUnaryFastResponse z m γ k) := by
  classical
  rw [secondUnaryFast_symbol_eq_unprojected z hz]
  unfold TreeWords.response
  induction P with
  | nil => simp
  | cons M P ih =>
    by_cases h : M.1 = m
    · obtain ⟨n, M⟩ := M
      change n = m at h
      subst n
      have hm : ((⟨m, M⟩ : WeightedWord).1 == m) = true := beq_self_eq_true m
      rw [List.filter_cons_of_pos (p := fun N : WeightedWord => N.1 == m) hm, List.map_cons,
        List.sum_cons, List.map_cons, List.sum_cons, ih]
      simp only [Sigma.fst, Sigma.snd, dite_eq_left rfl]
      exact (congrArg (· + _) (mul_assoc _ _ _)).trans (mul_add _ _ _).symm
    · rw [List.filter_cons_of_neg (by simpa only [beq_iff_eq] using h), List.map_cons,
        List.sum_cons, dite_eq_right h, zero_add, ih]

/-- The mixed part of the printed two-pair sector is the signed top
one-pair selection with the next fast response on the same retained
physical sites. The top retained factorial and shell-one incoming divisor
refer to the intermediate degree. The quartic subtraction vanishes in
the subsequent fast test, as in `secondUnaryFast_symbol_eq_unprojected`. -/
theorem preparedInheritedContour_mixedTwoPair_symbol
    (a z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (e : BareEndpoint) (d : ℕ)
    (γ : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    let P := contractFastChildren 0 0 (fun _ : Fin 1 => e.words a 0)
    let m := d + 1
    (contractFastChildren 1 z
      (fun _ : Fin 1 => (P.filter (fun N => N.1 == m)).flatMap (prepareWord z))).symbol d γ k =
      (rescaleEven z m * e.activity a * printedPreparedFibreFactor (2 * (m + 1))) *
        ∑ R : Fin (2 * (m + 1)) ↪ PlaneSlot (fun _ : Fin 1 => e.degree),
          printedPreparedBareUnaryFastWeight e m R *
            secondUnaryFastResponse z m γ k (fun i => bareFieldAt (e.sites (R i).2)) := by
  intro P m
  rw [contour_filter_symbol_eq_rescale_mul_response z hz]
  let M : WeightedWord := ⟨e.degree, ⟨e.activity a, fun i => bareFieldAt (e.sites i)⟩⟩
  let F := secondUnaryFastResponse z m γ k
  have hP : P = contractFastWords 0 0 (fun _ : Fin 1 => M) := by
    change contractFastChildren 0 0 (fun _ : Fin 1 => e.words a 0) = _
    simpa only [BareEndpoint.words, M, zero_add] using
      (contractFastChildren_singletons 0 0 (fun _ : Fin 1 => M))
  have h := contractFastWords_sum_response (fun _ : Fin 1 => M) m F
    (secondUnaryFastResponse_alternates z hz m d γ k)
  rw [hP, h]
  have hProd : (∏ _ : Fin 1, M.2.weight) = M.2.weight := Fin.prod_univ_one _
  simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_mul, hProd,
    printedPreparedFibreFactor]
  rw [show rescaleEven z m * (((2 * (m + 1)).factorial : ℂ)⁻¹ * M.2.weight *
      ∑ R, topResponseSelection (fun b : PlaneSlot (fun _ : Fin 1 => e.degree) =>
        bareFieldAt (e.sites b.2)) R F) =
    (rescaleEven z m * e.activity a * ((2 * (m + 1)).factorial : ℂ)⁻¹) *
      ∑ R, topResponseSelection (fun b : PlaneSlot (fun _ : Fin 1 => e.degree) =>
        bareFieldAt (e.sites b.2)) R F by dsimp only [M]; ring]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun R _ => ?_)
  let D : PlaneWickDatum 1 m := ⟨fun _ => e.degree, R, fun _ => (0, 0)⟩
  let fast := planeInternalSlots D
  let site (i : PlaneSlot (fun _ : Fin 1 => e.degree)) := e.sites i.2
  change (if fast.isEmpty then 0 else planeExternalSign D *
      planeGroupedConnectedPfaffian (dressedLine 0 0) Sigma.fst fast (bareFieldAt ∘ site) *
        F (bareFieldAt ∘ site ∘ R)) =
    (if fast.isEmpty then 0 else planeExternalSign D *
      planePfaffian (fun i j => planeTopPhysicalLine (site i - site j)) fast.length fast) *
        F (bareFieldAt ∘ site ∘ R)
  rw [bareUnary_groupedPfaffian_eq]
  split_ifs <;> first | rfl | exact (zero_mul _).symm

end TiltedIsing.Impl.Reference.GMT17Printed
