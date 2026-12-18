-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingAlternatingContraction
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingAlternatingContraction
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingContractCongr
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparationTranslate
import all TiltedIsing.Impl.Reference.GMT17PrintedTopWordSum
import TiltedIsing.Impl.Reference.GMT17PrintedSecondLocalTadpole
import Mathlib.Tactic

/-! # Alternating tests for the prepared fast unary branch -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private noncomputable def unaryFastTest {d : ℕ} (j : ℕ) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (m : ℕ)
    (R : PlaneField [⋀^Fin (2 * (d + 1))]→ₗ[ℂ] ℂ) :
    PlaneField [⋀^Fin (2 * (m + 1))]→ₗ[ℂ] ℂ :=
  printedFastAlternatingChildResponse j z hz (degree := fun _ : Fin 1 => m) R 0 (fun _ => 0)

private theorem unaryFastTest_apply {d : ℕ} (j : ℕ) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (m : ℕ)
    (R : PlaneField [⋀^Fin (2 * (d + 1))]→ₗ[ℂ] ℂ) (V : Fin (2 * (m + 1)) → PlaneField) :
    unaryFastTest j z hz m R V =
      fastResponseMap j z (fun _ : Fin 1 => m) R.toMultilinearMap (fun b => V b.2) := by
  rw [unaryFastTest, printedFastAlternatingChildResponse_apply]
  congr 1
  funext b
  obtain ⟨i, k⟩ := b
  have hi : i = 0 := Fin.eq_zero i
  subst i
  rfl

private theorem unaryFastTest_zero_of_le {d m : ℕ} (hm : m ≤ d) (j : ℕ) (z : ℝ)
    (hz : ‖(z : ℂ)‖ < 1) (R : PlaneField [⋀^Fin (2 * (d + 1))]→ₗ[ℂ] ℂ)
    (V : Fin (2 * (m + 1)) → PlaneField) :
    unaryFastTest j z hz m R V = 0 := by
  rw [unaryFastTest_apply, fastResponseMap_eq_ordered]
  suffices h : ∑ e : Fin (2 * (d + 1)) ↪ PlaneSlot (fun _ : Fin 1 => m),
      printedContractSelection (dressedLine j z) e R.toMultilinearMap (fun b => V b.2) = 0 by
    rw [h, mul_zero]
  apply Finset.sum_eq_zero
  intro e _
  let D : PlaneWickDatum 1 d := ⟨fun _ => m, e, fun _ => 0⟩
  have h := selection_fast_length e
  change (planeInternalSlots D).length + 2 * (d + 1) =
    2 * (∑ _i : Fin 1, (m + 1)) at h
  rw [Fin.sum_univ_one] at h
  have hD : (planeInternalSlots D).isEmpty = true := List.isEmpty_iff_length_eq_zero.mpr (by omega)
  rw [printedContractSelection_apply]
  exact if_pos hD

private theorem unaryFastTest_zero_of_onsite {d m : ℕ} (j : ℕ) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (R : PlaneField [⋀^Fin (2 * (d + 1))]→ₗ[ℂ] ℂ)
    (x : Position) (γ : Fin (2 * (m + 1)) → Fin 4) :
    unaryFastTest j z hz m R (fun i => planeFieldAt (x, γ i)) = 0 := by
  rw [unaryFastTest_apply, fastResponseMap_eq_ordered]
  suffices h : ∑ e : Fin (2 * (d + 1)) ↪ PlaneSlot (fun _ : Fin 1 => m),
      printedContractSelection (dressedLine j z) e R.toMultilinearMap
        (fun b => planeFieldAt (x, γ b.2)) = 0 by
    rw [h, mul_zero]
  apply Finset.sum_eq_zero
  intro e _
  let D : PlaneWickDatum 1 d := ⟨fun _ => m, e, fun _ => 0⟩
  rw [printedContractSelection_apply]
  change (if (planeInternalSlots D).isEmpty then 0 else _) = 0
  split
  · rfl
  · rename_i hf
    have hne : planeInternalSlots D ≠ [] := fun he => hf (by simp [he])
    rw [sameSite_connectedPfaffian_eq_zero j hz Sigma.fst (planeInternalSlots D)
      hne x (fun b => γ b.2), mul_zero, zero_mul]

private theorem unaryFastTest_remainder {d : ℕ} (j : ℕ) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (m : ℕ)
    (R : PlaneField [⋀^Fin (2 * (d + 1))]→ₗ[ℂ] ℂ) :
    remainderMultilinear m (unaryFastTest j z hz m R).toMultilinearMap =
      (unaryFastTest j z hz m R).toMultilinearMap := by
  apply Module.Basis.ext_multilinear (fun _ => Finsupp.basisSingleOne)
  intro u
  change remainderMultilinear m (unaryFastTest j z hz m R).toMultilinearMap (fun i => planeFieldAt (u i)) =
    unaryFastTest j z hz m R (fun i => planeFieldAt (u i))
  rw [remainderMultilinear_at]
  rcases m with _ | _ | m
  · simp only [AlternatingMap.coe_multilinearMap, unaryFastTest_zero_of_le (Nat.zero_le d) j z hz R,
      mul_zero, Finset.sum_const_zero]
  · change (∑ k : Fin 2, secondRemainderTermWeight 1 u k * unaryFastTest j z hz 1 R
      (fun i => planeFieldAt (secondRemainderTermWord 1 u k i))) = _
    rw [Fin.sum_univ_two]
    change (1 : ℂ) * unaryFastTest j z hz 1 R (fun i => planeFieldAt (u i)) +
      (-1 : ℂ) * unaryFastTest j z hz 1 R (fun i => planeFieldAt ((u 0).1, (u i).2)) = _
    rw [unaryFastTest_zero_of_onsite j z hz R, mul_zero, add_zero, one_mul]
  · change (∑ _ : Fin 1, (1 : ℂ) * unaryFastTest j z hz (m + 2) R (fun i => planeFieldAt (u i))) = _
    rw [Fin.sum_univ_one, one_mul]

private theorem unaryFast_response_read {d : ℕ} (j : ℕ) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (P : TreeWords) (R : PlaneField [⋀^Fin (2 * (d + 1))]→ₗ[ℂ] ℂ) :
    (contractFastChildren j z (s := 0) (fun _ => P)).response d R.toMultilinearMap =
      P.read (fun u => unaryFastTest j z hz u.1 R u.2) := by
  classical
  rw [contractFastChildren_response_map]
  unfold wordTupleRead
  let e := Equiv.funUnique (Fin 1) (Fin P.length)
  let W (i : Fin P.length) := ((P.get i).2.weight) * unaryFastTest j z hz (P.get i).1 R (P.get i).2.field
  have h (v : Fin 1 → Fin P.length) :
      (∏ i : Fin 1, (P.get (v i)).2.weight) *
        fastResponseMap j z (fun i => (wordShape (P.get (v i))).1) R.toMultilinearMap
          (fun b => (wordShape (P.get (v b.1))).2 b.2) = W (v 0) := by
    let M (i : Fin 1) := P.get (v i)
    have hM : M = fun _ => P.get (v 0) :=
      funext fun i => congrArg (P.get ∘ v) (Fin.eq_zero i)
    change (∏ i, (M i).2.weight) * fastResponseMap j z
      (fun i => (M i).1) R.toMultilinearMap (fun b => (M b.1).2.field b.2) = W (v 0)
    rw [hM]
    simp only [Fin.prod_univ_one, W, unaryFastTest_apply]
  simp only [h]
  calc
    (∑ v : Fin 1 → Fin P.length, W (v 0)) = ∑ i, W i :=
      Fintype.sum_equiv e (fun v => W (v 0)) W (fun _ => rfl)
    _ = _ := (P.read_eq_sum_get (fun u => unaryFastTest j z hz u.1 R u.2)).symm

private theorem unaryFast_prepared_response_read {d : ℕ} (j : ℕ) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (P : TreeWords) (R : PlaneField [⋀^Fin (2 * (d + 1))]→ₗ[ℂ] ℂ) :
    (contractFastChildren j z (s := 0) (fun _ => P.flatMap (prepareWord z))).response
      d R.toMultilinearMap =
    P.read (fun u => rescaleEven z u.1 * unaryFastTest j z hz u.1 R u.2) := by
  rw [unaryFast_response_read j z hz]
  classical
  unfold TreeWords.read TreeWords.sumWords
  rw [list_sum_map_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro M _
  obtain ⟨m, M⟩ := M
  let T := (unaryFastTest j z hz m R).toMultilinearMap
  have h : ((prepareWord z ⟨m, M⟩).map (fun N =>
      N.2.weight * unaryFastTest j z hz N.1 R N.2.field)).sum =
      (prepareWord z ⟨m, M⟩).response m T := by
    unfold TreeWords.response
    congr 1
    apply List.map_congr_left
    intro N hN
    have he := prepareWord_mem_degree hN
    obtain ⟨l, N⟩ := N
    change l = m at he
    subst l
    simp only [dite_true, T, AlternatingMap.coe_multilinearMap]
  change ((prepareWord z ⟨m, M⟩).map (fun N =>
    N.2.weight * unaryFastTest j z hz N.1 R N.2.field)).sum =
    M.weight * (rescaleEven z m * T M.field)
  rw [h, prepareWord_response_eq_remainderMultilinear]
  change (rescaleEven z m * M.weight) * remainderMultilinear m
    (unaryFastTest j z hz m R).toMultilinearMap M.field = _
  rw [unaryFastTest_remainder]
  ring

/-- The fast unary branch of an actual prepared child sees only its
alternating responses. The localized bilinear has no positive fast
output, and the onsite quartic subtraction has zero fast contraction. -/
theorem printedPreparedUnaryFast_response_congr {P Q : TreeWords} (j : ℕ) (z : ℝ)
    (hz : ‖(z : ℂ)‖ < 1)
    (h : ∀ (m : ℕ) (T : PlaneField [⋀^Fin (2 * (m + 1))]→ₗ[ℂ] ℂ),
      P.response m T.toMultilinearMap = Q.response m T.toMultilinearMap)
    (d : ℕ) (R : PlaneField [⋀^Fin (2 * (d + 1))]→ₗ[ℂ] ℂ) :
    (contractFastChildren j z (s := 0) (fun _ => P.flatMap (prepareWord z))).response d R.toMultilinearMap =
      (contractFastChildren j z (s := 0) (fun _ => Q.flatMap (prepareWord z))).response d R.toMultilinearMap := by
  classical
  rw [unaryFast_prepared_response_read j z hz, unaryFast_prepared_response_read j z hz]
  let S := ((P ++ Q).map Sigma.fst).toFinset
  let T (m : ℕ) := rescaleEven z m • (unaryFastTest j z hz m R).toMultilinearMap
  have hP (M : WeightedWord) (hM : M ∈ P) : M.1 ∈ S := by
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨M, List.mem_append_left _ hM, rfl⟩)
  have hQ (M : WeightedWord) (hM : M ∈ Q) : M.1 ∈ S := by
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨M, List.mem_append_right _ hM, rfl⟩)
  change P.read (fun u => T u.1 u.2) = Q.read (fun u => T u.1 u.2)
  rw [read_eq_sum_response P S hP T, read_eq_sum_response Q S hQ T]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hT (A : TreeWords) : A.response m (T m) =
      rescaleEven z m * A.response m (unaryFastTest j z hz m R).toMultilinearMap := by
    unfold TreeWords.response
    rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro M _
    by_cases hm : M.1 = m <;> simp [T, hm, mul_left_comm]
  rw [hT, hT, h]

end TiltedIsing.Impl.Reference.GMT17Printed
