-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBranchChildReflection
import all TiltedIsing.Impl.Reference.GMT17PrintedPrescribedIntegratedParentTest
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparedChildTranslation
import all TiltedIsing.Impl.Reference.GMT17PrintedTopCarrySum
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingContractCongr
import TiltedIsing.Impl.Reference.GMT17PrintedSecondParentResponse
import Mathlib.Tactic

/-! # The translated child inside the signed positive-shell parent -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native MeasureTheory

private theorem branchPairing_sum {ι : Type*} [Fintype ι] {J n : ℕ}
    (q : Probe J (n + 1)) (F : ι → (Fin (n + 1) → Momentum) → ℂ)
    (hF : ∀ i, Continuous (F i)) :
    torusPairing q (fun k => ∑ i, F i k) = ∑ i, torusPairing q (F i) := by
  classical
  let f (i : ι) (p : FreeMomenta n) :=
    F i (torusConservingMomenta q.color p) * ∏ j, (q.packet j).density (torusConservingMomenta q.color p j)
  let B : ℂ := (((2 * Real.pi : ℝ) : ℂ) ^ (2 * n))⁻¹
  change B * (∫ p : FreeMomenta n, _) = ∑ i, B * ∫ p, f i p
  rw [← Finset.mul_sum, ← integral_finsetSum _ (fun i _ => integrable_torusTest_of_continuous q (hF i))]
  exact congrArg (B * ·) (integral_congr_ae (Filter.Eventually.of_forall fun p => Finset.sum_mul _ _ _))

private noncomputable def branchPointTest {J s d : ℕ} {degree : Fin (s + 2) → ℕ}
    (z : ℝ) (r : Fin (s + 2)) (v : {b : PlaneSlot degree // b.1 ≠ r} → Leg)
    (q : Probe (J + 1) (2 * (d + 1))) :
    (Fin (2 * (degree r + 1)) → Leg) → ℂ :=
  printedPositiveParentPointChildTest J z r (fun b => if h : b.1 ≠ r then v ⟨b, h⟩ else 0) q

private theorem branchPointTest_response {J s d : ℕ} {degree : Fin (s + 2) → ℕ}
    (z : ℝ) (r : Fin (s + 2)) (v : {b : PlaneSlot degree // b.1 ≠ r} → Leg)
    (q : Probe (J + 1) (2 * (d + 1))) (W : Fin (2 * (degree r + 1)) → PlaneField) :
    secondChildTranslationMultilinear (degree r) (branchPointTest z r v q) 0 W =
      torusPairing q (fun k => secondParentChildResponse (dressedLine J z) q.color k r
        (fun b => if h : b.1 ≠ r then planeFieldAt (v ⟨b, h⟩) else 0) W) := by
  classical
  let V (u : Fin (2 * (degree r + 1)) → Leg) (i : Fin (2 * (degree r + 1))) := planeFieldAt (u i)
  let R k := secondParentChildResponse (dressedLine J z) q.color k r
    (fun b => if h : b.1 ≠ r then planeFieldAt (v ⟨b, h⟩) else 0)
  have hpoint (u : Fin (2 * (degree r + 1)) → Leg) :
      secondChildTranslationMultilinear (degree r) (branchPointTest z r v q) 0 (V u) =
        torusPairing q (fun k => R k (V u)) := by
    rw [secondChildTranslationMultilinear_at]
    have hphase (a : Fin 4) : fermiPhase a 0 = 1 := by simp [fermiPhase, positionCharacter]
    simp only [translatedChildTerm, hphase, Finset.prod_const_one, one_mul]
    have ht : translateResolvedWord u 0 = u := by
      funext i
      simp [translateResolvedWord]
    rw [ht, branchPointTest, printedPositiveParentPointChildTest_eq_torusPairing]
    apply congrArg (torusPairing q)
    funext k
    simp only [R, secondParentChildResponse_apply, secondParentMultilinear_apply]
    apply congrArg (fun F : PlaneSlot degree → PlaneField =>
      ∑ e, parentOrderedSymbol (dressedLine J z) F e q.color k)
    funext b
    by_cases h : b.1 = r <;> simp [V, secondParentInsertPointChild, h]
  rw [fieldMultilinear_eq_sum_at]
  change (∑ u ∈ Fintype.piFinset (fun i => (W i).support), (∏ i, W i (u i)) *
    secondChildTranslationMultilinear (degree r) (branchPointTest z r v q) 0 (V u)) =
    torusPairing q (fun k => R k W)
  simp_rw [hpoint]
  let S := Fintype.piFinset fun i => (W i).support
  let f (u : S) (k : Fin (2 * (d + 1)) → Momentum) :=
    (∏ i, W i (u.val i)) * R k (V u.val)
  have hF (u : S) : Continuous (f u) := by
    apply continuous_const.mul
    simp only [R, secondParentChildResponse_apply, secondParentMultilinear_apply]
    exact continuous_finsetSum _ fun _ _ => continuous_parentOrderedSymbol _ _ _ _
  have hsum : (fun k => R k W) = fun k => ∑ u : S, f u k := by
    funext k
    rw [fieldMultilinear_eq_sum_at (R k) W]
    exact (Finset.sum_coe_sort S _).symm
  calc
    _ = ∑ u : S, torusPairing q (f u) := by
      refine Eq.trans ?_ (Finset.sum_coe_sort S (fun u =>
        torusPairing q (fun k => (∏ i, W i (u i)) * R k (V u)))).symm
      exact Finset.sum_congr rfl fun _ _ => (positiveParent_torusPairing_const_mul q _ _).symm
    _ = _ := (branchPairing_sum q f hF).symm.trans (congrArg (torusPairing q) hsum.symm)

/-- A fixed-valence signed parent evaluates a translated and prepared
child by an alternating test of its original words. The other fields
here are point fields. The common translation is summed before the
alternating test is used. -/
theorem printedPreparedBranch_pointFields_hasSum {J s d : ℕ} {degree : Fin (s + 2) → ℕ}
    (hJ : 1 ≤ J) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (hD : dressingDefined J z) (hZ : 1 + z ≠ 0)
    (r : Fin (s + 2)) (v : {b : PlaneSlot degree // b.1 ≠ r} → Leg)
    (q : Probe (J + 1) (2 * (d + 1))) :
    ∃ A : PlaneField [⋀^Fin (2 * (degree r + 1))]→ₗ[ℂ] ℂ,
      ∀ P : TreeWords,
        HasSum (fun x : Position =>
          torusPairing q (fun k =>
            (TreeWords.response ((P.map (translatePrintedWord x)).flatMap (prepareWord z)) (degree r)
              (secondParentChildResponse (dressedLine J z) q.color k r
                (fun b => if h : b.1 ≠ r then planeFieldAt (v ⟨b, h⟩) else 0)))))
          (rescaleEven z (degree r) * P.response (degree r) A.toMultilinearMap) := by
  classical
  let V (b : PlaneSlot degree) := if h : b.1 ≠ r then v ⟨b, h⟩ else 0
  obtain ⟨A, hA⟩ := printedPositiveParent_preparedChild_hasSum J hJ z hz hD hZ r V q
  refine ⟨A, fun P => (hA P).congr_fun fun x => ?_⟩
  let U := (P.map (translatePrintedWord x)).flatMap (prepareWord z)
  have heval (L : TreeWords) :
      TreeWords.response L (degree r) (secondChildTranslationMultilinear (degree r) (branchPointTest z r v q) 0) =
        torusPairing q (fun k => TreeWords.response L (degree r)
          (secondParentChildResponse (dressedLine J z) q.color k r
            (fun b => if h : b.1 ≠ r then planeFieldAt (v ⟨b, h⟩) else 0))) := by
    let R k := secondParentChildResponse (dressedLine J z) q.color k r
      (fun b => if h : b.1 ≠ r then planeFieldAt (v ⟨b, h⟩) else 0)
    have hc (W) : Continuous (fun t => R t W) := by
      simp only [R, secondParentChildResponse_apply, secondParentMultilinear_apply]
      exact continuous_finsetSum _ fun _ _ => continuous_parentOrderedSymbol _ _ _ _
    have hcontinuous (A : TreeWords) : Continuous (fun k => A.response (degree r) (R k)) := by
      unfold TreeWords.response
      induction A with
      | nil => exact continuous_const
      | cons N A ih' =>
        obtain ⟨p, N⟩ := N
        simp only [List.map_cons, List.sum_cons]
        apply Continuous.add _ ih'
        by_cases hp : p = degree r
        · subst p
          simp only [dite_true]
          exact continuous_const.mul (hc _)
        · simp only [dite_eq_right hp]
          exact continuous_const
    induction L with
    | nil => simp [TreeWords.response, torusPairing]
    | cons M L ih =>
      obtain ⟨m, M⟩ := M
      have hL := hcontinuous L
      simp only [TreeWords.response, List.map_cons, List.sum_cons] at ih ⊢
      by_cases hm : m = degree r
      · subst m
        simp only [dite_true]
        rw [ih]
        have hh := branchPointTest_response z r v q M.field
        exact
          calc
            M.weight * secondChildTranslationMultilinear (degree r) (branchPointTest z r v q) 0 M.field + _ =
                torusPairing q (fun k => M.weight * secondParentChildResponse (dressedLine J z)
                  q.color k r (fun b => if h : b.1 ≠ r then planeFieldAt (v ⟨b, h⟩) else 0) M.field) +
                  torusPairing q (fun k => TreeWords.response L (degree r)
                    (secondParentChildResponse (dressedLine J z) q.color k r
                      (fun b => if h : b.1 ≠ r then planeFieldAt (v ⟨b, h⟩) else 0))) := by
                  rw [positiveParent_torusPairing_const_mul, hh]
                  rfl
            _ = _ := (torusPairing_add_of_continuous q (continuous_const.mul (hc _)) hL).symm
      · simpa only [dite_eq_right hm, zero_add] using ih
  exact (heval U).symm

private theorem branchChildResponse_expand_rest {J s d : ℕ} {degree : Fin (s + 2) → ℕ}
    (z : ℝ) (r : Fin (s + 2)) (V : {b : PlaneSlot degree // b.1 ≠ r} → PlaneField)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum)
    (W : Fin (2 * (degree r + 1)) → PlaneField) :
    secondParentChildResponse (dressedLine J z) c k r
        (fun b => if h : b.1 ≠ r then V ⟨b, h⟩ else 0) W =
      ∑ v ∈ Fintype.piFinset (fun b => (V b).support),
        (∏ b, V b (v b)) * secondParentChildResponse (dressedLine J z) c k r
          (fun b => if h : b.1 ≠ r then planeFieldAt (v ⟨b, h⟩) else 0) W := by
  classical
  let B (b : PlaneSlot degree) := if h : b.1 = r then W (h ▸ b.2) else 0
  let T := (secondParentMultilinear (dressedLine J z) c k).domDomRestrict
    (fun b : PlaneSlot degree => b.1 ≠ r) (fun b => B b.val)
  have he (U : {b : PlaneSlot degree // b.1 ≠ r} → PlaneField) :
      secondParentChildResponse (dressedLine J z) c k r
        (fun b => if h : b.1 ≠ r then U ⟨b, h⟩ else 0) W = T U := by
    rw [secondParentChildResponse_apply]
    simp only [T, MultilinearMap.domDomRestrict_apply]
    congr 1
    funext b
    by_cases h : b.1 = r <;> simp [B, h]
  rw [he V]
  have hV (b : {b : PlaneSlot degree // b.1 ≠ r}) :
      V b = ∑ l ∈ (V b).support, V b l • planeFieldAt l := by
    simpa only [Finsupp.sum, planeFieldAt, Finsupp.smul_single, smul_eq_mul, mul_one] using
      (Finsupp.sum_single (V b)).symm
  calc
    T V = T (fun b => ∑ l ∈ (V b).support, V b l • planeFieldAt l) := congrArg T (funext hV)
    _ = _ := by
      rw [T.map_sum_finset]
      simp only [T.map_smul_univ, smul_eq_mul]
      exact Finset.sum_congr rfl (fun u _ => congrArg (_ * ·) (he _).symm)

private theorem branch_response_sum {ι : Type*} {m : ℕ} (S : Finset ι) (c : ι → ℂ)
    (T : ι → MultilinearMap ℂ (fun _ : Fin (2 * (m + 1)) => PlaneField) ℂ) (P : TreeWords) :
    P.response m ((∑ i ∈ S, c i • T i : MultilinearMap ℂ (fun _ : Fin (2 * (m + 1)) => PlaneField) ℂ)) = ∑ i ∈ S, c i * P.response m (T i) := by
  classical
  induction P with
  | nil => simp [TreeWords.response]
  | cons M P ih =>
    obtain ⟨k, M⟩ := M
    simp only [TreeWords.response, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    by_cases h : k = m
    · subst k
      simp only [dite_true, _root_.sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    · simp [h]

/-- Test one child's polynomial with all remaining parent fields held
fixed, before summing that child's translation. -/
@[expose] noncomputable def printedPreparedBranch_childTest {J s d : ℕ} {degree : Fin (s + 2) → ℕ}
    (z : ℝ) (r : Fin (s + 2)) (V : {b : PlaneSlot degree // b.1 ≠ r} → PlaneField)
    (q : Probe (J + 1) (2 * (d + 1))) (P : TreeWords) : ℂ :=
  torusPairing q (fun k => P.response (degree r)
    (secondParentChildResponse (dressedLine J z) q.color k r
      (fun b => if h : b.1 ≠ r then V ⟨b, h⟩ else 0)))

private theorem branchChildResponse_continuous {J s d : ℕ} {degree : Fin (s + 2) → ℕ}
    (z : ℝ) (r : Fin (s + 2)) (V : {b : PlaneSlot degree // b.1 ≠ r} → PlaneField)
    (q : Probe (J + 1) (2 * (d + 1))) (P : TreeWords) :
    Continuous (fun k => P.response (degree r)
      (secondParentChildResponse (dressedLine J z) q.color k r
        (fun b => if h : b.1 ≠ r then V ⟨b, h⟩ else 0))) := by
  unfold TreeWords.response
  induction P with
  | nil => exact continuous_const
  | cons M L ih =>
    obtain ⟨m, M⟩ := M
    simp only [List.map_cons, List.sum_cons]
    apply Continuous.add _ ih
    by_cases hm : m = degree r
    · subst m
      simp only [dite_true, secondParentChildResponse_apply, secondParentMultilinear_apply]
      exact continuous_const.mul (continuous_finsetSum _ fun _ _ => continuous_parentOrderedSymbol _ _ _ _)
    · simp only [dite_eq_right hm]
      exact continuous_const

private theorem branchPairing_finset_mul {ι : Type*} {J n : ℕ}
    (q : Probe J (n + 1)) (S : Finset ι) (w : ι → ℂ)
    (F : ι → (Fin (n + 1) → Momentum) → ℂ) (hF : ∀ i ∈ S, Continuous (F i)) :
    torusPairing q (fun k => ∑ i ∈ S, w i * F i k) = ∑ i ∈ S, w i * torusPairing q (F i) := by
  classical
  let f (i : S) (k : Fin (n + 1) → Momentum) := w i.val * F i.val k
  have hp (k : Fin (n + 1) → Momentum) :
      (∑ i ∈ S, w i * F i k) = ∑ i : S, f i k :=
    (Finset.sum_coe_sort S (fun i => w i * F i k)).symm
  calc
    _ = torusPairing q (fun k => ∑ i : S, f i k) := congrArg (torusPairing q) (funext hp)
    _ = ∑ i : S, torusPairing q (f i) :=
      branchPairing_sum q f (fun i => continuous_const.mul (hF i.val i.property))
    _ = ∑ i ∈ S, torusPairing q (fun k => w i * F i k) :=
      Finset.sum_coe_sort S (fun i => torusPairing q (fun k => w i * F i k))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [torusPairing, mul_assoc, integral_const_mul]
      ring

private theorem branchChildTest_expand_rest {J s d : ℕ} {degree : Fin (s + 2) → ℕ}
    (z : ℝ) (r : Fin (s + 2)) (V : {b : PlaneSlot degree // b.1 ≠ r} → PlaneField)
    (q : Probe (J + 1) (2 * (d + 1))) (P : TreeWords) :
    printedPreparedBranch_childTest z r V q P =
      ∑ v ∈ Fintype.piFinset (fun b => (V b).support),
        (∏ b, V b (v b)) * printedPreparedBranch_childTest z r (fun b => planeFieldAt (v b)) q P := by
  classical
  let I := {b : PlaneSlot degree // b.1 ≠ r} → Leg
  let S : Finset I := Fintype.piFinset (fun b => (V b).support)
  let w (v : I) := ∏ b, V b (v b)
  let R (U : {b : PlaneSlot degree // b.1 ≠ r} → PlaneField) (k : Fin (2 * (d + 1)) → Momentum) :=
    secondParentChildResponse (dressedLine J z) q.color k r (fun b => if h : b.1 ≠ r then U ⟨b, h⟩ else 0)
  let R' (v : I) (k : Fin (2 * (d + 1)) → Momentum) := R (fun b => planeFieldAt (v b)) k
  have hl (k : Fin (2 * (d + 1)) → Momentum) : R V k = ∑ v ∈ S, w v • R' v k :=
    MultilinearMap.ext fun W => by
      simp only [_root_.sum_apply, smul_apply, smul_eq_mul]
      exact branchChildResponse_expand_rest z r V q.color k W
  have hP (k : Fin (2 * (d + 1)) → Momentum) :
      P.response (degree r) (R V k) = ∑ v ∈ S, w v * P.response (degree r) (R' v k) :=
    (congrArg (fun T : MultilinearMap ℂ (fun _ : Fin (2 * (degree r + 1)) => PlaneField) ℂ =>
      P.response (degree r) T) (hl k)).trans
      (branch_response_sum S w (fun v => R' v k) P)
  let F (v : I) (k : Fin (2 * (d + 1)) → Momentum) := P.response (degree r) (R' v k)
  change torusPairing q (fun k => P.response (degree r) (R V k)) =
    ∑ v ∈ S, w v * torusPairing q (F v)
  exact (congrArg (torusPairing q) (funext hP)).trans
    (branchPairing_finset_mul q S w F (fun v _ =>
      branchChildResponse_continuous z r (fun b => planeFieldAt (v b)) q P))

private theorem branch_alternatingResponse_sum {ι : Type*} {m : ℕ}
    (S : Finset ι) (c : ι → ℂ) (A : ι → (PlaneField [⋀^Fin (2 * (m + 1))]→ₗ[ℂ] ℂ))
    (P : TreeWords) :
    P.response m (∑ i ∈ S, c i • A i : PlaneField [⋀^Fin (2 * (m + 1))]→ₗ[ℂ] ℂ).toMultilinearMap =
      ∑ i ∈ S, c i * P.response m (A i).toMultilinearMap := by
  have he : (∑ i ∈ S, c i • A i : PlaneField [⋀^Fin (2 * (m + 1))]→ₗ[ℂ] ℂ).toMultilinearMap =
      ∑ i ∈ S, c i • (A i).toMultilinearMap := by
    ext W
    simp only [AlternatingMap.coe_multilinearMap, _root_.sum_apply, smul_apply]
  rw [he, branch_response_sum]

/-- The translated-child formula allows arbitrary finitely supported
grouped fields in all the other slots, including prepared differences. -/
theorem printedPreparedBranch_groupedFields_hasSum {J s d : ℕ} {degree : Fin (s + 2) → ℕ}
    (hJ : 1 ≤ J) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (hD : dressingDefined J z) (hZ : 1 + z ≠ 0)
    (r : Fin (s + 2)) (V : {b : PlaneSlot degree // b.1 ≠ r} → PlaneField)
    (q : Probe (J + 1) (2 * (d + 1))) :
    ∃ A : PlaneField [⋀^Fin (2 * (degree r + 1))]→ₗ[ℂ] ℂ,
      ∀ P : TreeWords,
        HasSum (fun x : Position =>
          printedPreparedBranch_childTest z r V q ((P.map (translatePrintedWord x)).flatMap (prepareWord z)))
          (rescaleEven z (degree r) * P.response (degree r) A.toMultilinearMap) := by
  classical
  let I := {b : PlaneSlot degree // b.1 ≠ r} → Leg
  let S : Finset I := Fintype.piFinset fun b => (V b).support
  let w (v : I) := ∏ b, V b (v b)
  choose A hA using fun v : I => printedPreparedBranch_pointFields_hasSum hJ z hz hD hZ r v q
  refine ⟨∑ v ∈ S, w v • A v, fun P => ?_⟩
  have hrhs : rescaleEven z (degree r) * P.response (degree r)
      (∑ v ∈ S, w v • A v : PlaneField [⋀^Fin (2 * (degree r + 1))]→ₗ[ℂ] ℂ).toMultilinearMap =
      ∑ v ∈ S, w v * (rescaleEven z (degree r) * P.response (degree r) (A v).toMultilinearMap) := by
    rw [branch_alternatingResponse_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [hrhs]
  have H (v : I) := (hA v P).mul_left (w v)
  refine (hasSum_sum (s := S) (fun v _ => H v)).congr_fun fun x => ?_
  exact branchChildTest_expand_rest z r V q _

end TiltedIsing.Impl.Reference.GMT17Printed
