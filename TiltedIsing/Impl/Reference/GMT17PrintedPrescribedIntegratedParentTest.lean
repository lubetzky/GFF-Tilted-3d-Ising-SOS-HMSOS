-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedMixedSlicedTest
public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedInheritedTopReflection
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTreeTranslation
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedPreparedResponse
import all TiltedIsing.Impl.Reference.GMT17PrintedPrescribedInheritedTopReflection
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondChildTranslationBound
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondBranchingChild
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondMixedTest
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondInheritedChildSum
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondParentPoint
import all TiltedIsing.Impl.Reference.GMT17PrintedPlacementRemainderSupport
import all TiltedIsing.Impl.Reference.GMT17NativePlaneRunningRatio
import Mathlib.Tactic

/-! # Alternating prepared-child tests at every positive shell -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native MeasureTheory

private theorem positiveParent_torusPairing_const_mul {J d : ℕ} (q : Probe J (2 * (d + 1)))
    (a : ℂ) (F : (Fin (2 * (d + 1)) → Momentum) → ℂ) :
    torusPairing q (fun k => a * F k) = a * torusPairing q F := by
  unfold torusPairing
  simp only [mul_assoc, integral_const_mul]
  ring

private theorem printedPositiveParentChildTranslation_norm_summable {s d : ℕ} {degree : Fin (s + 2) → ℕ}
    (J : ℕ) (z : ℝ) (hD : dressingDefined J z) (hZ : 1 + z ≠ 0)
    (U : PlaneSlot degree → Leg) (r : Fin (s + 2))
    (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    Summable (fun y : Position =>
      ‖parentOrderedSymbol (dressedLine J z)
        (fun b => planeFieldAt (secondParentTranslateChild U r y b)) e c k‖) := by
  classical
  let D : PlaneWickDatum (s + 2) d := ⟨degree, e, fun _ => (0, 0)⟩
  let fast := planeInternalSlots D
  let M := 4 * (s + 2)
  obtain ⟨C, _, hline⟩ := dressedFieldCovariance_anchor_bound_of_dressingDefined hD hZ M
  let R := ∑ b : PlaneSlot degree, ‖realPosition (U b).1‖
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let B := max 1 (C * (1 + R) ^ M * (1 + R) ^ M)
  let N := fast.length + 1
  let K : ℝ := (((s + 2 : ℕ) : ℝ) ^ M) * ((N : ℝ) ^ N * B ^ N)
  let V (y : Position) := secondParentTranslateChild U r y
  let Φ (y : Position) (b : PlaneSlot degree) := planeFieldAt (V y b)
  let X (y : Position) (i : Fin (s + 2)) : Position := if i = r then y else 0
  have hF (y : Position) (b : PlaneSlot degree) : FieldWithin (X y b.1) R (Φ y b) := by
    apply FieldWithin.at
    change dist (realPosition (X y b.1)) (realPosition ((U b).1 + X y b.1)) ≤ R
    rw [realPosition_add, add_comm (realPosition (U b).1), dist_eq_norm, sub_add_cancel_left, norm_neg]
    exact Finset.single_le_sum (f := fun a => ‖realPosition (U a).1‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ b)
  have hb (y : Position) (i j : PlaneSlot degree) :
      ‖planeFieldCovariance (dressedLine J z) (Φ y i) (Φ y j)‖ *
        (1 + dist (realPosition (X y i.1)) (realPosition (X y j.1))) ^ M ≤ B := by
    have h := hline (X y i.1) (X y j.1) (Φ y i) (Φ y j) R R hR hR (hF y i)
      (fun a ha => dist_comm (realPosition (X y j.1)) (realPosition a.1) ▸ hF y j a ha)
    simp only [Φ, fieldMass_planeFieldAt, one_mul] at h
    exact h.trans (le_max_right _ _)
  have hK (y : Position) :
      ‖planeGroupedConnectedPfaffian (dressedLine J z) Sigma.fst fast (Φ y)‖ *
        (∏ i, (1 + dist (realPosition (X y i)) (realPosition (X y 0))) ^ 4) ≤ K :=
    groupedPfaffian_bounded_valence_of_line_bounds (s := s + 1)
      (dressedLine J z) Sigma.fst fast (Φ y) (fun i => realPosition (X y i))
        4 N (by omega) (Nat.le_succ _) (B := B) (le_max_left _ _) (hb y)
  have hW (y : Position) :
      ‖parentOrderedSymbol (dressedLine J z) (Φ y) e c k‖ * (1 + ‖realPosition y‖) ^ 4 ≤ K :=
    (mul_le_mul
      (secondParentOrderedSymbol_le_pfaffian (dressedLine J z) (V y) e c k)
      (translation_weight_le_anchor_product r y) (by positivity) (norm_nonneg _)).trans (hK y)
  refine (summable_inverse_fourth.mul_left K).of_nonneg_of_le (fun _ => norm_nonneg _) fun y => ?_
  have h := (le_div_iff₀ (show 0 < (1 + ‖realPosition y‖) ^ 4 by positivity)).mpr (hW y)
  simpa only [div_eq_mul_inv] using h

/-- For one fixed branching parent, summing a single child's translation
against the conserving probe is absolutely convergent. The fixed-valence
decay estimate is applied to the signed parent, with all other positions
held fixed. -/
private theorem printedPositiveParentChildTranslation_test_summable {s d : ℕ} {degree : Fin (s + 2) → ℕ}
    (J : ℕ) (z : ℝ) (hD : dressingDefined J z) (hZ : 1 + z ≠ 0)
    (U : PlaneSlot degree → Leg) (r : Fin (s + 2))
    (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree) (q : Probe (J + 1) (2 * (d + 1))) :
    Summable (fun y : Position => torusPairing q
      (parentOrderedSymbol (dressedLine J z)
        (fun b => planeFieldAt (secondParentTranslateChild U r y b)) e q.color)) := by
  let V (y : Position) := secondParentTranslateChild U r y
  let F (y : Position) := parentOrderedSymbol (dressedLine J z) (fun b => planeFieldAt (V y b)) e q.color
  have hb : Summable (fun y : Position => ‖F y 0‖) :=
    printedPositiveParentChildTranslation_norm_summable J z hD hZ U r e q.color 0
  exact (torusPairing_hasSum_of_norm_bound q F
    (fun _ => continuous_parentOrderedSymbol _ _ _ _) hb
    (fun y k => (norm_parentOrderedSymbol_point_eq_at_zero _ (V y) e q.color k).le)).summable

/-- The conserving response of the signed branching parent, with the
chosen child still available for the preparation and translation sum. -/
noncomputable def printedPositiveParentPointChildTest {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (J : ℕ) (z : ℝ) (r : Fin (s + 1)) (v : PlaneSlot degree → Leg)
    (q : Probe (J + 1) (2 * (d + 1))) (u : Fin (2 * (degree r + 1)) → Leg) : ℂ :=
  ∑ e, torusPairing q (parentOrderedSymbol (dressedLine J z)
    (fun b => planeFieldAt (secondParentInsertPointChild r v u b)) e q.color)

private theorem printedPositiveParentPointChildTest_eq_torusPairing {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (J : ℕ) (z : ℝ) (r : Fin (s + 1)) (v : PlaneSlot degree → Leg)
    (q : Probe (J + 1) (2 * (d + 1))) (u : Fin (2 * (degree r + 1)) → Leg) :
    printedPositiveParentPointChildTest J z r v q u = torusPairing q (fun k =>
      ∑ e, parentOrderedSymbol (dressedLine J z)
        (fun b => planeFieldAt (secondParentInsertPointChild r v u b)) e q.color k) := by
  classical
  let U := secondParentInsertPointChild r v u
  let F (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree) :=
    parentOrderedSymbol (dressedLine J z) (fun b => planeFieldAt (U b)) e q.color
  have h := (torusPairing_hasSum_of_norm_bound q F
    (fun e => continuous_parentOrderedSymbol _ _ e _)
    ((hasSum_fintype (fun e => ‖F e 0‖)).summable)
    (fun e k => (norm_parentOrderedSymbol_point_eq_at_zero _ U e _ k).le)).tsum_eq
  rw [tsum_fintype] at h
  change (∑ e, torusPairing q (F e)) = torusPairing q (fun k => ∑ e, F e k)
  exact h.trans (congrArg (torusPairing q) (funext fun _ => tsum_fintype _))

private theorem printedPositiveParentPointChildTest_permute {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (J : ℕ) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (r : Fin (s + 1)) (v : PlaneSlot degree → Leg)
    (q : Probe (J + 1) (2 * (d + 1))) (u : Fin (2 * (degree r + 1)) → Leg)
    (σ : Equiv.Perm (Fin (2 * (degree r + 1)))) :
    printedPositiveParentPointChildTest J z r v q (u ∘ σ) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * printedPositiveParentPointChildTest J z r v q u := by
  classical
  let S (i : Fin (s + 1)) : Equiv.Perm (Fin (2 * (degree i + 1))) :=
    if h : i = r then h.symm ▸ σ else 1
  have hS : S r = σ := dite_eq_left rfl
  have hU : secondParentInsertPointChild r v (u ∘ σ) =
      secondParentInsertPointChild r v u ∘ Equiv.sigmaCongrRight S := by
    funext b
    obtain ⟨i, j⟩ := b
    by_cases h : i = r
    · subst i
      simp only [secondParentInsertPointChild, Function.comp_apply, Equiv.sigmaCongrRight_apply,
        dite_true]
      change u (σ j) = u (S r j)
      rw [hS]
    · simp [secondParentInsertPointChild, S, h]
  have hsign : (∏ i, ((Equiv.Perm.sign (S i) : ℤ) : ℂ)) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
    rw [Fintype.prod_eq_mul_prod_compl r _]
    have hrest : (∏ i ∈ ({r}ᶜ : Finset (Fin (s + 1))), ((Equiv.Perm.sign (S i) : ℤ) : ℂ)) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hn : i ≠ r := by simpa using hi
      simp [S, hn]
    rw [hrest, hS, mul_one]
  have hcov (a b : Leg) : dressedLine J z a b = -dressedLine J z b a :=
    planeCovariance_skew_of_norm_lt_one J hz a b
  rw [printedPositiveParentPointChildTest_eq_torusPairing, printedPositiveParentPointChildTest_eq_torusPairing, hU]
  let U := secondParentInsertPointChild r v u
  let F (k : Fin (2 * (d + 1)) → Momentum) :=
    ∑ e, parentOrderedSymbol (dressedLine J z) (fun b => planeFieldAt (U b)) e q.color k
  have h (k : Fin (2 * (d + 1)) → Momentum) :
      (∑ e, parentOrderedSymbol (dressedLine J z)
        (fun b => planeFieldAt ((U ∘ Equiv.sigmaCongrRight S) b)) e q.color k) =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * F k := by
    exact (secondParent_sum_ordered_permute_inputs (dressedLine J z) hcov U S q.color k).trans
      (congrArg (· * F k) hsign)
  exact (congrArg (torusPairing q) (funext h)).trans (positiveParent_torusPairing_const_mul q _ F)

private theorem printedPositiveParentPointChildTest_translated_summable {s d : ℕ} {degree : Fin (s + 2) → ℕ}
    (J : ℕ) (z : ℝ) (hD : dressingDefined J z) (hZ : 1 + z ≠ 0)
    (r : Fin (s + 2)) (v : PlaneSlot degree → Leg)
    (q : Probe (J + 1) (2 * (d + 1))) (u : Fin (2 * (degree r + 1)) → Leg) :
    Summable (translatedChildTerm (printedPositiveParentPointChildTest J z r v q) u) := by
  classical
  let F := printedPositiveParentPointChildTest J z r v q
  have hs : Summable (fun y => F (translateResolvedWord u y)) := by
    simp only [F, printedPositiveParentPointChildTest, secondParentInsertPointChild_translate]
    exact (hasSum_sum (s := Finset.univ) (fun e _ =>
      (printedPositiveParentChildTranslation_test_summable J z hD hZ
        (secondParentInsertPointChild r v u) r e q).hasSum)).summable
  apply Summable.of_norm
  refine hs.norm.congr fun y => ?_
  simp only [translatedChildTerm, norm_mul, norm_prod, norm_fermiPhase_eq_one,
    Finset.prod_const_one, one_mul, F]

private theorem printedPositiveParentPointChildTest_mixed_hasSum_zero {s d : ℕ} {degree : Fin (s + 2) → ℕ}
    (J : ℕ) (hJ : 1 ≤ J) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (r : Fin (s + 2)) (hr : degree r = 0) (v : PlaneSlot degree → Leg)
    (q : Probe (J + 1) (2 * (d + 1))) (u : Fin (2 * (degree r + 1)) → Leg)
    (hu : (u 0).2 ≠ (u 1).2) :
    HasSum (translatedChildTerm (printedPositiveParentPointChildTest J z r v q) u) 0 := by
  classical
  let E := finCongr (show 2 = 2 * (degree r + 1) by rw [hr])
  let U : Fin 2 → Leg := u ∘ E
  have hU : (U 0).2 ≠ (U 1).2 := by
    have h0 : E 0 = 0 := by apply Fin.ext; rfl
    have h1 : E 1 = 1 := by
      apply Fin.ext
      change 1 = 1 % (2 * (degree r + 1))
      rw [hr]
    simpa only [U, Function.comp_apply, h0, h1] using hu
  have hphase (y : Position) :
      (∏ i, fermiPhase (u i).2 y) = fermiPhase (U 0).2 y * fermiPhase (U 1).2 y := by
    let f (i : Fin 2) := fermiPhase (U i).2 y
    exact ((Fintype.prod_equiv E f _ (fun _ => rfl)).symm.trans (Fin.prod_univ_two f))
  have hleg (y : Position) :
      secondParentMoveMixedChild r hr U v y =
        secondParentInsertPointChild r v (translateResolvedWord u y) := by
    funext b
    obtain ⟨i, j⟩ := b
    by_cases hi : i = r
    · subst i
      simp [secondParentMoveMixedChild, secondMixedChildPlacedLeg, secondParentInsertPointChild,
        translateResolvedWord, U, E, add_comm]
    · simp [secondParentMoveMixedChild, secondParentInsertPointChild, hi]
  let G (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree) (y : Position) :=
    torusPairing q (fun k => (fermiPhase (U 0).2 y * fermiPhase (U 1).2 y) *
      parentOrderedSymbol (dressedLine J z) (fun b => planeFieldAt (secondParentMoveMixedChild r hr U v y b))
        e q.color k)
  have hG (e) : HasSum (G e) 0 :=
    printedPositiveMixedChild_parentOrderedTest_hasSum_zero r hr J hJ z hz U v hU e q
  have H : HasSum (fun y => ∑ e, G e y) 0 := by
    simpa only [Finset.sum_const_zero] using
      (hasSum_sum (s := Finset.univ) (fun e _ => hG e))
  refine H.congr_fun fun y => ?_
  unfold translatedChildTerm printedPositiveParentPointChildTest
  rw [hphase, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold G
  rw [hleg]
  exact (positiveParent_torusPairing_const_mul q _ _).symm

/-- The actual signed positive-shell parent test, after one prepared
child's translation is integrated, is alternating in that child's
unprepared retained fields. The sign of an exchanged slot is taken
after summation. The point slices are absolutely summable at fixed
valences and the mixed-color quadratic slice is zero. -/
theorem printedPositiveParent_preparedChild_hasSum
    (J : ℕ) (hJ : 1 ≤ J) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (hD : dressingDefined J z) (hZ : 1 + z ≠ 0)
    {s d : ℕ} {degree : Fin (s + 2) → ℕ}
    (r : Fin (s + 2)) (v : PlaneSlot degree → Leg) (q : Probe (J + 1) (2 * (d + 1))) :
    let m := degree r
    let F := printedPositiveParentPointChildTest J z r v q
    let R := secondChildTranslationMultilinear m F 0
    ∃ L : PlaneField [⋀^Fin (2 * (m + 1))]→ₗ[ℂ] ℂ,
      ∀ P : TreeWords,
        HasSum (fun x : Position =>
          TreeWords.response ((P.map (translatePrintedWord x)).flatMap (prepareWord z)) m R)
          (rescaleEven z m * P.response m L.toMultilinearMap) := by
  intro m F R
  have hS := printedPositiveParentPointChildTest_translated_summable J z hD hZ r v q
  refine ⟨integratedPreparedAlternatingTest m F
    (printedPositiveParentPointChildTest_permute J z hz r v q) hS
    (fun hr u hu => printedPositiveParentPointChildTest_mixed_hasSum_zero J hJ z hz r hr v q u hu), ?_⟩
  intro P
  exact preparedTranslatedWords_response_hasSum_of_slices z m P F hS

/-- The alternating test applies to an actual inherited printed tree
at its own placement, after its true preparation at the next shell.
The inner placements and the other point fields of the receiving parent
are fixed during this translation sum. -/
theorem printedPositiveParent_actualPreparedChild_hasSum
    (j : ℕ) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (hD : dressingDefined (j + 1) z) (hZ : 1 + z ≠ 0)
    {s d : ℕ} {degree : Fin (s + 2) → ℕ}
    (r : Fin (s + 2)) (v : PlaneSlot degree → Leg) (q : Probe (j + 2) (2 * (d + 1))) :
    let m := degree r
    let F := printedPositiveParentPointChildTest (j + 1) z r v q
    let R := secondChildTranslationMultilinear m F 0
    ∃ L : PlaneField [⋀^Fin (2 * (m + 1))]→ₗ[ℂ] ℂ,
      ∀ (a : ℝ) (past : ShellHistory j) (τ : ShellTree j) (p : τ.Positions j),
        HasSum (fun x : Position =>
          TreeWords.response ((τ.words a j past x p).flatMap (prepareWord z)) m R)
          (rescaleEven z m * (τ.words a j past 0 p).response m L.toMultilinearMap) := by
  intro m F R
  obtain ⟨L, hL⟩ := printedPositiveParent_preparedChild_hasSum (j + 1) (by omega) z hz hD hZ r v q
  refine ⟨L, fun a past τ p => (hL (τ.words a j past 0 p)).congr_fun fun x => ?_⟩
  have hh := printedTreeWords_translateFrom_response a j past τ p 0 x
  rw [zero_add] at hh
  exact printedPreparedPolynomial_response_congr z hh m R

end TiltedIsing.Impl.Reference.GMT17Printed
