-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondChildTranslationBound
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondTranslatedTopChild
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondMixedTest
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondMixedRelative
import TiltedIsing.Impl.Reference.GMT17PrintedSecondParentPermutation
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopChargedSelection
import Mathlib.Tactic

/-! # Averaging the retained slots of an inherited child inside a branching parent -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- Use the prescribed point word at one child of the parent. The values
of the fixed word at that child's old slots are unused. -/
def secondParentInsertPointChild {s : ℕ} {degree : Fin s → ℕ}
    (r : Fin s) (v : PlaneSlot degree → Leg)
    (u : Fin (2 * (degree r + 1)) → Leg) (b : PlaneSlot degree) : Leg :=
  if h : b.1 = r then u (h ▸ b.2) else v b

/-- The conserving response of the signed branching parent, with the
chosen child still available for the preparation and translation sum. -/
noncomputable def secondParentPointChildTest {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (z : ℝ) (r : Fin (s + 1)) (v : PlaneSlot degree → Leg)
    (q : Probe 2 (2 * (d + 1))) (u : Fin (2 * (degree r + 1)) → Leg) : ℂ :=
  ∑ e, torusPairing q (parentOrderedSymbol (dressedLine 1 z)
    (fun b => planeFieldAt (secondParentInsertPointChild r v u b)) e q.color)

private theorem secondParentPointChildTest_eq_torusPairing {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (z : ℝ) (r : Fin (s + 1)) (v : PlaneSlot degree → Leg)
    (q : Probe 2 (2 * (d + 1))) (u : Fin (2 * (degree r + 1)) → Leg) :
    secondParentPointChildTest z r v q u = torusPairing q (fun k =>
      ∑ e, parentOrderedSymbol (dressedLine 1 z)
        (fun b => planeFieldAt (secondParentInsertPointChild r v u b)) e q.color k) := by
  classical
  let U := secondParentInsertPointChild r v u
  let F (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree) :=
    parentOrderedSymbol (dressedLine 1 z) (fun b => planeFieldAt (U b)) e q.color
  have h := (torusPairing_hasSum_of_norm_bound q F
    (fun e => continuous_parentOrderedSymbol _ _ e _)
    ((hasSum_fintype (fun e => ‖F e 0‖)).summable)
    (fun e k => (norm_parentOrderedSymbol_point_eq_at_zero _ U e _ k).le)).tsum_eq
  rw [tsum_fintype] at h
  change (∑ e, torusPairing q (F e)) = torusPairing q (fun k => ∑ e, F e k)
  exact h.trans (congrArg (torusPairing q) (funext fun _ => tsum_fintype _))

private theorem secondParentPointChildTest_permute {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (r : Fin (s + 1)) (v : PlaneSlot degree → Leg)
    (q : Probe 2 (2 * (d + 1))) (u : Fin (2 * (degree r + 1)) → Leg)
    (σ : Equiv.Perm (Fin (2 * (degree r + 1)))) :
    secondParentPointChildTest z r v q (u ∘ σ) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * secondParentPointChildTest z r v q u := by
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
  have hcov (a b : Leg) : dressedLine 1 z a b = -dressedLine 1 z b a :=
    planeCovariance_skew_of_norm_lt_one 1 hz a b
  rw [secondParentPointChildTest_eq_torusPairing, secondParentPointChildTest_eq_torusPairing, hU]
  let U := secondParentInsertPointChild r v u
  let F (k : Fin (2 * (d + 1)) → Momentum) :=
    ∑ e, parentOrderedSymbol (dressedLine 1 z) (fun b => planeFieldAt (U b)) e q.color k
  have h (k : Fin (2 * (d + 1)) → Momentum) :
      (∑ e, parentOrderedSymbol (dressedLine 1 z)
        (fun b => planeFieldAt ((U ∘ Equiv.sigmaCongrRight S) b)) e q.color k) =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * F k := by
    exact (secondParent_sum_ordered_permute_inputs (dressedLine 1 z) hcov U S q.color k).trans
      (congrArg (· * F k) hsign)
  exact (congrArg (torusPairing q) (funext h)).trans (torusPairing_const_mul q _ F)

private theorem secondParentInsertPointChild_translate {s : ℕ} {degree : Fin s → ℕ}
    (r : Fin s) (v : PlaneSlot degree → Leg)
    (u : Fin (2 * (degree r + 1)) → Leg) (y : Position) :
    secondParentInsertPointChild r v (translateResolvedWord u y) =
      secondParentTranslateChild (secondParentInsertPointChild r v u) r y := by
  funext b
  by_cases h : b.1 = r <;>
    simp [secondParentInsertPointChild, secondParentTranslateChild, translateResolvedWord, h]

private theorem secondParentPointChildTest_translated_summable {s d : ℕ} {degree : Fin (s + 2) → ℕ}
    (z : ℝ) (hD : dressingDefined 1 z) (hZ : 1 + z ≠ 0)
    (r : Fin (s + 2)) (v : PlaneSlot degree → Leg)
    (q : Probe 2 (2 * (d + 1))) (u : Fin (2 * (degree r + 1)) → Leg) :
    Summable (translatedChildTerm (secondParentPointChildTest z r v q) u) := by
  classical
  let F := secondParentPointChildTest z r v q
  have hs : Summable (fun y => F (translateResolvedWord u y)) := by
    simp only [F, secondParentPointChildTest, secondParentInsertPointChild_translate]
    exact (hasSum_sum (s := Finset.univ) (fun e _ =>
      (secondParentChildTranslation_test_summable z hD hZ
        (secondParentInsertPointChild r v u) r e q).hasSum)).summable
  apply Summable.of_norm
  refine hs.norm.congr fun y => ?_
  simp only [translatedChildTerm, norm_mul, norm_prod, norm_fermiPhase_eq_one,
    Finset.prod_const_one, one_mul, F]

private theorem secondParentPointChildTest_mixed_hasSum_zero {s d : ℕ} {degree : Fin (s + 2) → ℕ}
    (z : ℝ) (hD : dressingDefined 1 z) (hZ : 1 + z ≠ 0) (hz : ‖(z : ℂ)‖ < 1)
    (r : Fin (s + 2)) (hr : degree r = 0) (v : PlaneSlot degree → Leg)
    (q : Probe 2 (2 * (d + 1))) (u : Fin (2 * (degree r + 1)) → Leg)
    (hu : (u 0).2 ≠ (u 1).2) :
    HasSum (translatedChildTerm (secondParentPointChildTest z r v q) u) 0 := by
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
      parentOrderedSymbol (dressedLine 1 z) (fun b => planeFieldAt (secondParentMoveMixedChild r hr U v y b))
        e q.color k)
  have hG (e) : HasSum (G e) 0 :=
    secondMixedChild_parentOrderedTest_hasSum_zero r hr z hD hZ hz U v hU e q
  have H : HasSum (fun y => ∑ e, G e y) 0 := by
    simpa only [Finset.sum_const_zero] using
      (hasSum_sum (s := Finset.univ) (fun e _ => hG e))
  refine H.congr_fun fun y => ?_
  unfold translatedChildTerm secondParentPointChildTest
  rw [hphase, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold G
  rw [hleg]
  exact (torusPairing_const_mul q _ _).symm

/-- Inside the actual signed branching parent test, the translated
prepared response of an inherited top child can be replaced by the
ordered retained-slot expansion. The only bounds used in this replacement
hold at fixed valences and the mixed quadratic case vanishes. -/
theorem topFastChild_parentTranslatedRemainder_response_eq {n s d : ℕ}
    {degree : Fin (n + 2) → ℕ}
    (a z : ℝ) (hD : dressingDefined 1 z) (hZ : 1 + z ≠ 0) (hz : ‖(z : ℂ)‖ < 1)
    (r : Fin (n + 2)) (v : PlaneSlot degree → Leg) (q : Probe 2 (2 * (d + 1)))
    (endpoints : Fin (s + 1) → BareEndpoint) (p : ShellTree.Positions 0 ⟨s, endpoints⟩) :
    let m := degree r
    let F := secondParentPointChildTest z r v q
    let t := topPlacementEquiv endpoints p
    (topFastChildWords a endpoints p).response m (secondTranslatedRemainderMultilinear m F) =
      ∑ e : Fin (2 * (m + 1)) ↪ PlaneSlot (fun i => (endpoints i).degree),
        ∑ c : PlaneSlot (fun i => (endpoints i).degree) → Fin 4,
          let U : TopCanonicalPlacement m := ⟨⟨s, endpoints⟩, e, c, t⟩
          let word := (topContourPlacementDatum endpoints U.2).1.val
          let x := Fin.cases 0 t (e 0).1 + (endpoints (e 0).1).sites (e 0).2
          topPlacedCoefficient a U * (∏ i, fermiPhase (word i).2 x) *
            secondTranslatedRemainderResponse m F (translateResolvedWord word x) := by
  intro m F t
  exact topFastChild_translatedRemainder_response_eq_of_slices a endpoints p F
    (secondParentPointChildTest_permute z hz r v q)
    (fun u j => secondParentPointChildTest_translated_summable z hD hZ r v q (secondRemainderTermWord m u j))
    (fun hr u hu => secondParentPointChildTest_mixed_hasSum_zero z hD hZ hz r hr v q u hu)

end TiltedIsing.Impl.Reference.GMT17Printed
