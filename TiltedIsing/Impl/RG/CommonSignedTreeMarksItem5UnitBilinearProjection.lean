-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitMemory
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitChronological
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BilinearChronological

import Mathlib.Tactic

/-! # Projecting the finite unit-column estimate on the original cutoff -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- Pinned field estimates with the unit profile yield the factored
bilinear estimate on the original cutoff. The numerator uses the same
cap at every switch, and the one-sided mass is needed only where the
outgoing divisor changes. -/
theorem unitMarkedMass_le_of_pinnedFieldBounds {D : KernelChart}
    (P Q : Item5PrescribedExpansion D)
    {κ κWide b bWide τ ρ Cend Cz Cs c₁ cΓ M δ η aIn A B : ℝ} {a : ℕ → ℝ} {J : ℕ}
    (hP : P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hQ : Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hDiff : P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J)
    (hsmall : Cz * δ ^ 2 ≤ 1 / 96)
    (hκ : 0 ≤ κ) (hb : 2 ≤ b) (hτ : 0 ≤ τ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (j k : ℕ) (hj : j ≤ J) (hk : k ≤ j) (F : Item5Cutoff)
    (e : CoefficientRgEdge) (v w v' w' : Fin 2) (tag : List (Option ℕ) → Prop) :
    let X := P.toPrimitive
    let Y := Q.toPrimitive
    let old (i : Option (Fin (j + 1))) :=
      (i.elim X (fun l => X.replaceBefore Y l.val)).withUnitSource k e v w
    let new (i : Option (Fin (j + 1))) :=
      (X.replaceBefore Y (i.elim 0 (fun l => l.val + 1))).withUnitSource k e v w
    let weight := Item5AddressFamily.allSegmentsWeight D τ tag
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let g := item5UnitProfile k j
    let cost (i : Option (Fin (j + 1))) :=
      let birth := i.map Fin.val
      birth.elim aIn a * memory (1 / 2) j (birth.getD 0)
    (∀ i, item5SourceAddressMassAtPin (fun p =>
      ((old i).addressFieldMarks (new i) j p ((old i).addressRemainder j)
        ((new i).addressRemainder j) ((old i).addressRemainderChange (new i) j)).cutoffMass F weight)
      κ b s t 0 (anchor e) ≤ ENNReal.ofReal (A * g * cost i)) →
    (∀ (i : Fin (j + 1)), i.val = j → item5SourceAddressMassAtPin (fun p =>
      ((old (some i)).addressFieldRows j p ((old (some i)).addressRemainder j)).cutoffMass F weight)
      κ b s t 0 (anchor e) ≤ ENNReal.ofReal (B * g)) →
    let U := Item5Observation.addressChronological X Y j (.unit k e v w v' w')
    ∀ (keep : U.Ix → Prop) (path : U.ConnectingSegments),
    (∀ i, keep i → tag (U.ordinaryEndpoints i)) →
    U.markedMass D F τ keep path ≤
      (2 * A + 4 * B) * memory (1 / 4) j k * activities j (1 / 4) aIn a := by
  intro X Y old new weight s t g cost hMarked hSide U keep path hkeep
  have hg : 0 ≤ g := by unfold g item5UnitProfile; split <;> unfold memory <;> positivity
  have hcost (i : Option (Fin (j + 1))) : 0 ≤ cost i := by
    unfold cost
    apply mul_nonneg _ (by unfold memory; positivity)
    cases i with
    | none => exact hDiff.1
    | some l => exact (hDiff.2.2.2 l.val ((Nat.le_of_lt_succ l.isLt).trans hj)).1
  let cap i := (2 * A + 4 * B) * g * cost i
  have hcap i : 0 ≤ cap i := by unfold cap; positivity [hcost i]
  have hsum : U.cutoffMass F weight = ∑ i : Option (Fin (j + 1)),
      (Item5Observation.addressBilinear (old i) (new i) j e v' w').cutoffMass F weight := by
    unfold U
    rw [Item5Observation.addressChronological_unit_eq_bilinear,
      Item5Observation.addressChronological, Item5AddressFamily.cutoffMass_bind]
    apply Finset.sum_congr rfl
    intro i _
    cases i with
    | none => rw [Item5Observation.address, ← Item5PrimitivePrefix.withUnitSource_replaceBefore]; rfl
    | some l =>
      change (Item5Observation.addressBilinear
        ((X.withUnitSource k e v w).replaceBefore (Y.withUnitSource k e v w) l.val)
        ((X.withUnitSource k e v w).replaceBefore (Y.withUnitSource k e v w) (l.val + 1))
        j e v' w').cutoffMass F weight = _
      rw [← Item5PrimitivePrefix.withUnitSource_replaceBefore,
        ← Item5PrimitivePrefix.withUnitSource_replaceBefore]
      rfl
  have hswitch (i : Option (Fin (j + 1))) :
      (Item5Observation.addressBilinear (old i) (new i) j e v' w').cutoffMass F weight ≤
        ENNReal.ofReal (cap i) := by
    have h := Item5Observation.cutoffMass_addressBilinear_le_of_fieldMass
      (old i) (new i) j e v' w' F weight hκ (by linarith : 0 ≤ b)
    have hd := P.bilinearDivisor_le_of_admissible Q hP hQ hDiff hsmall j hj i
    have hnew : ‖(1 + (new i).outgoing j)⁻¹‖ₑ ≤ ENNReal.ofReal 2 := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hd.1.trans (by norm_num))
    let O (l : Option (Fin (j + 1))) := item5SourceAddressMassAtPin (fun p =>
      ((old l).addressFieldRows j p ((old l).addressRemainder j)).cutoffMass F weight)
      κ b s t 0 (anchor e)
    have hold : ‖(1 + (new i).outgoing j)⁻¹ - (1 + (old i).outgoing j)⁻¹‖ₑ * O i ≤
        ENNReal.ofReal (4 * B * g * cost i) := by
      have hd' : ‖(1 + (new i).outgoing j)⁻¹ - (1 + (old i).outgoing j)⁻¹‖ₑ ≤
          ENNReal.ofReal (i.elim 0 (fun l => if l.val = j then (96 / 95 : ℝ) ^ 2 * a j else 0)) := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hd.2
      cases i with
      | none =>
        rw [Option.elim, ENNReal.ofReal_zero] at hd'
        rw [le_antisymm hd' zero_le, zero_mul]
        exact zero_le
      | some l =>
        by_cases hl : l.val = j
        · have ha := (hDiff.2.2.2 j hj).1
          simp only [Option.elim, hl, ite_true] at hd'
          have hdiv := hd'.trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (by norm_num : (96 / 95 : ℝ) ^ 2 ≤ 4) ha))
          calc
            _ ≤ ENNReal.ofReal (4 * a j) * ENNReal.ofReal (B * g) := mul_le_mul' hdiv (hSide l hl)
            _ = _ := by
              rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * a j)]
              congr 1
              simp only [cost, Option.map_some, Option.elim, Option.getD_some, hl, memory,
                Nat.sub_self, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one]
              ring
        · simp only [Option.elim, hl, ite_false, ENNReal.ofReal_zero] at hd'
          rw [le_antisymm hd' zero_le, zero_mul]
          exact zero_le
    have hb₂ : (1 : ℝ) ≤ b ^ 2 / 2 := by nlinarith
    refine (le_mul_of_one_le_left' (by simpa using ENNReal.ofReal_le_ofReal hb₂)).trans (h.trans ?_)
    refine (add_le_add (mul_le_mul' hnew (hMarked i)) hold).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_add (by positivity [hcost i]) (by positivity [hcost i])]
    congr 1
    unfold cap
    ring
  have htotal : ENNReal.ofReal (U.markedMass D F τ keep path) ≤ ENNReal.ofReal (∑ i, cap i) :=
    (U.ofReal_markedMass_le_cutoffMass D F hτ tag keep path hkeep).trans (by
      rw [hsum, ENNReal.ofReal_sum_of_nonneg (fun i _ => hcap i)]
      exact Finset.sum_le_sum fun i _ => hswitch i)
  have hcostSum : ∑ i, cost i = activities j (1 / 2) aIn a := by
    rw [Fintype.sum_option]
    change aIn * memory (1 / 2) j 0 + ∑ i : Fin (j + 1), a i.val * memory (1 / 2) j i.val = _
    simp only [activities, mul_comm (a _) (memory _ _ _)]
    rw [Fin.sum_univ_eq_sum_range (fun l : ℕ => memory (1 / 2) j l * a l)]
  have hmass := (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ => hcap i)).mp htotal
  simp only [cap, ← Finset.mul_sum, hcostSum, mul_assoc] at hmass
  exact hmass.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (item5UnitProfile_mul_activities_le j k hk hDiff.1
      (fun l hl => (hDiff.2.2.2 l (hl.trans hj)).1)) (by positivity))

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
