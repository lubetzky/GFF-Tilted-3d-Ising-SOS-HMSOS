-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileStep
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitMemory

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedPositiveSibling
import Mathlib.Tactic

/-! # Inherited unit-source memory on a fixed cutoff -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem unitProfile_memory_succ_le (k n a : ℕ) (ha : a ≤ n) :
    (2 : ℝ) ^ (-(3 / 4 : ℝ)) * (item5UnitProfile k n * memory (1 / 2) n a) ≤
      item5UnitProfile k (n + 1) * memory (1 / 2) (n + 1) a := by
  have hsub : n + 1 - a = (n - a) + 1 := by omega
  have hm : memory (1 / 2) (n + 1) a = (2 : ℝ) ^ (-(1 / 2 : ℝ)) * memory (1 / 2) n a := by
    unfold memory
    rw [hsub, Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.rpow_add (by norm_num), mul_comm]
  rw [item5UnitProfile_succ, hm]
  have he : (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) =
      (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by rw [← Real.rpow_add (by norm_num)]; norm_num
  rw [add_mul]
  calc
    _ = (2 : ℝ) ^ (-(1 / 4 : ℝ)) * item5UnitProfile k n *
        ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * memory (1 / 2) n a) := by
      rw [← he]
      ring
    _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (by split <;> norm_num) (by unfold memory; positivity))

private theorem unitMemory_from_birth {Good : ℕ → Prop} {b J : ℕ} (seed : Good b)
    (step : ∀ j, b ≤ j → j + 1 ≤ J → Good j → Good (j + 1)) :
    ∀ j, b ≤ j → j ≤ J → Good j := by
  intro j
  induction j with
  | zero =>
    intro hj _
    exact Nat.eq_zero_of_le_zero hj ▸ seed
  | succ j ih =>
    intro hj hJ
    by_cases he : b = j + 1
    · exact he ▸ seed
    · have hj' : b ≤ j := by omega
      exact step j hj' hJ (ih hj' (by omega))

namespace Item5PrescribedExpansion

open Item5BranchPlacementLabel (inheritedSingletonConstant siblingRelativeTransport)

/-- Propagate a unit-source mark from its first outgoing shell. The ordinary
inputs are the original chronological mass bounds and the one-sided unit
inputs are taken at both cursors. The remaining seed is a bound at the
actual variation birth. -/
theorem unitSourceRemainder_memory_of_birth_and_cutoffs (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ, 0 < κ → κ ≤ cap →
    ∃ Ctrim : ENNReal, Ctrim ≠ ⊤ ∧ 1 ≤ Ctrim ∧
    ∀ (P Q : Item5PrescribedExpansion D) (k : ℕ) (e : CoefficientRgEdge) (v w : Fin 2)
      (J : ℕ) (birth : Option ℕ) (hBirth : birth.getD 0 ≤ J)
      (F : Item5Cutoff) (tags : Set (Option ℕ))
      {κWide τ b bWide ρ Cend Cz Cs c₁ cΓ M δ q η ℓ B₀ E ET aIn C Ctag B BT : ℝ}
      {a : ℕ → ℝ} {K : ENNReal},
      P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      P.OrdinaryEndpointBudget κWide bWide J tags q →
      P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
      (∀ j, D.sampler.Valid D.shell (j + 1)) →
      0 ≤ τ → (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide →
      1 ≤ b → 0 ≤ c₁ → 0 < cΓ → 0 ≤ M → 0 ≤ δ → 0 ≤ q → 0 ≤ B₀ →
      0 ≤ E → 0 ≤ ET → 0 ≤ C → 0 ≤ Ctag → 0 ≤ B → 0 ≤ BT → 0 < ℓ → ℓ ≤ 1 / 192 →
      Cz * δ ^ 2 ≤ 1 / 96 → Cz * δ ^ 2 ≤ δ →
      Cz * δ ^ 2 ≤ 1 - (2 : ℝ) ^ (-(2 * ℓ)) →
      4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
      1 ≤ K → K < ⊤ →
      let U := max 1 (B₀ + D.item5OrdinaryBranchLocalConstant b M)
      let lam := c₁ / cΓ
      U * δ ≤ 1 → lam * (U * δ) ≤ 1 →
      let side (tag : Bool) := ENNReal.ofReal (if tag then BT else B)
      let ordinaryMark (tag : Bool) := ENNReal.ofReal (2 * (if tag then Ctag else C))
      (∀ tag, ordinaryMark tag ≤ K) →
      (∀ tag, side tag +
        (if tag then 0 else ENNReal.ofReal (inheritedSingletonConstant b 1)) ≤ K) →
      let cap (tag : Bool) := ENNReal.ofReal (if tag then ET else E)
      let decay := (2 : ℝ) ^ (-(3 / 4 : ℝ))
      (∀ tag, ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) * cap tag +
        Ctrim * (ENNReal.ofReal ((2 : ℝ)⁻¹ * item5SourceUnaryCost cΓ b) * cap tag +
          ((if tag then ENNReal.ofReal (2 * lam * (U * δ * ET + E))
            else ENNReal.ofReal (2 * lam * (U * δ) * E)) +
            K ^ 3 * item5SourceAllocationCount lam 0)) ≤ ENNReal.ofReal decay * cap tag) →
      let old := birth.elim P.toPrimitive (P.toPrimitive.replaceBefore Q.toPrimitive)
      let new := P.toPrimitive.replaceBefore Q.toPrimitive (birth.elim 0 Nat.succ)
      let X := old.withUnitSource k e v w
      let Y := new.withUnitSource k e v w
      let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
      let weight tag := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
      let activity (tag : Bool) := if tag then ENNReal.ofReal (U * q) else 1
      let N (A : Item5RemainderSlot → Item5AddressFamily) (n : ℕ) (tag : Bool) :=
        let s := infraredScale D.shell n
        Item5OrdinaryRow.mass (fun r => (A r.slot).cutoffMass F (weight tag)) κ b s s
      let T := D.item5PositiveAddressTransport
      let Row (n : ℕ) (tag : Bool) :=
        let s := infraredScale D.shell n
        item5RelativeOccurrenceRow (X.addressRemainderChange Y n) (T.marked X Y n 0) F (weight tag) κ b s s
      let d (n : ℕ) := birth.elim aIn a * memory (1 / 2) n (birth.getD 0)
      let g (n : ℕ) := item5UnitProfile k n
      let bound n tag := activity tag * (ENNReal.ofReal (d n) * ENNReal.ofReal (g n)) * cap tag
      (∀ Z : Item5PrimitivePrefix D, Z = old ∨ Z = new → ∀ n ≤ J, ∀ tag,
        N (Z.addressRemainder n) n tag ≤ ENNReal.ofReal (B₀ * (if tag then q else δ))) →
      (∀ j, birth.getD 0 ≤ j → j ≤ J → ∀ tag,
        N (old.addressRemainderChange new (j + 1)) (j + 1) tag ≤
          ENNReal.ofReal ((if tag then Ctag * q else C) *
            birth.elim aIn a * memory (3 / 4) j (birth.getD 0))) →
      (∀ Z : Item5PrimitivePrefix D, Z = X ∨ Z = Y → ∀ n ≤ J, ∀ tag,
        let s := infraredScale D.shell n
        Env (item5RelativeOccurrenceRow (Z.addressRemainder n)
          (T.remainder Z n 0) F (weight tag) κ b s s)
          (ENNReal.ofReal ((if tag then q else 1) * g n) * side tag)) →
      (∀ tag, Env (Row (birth.getD 0 + 1) tag) (bound (birth.getD 0 + 1) tag)) →
      ∀ j, birth.getD 0 ≤ j → j ≤ J → ∀ tag, Env (Row (j + 1) tag) (bound (j + 1) tag) := by
  obtain ⟨cap, hcap, step⟩ := unitSourceRemainder_inheritedEnv_of_admissible D
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  obtain ⟨Ctrim, hCtrim, hCtrim₁, step⟩ := step κ hκ hκcap
  refine ⟨Ctrim, hCtrim, hCtrim₁, ?_⟩
  intro P Q k e v w J birth hBirth F tags κWide τ b bWide ρ Cend Cz Cs c₁ cΓ M δ q η ℓ
    B₀ E ET aIn C Ctag B BT a K hP hPT hDiff hValid hτ hrate hb hc₁ hcΓ hM hδ hq hB₀ hE hET
    hC hCT hB hBT hℓ₀ hℓ hz hzδ hratio hdegree hK hKfin U lam hUδ hLam
    side ordinaryMark hOrdMark hSide cap decay hContract old new X Y keep weight activity N T Row d g
    bound hOrd hMark hOneSide seed
  let X₀ := P.toPrimitive.withUnitSource k e v w
  let Y₀ := Q.toPrimitive.withUnitSource k e v w
  let X' := birth.elim X₀ (X₀.replaceBefore Y₀)
  let Y' := X₀.replaceBefore Y₀ (birth.elim 0 Nat.succ)
  have hX : X' = X := by
    cases birth with
    | none => rfl
    | some t => exact (P.toPrimitive.withUnitSource_replaceBefore Q.toPrimitive k e v w t).symm
  have hY : Y' = Y :=
    (P.toPrimitive.withUnitSource_replaceBefore Q.toPrimitive k e v w _).symm
  have hAct : 0 ≤ birth.elim aIn a := by
    cases birth with
    | none => exact hDiff.1
    | some t => exact (hDiff.2.2.2 t hBirth).1
  have hg n : 0 ≤ g n := by unfold g item5UnitProfile memory; split <;> positivity
  have hd n : 0 ≤ d n := by unfold d memory; positivity
  have hU : 1 ≤ U := le_max_left _ _
  have hq' : q ≤ U * q := le_mul_of_one_le_left hq hU
  have hActivity (tag : Bool) : ENNReal.ofReal (if tag then q else 1 : ℝ) ≤ activity tag := by
    cases tag
    · simp [activity]
    · exact ENNReal.ofReal_le_ofReal hq'
  have advance j (hj : birth.getD 0 ≤ j) (hJ : j + 1 ≤ J)
      (ih : ∀ tag, Env (Row (j + 1) tag) (bound (j + 1) tag)) (tag : Bool) :
      Env (Row (j + 2) tag) (bound (j + 2) tag) := by
    have hbirth t (he : birth = some t) : t < j + 1 := by
      simpa only [he, Option.getD] using Nat.lt_succ_of_le hj
    have hMark' tag :
        N (old.addressRemainderChange new (j + 1)) (j + 1) tag ≤
          ENNReal.ofReal (d (j + 1)) * activity tag * ordinaryMark tag := by
      refine (hMark j hj (by omega) tag).trans ?_
      let m := birth.elim aIn a * memory (3 / 4) j (birth.getD 0)
      have hm : m ≤ 2 * d (j + 1) := by
        calc
          _ ≤ birth.elim aIn a * (2 * memory (1 / 2) (j + 1) (birth.getD 0)) :=
            mul_le_mul_of_nonneg_left (item5_memory_pred_threeQuarters_le_half j _) hAct
          _ = _ := by unfold d; ring
      have he : (if tag then Ctag * q else C) * birth.elim aIn a * memory (3 / 4) j (birth.getD 0) =
          ((if tag then q else 1) * (if tag then Ctag else C)) * m := by
        cases tag <;> simp only [Bool.false_eq_true, ite_true, ite_false, one_mul, m] <;> ring
      have htag : 0 ≤ (if tag then q else 1 : ℝ) := by cases tag <;> simp [hq]
      have hconst : 0 ≤ (if tag then Ctag else C : ℝ) := by cases tag <;> assumption
      rw [he]
      refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hm (mul_nonneg htag hconst))).trans ?_
      rw [show (if tag then q else 1) * (if tag then Ctag else C) * (2 * d (j + 1)) =
          d (j + 1) * (if tag then q else 1) * (2 * (if tag then Ctag else C)) by ring,
        ENNReal.ofReal_mul (mul_nonneg (hd _) htag), ENNReal.ofReal_mul (hd _)]
      exact mul_le_mul_left (mul_le_mul_right (hActivity tag) _) _
    let s := infraredScale D.shell (j + 1)
    have hSibling tag (z : Bool) :
        Env (item5RelativeOccurrenceRow
          (Item5ChildRequest.siblingSide (X'.addressRemainder (j + 1)) (Y'.addressRemainder (j + 1)) z)
          (siblingRelativeTransport X' Y' (j + 1) z 0) F (weight tag) κ b s s)
          (activity tag * ENNReal.ofReal (g (j + 1)) * side tag) := by
      rw [hX, hY]
      have hm : ENNReal.ofReal ((if tag then q else 1) * g (j + 1)) * side tag ≤
          activity tag * ENNReal.ofReal (g (j + 1)) * side tag := by
        rw [ENNReal.ofReal_mul (by cases tag <;> simp [hq] : 0 ≤ (if tag then q else 1 : ℝ))]
        exact mul_le_mul_left (mul_le_mul_left (hActivity tag) _) _
      cases z
      · exact (hOneSide X (Or.inl rfl) (j + 1) hJ tag).of_le (fun _ _ => le_rfl) hm
      · exact (hOneSide Y (Or.inr rfl) (j + 1) hJ tag).of_le (fun _ _ => le_rfl) hm
    have hPrev tag :
        Env (item5RelativeOccurrenceRow (X'.addressRemainderChange Y' (j + 1))
          (T.marked X' Y' (j + 1) 0) F (weight tag) κ b s s)
          (ENNReal.ofReal (d (j + 1)) * activity tag * ENNReal.ofReal (g (j + 1)) * cap tag) := by
      rw [hX, hY]
      exact (ih tag).of_le (fun _ _ => le_rfl) (le_of_eq (by unfold bound; ring))
    have hout := step P Q k e v w j J hJ birth hbirth F tags hP hPT (hValid (j + 1)) hτ hrate
      hb hc₁ hcΓ hM hδ hq hB₀ hE hET hℓ₀ hℓ hz hzδ hratio hdegree hK hKfin
      (d := ENNReal.ofReal (d (j + 1))) ENNReal.ofReal_lt_top
      ordinaryMark side hOrdMark hSide hUδ hLam
      (fun Z hZ tag => hOrd Z hZ (j + 1) hJ tag) hMark' hPrev hSibling tag
    change Env (item5RelativeOccurrenceRow (X'.addressRemainderChange Y' (j + 2))
      (T.marked X' Y' (j + 2) 0) F (weight tag) κ b (infraredScale D.shell (j + 2))
      (infraredScale D.shell (j + 2))) _ at hout
    rw [hX, hY] at hout
    refine hout.of_le (fun _ _ => le_rfl) ?_
    refine (mul_le_mul_right (hContract tag) _).trans ?_
    have hmul : ENNReal.ofReal decay * (ENNReal.ofReal (d (j + 1)) * ENNReal.ofReal (g (j + 1))) ≤
        ENNReal.ofReal (d (j + 2)) * ENNReal.ofReal (g (j + 2)) := by
      have hp := unitProfile_memory_succ_le k (j + 1) (birth.getD 0) (hj.trans (Nat.le_succ _))
      rw [← ENNReal.ofReal_mul (hd _), ← ENNReal.ofReal_mul (hd _),
        ← ENNReal.ofReal_mul (show 0 ≤ decay by unfold decay; positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = birth.elim aIn a * (decay * (g (j + 1) * memory (1 / 2) (j + 1) (birth.getD 0))) := by
          unfold d; ring
        _ ≤ birth.elim aIn a * (g (j + 2) * memory (1 / 2) (j + 2) (birth.getD 0)) :=
          mul_le_mul_of_nonneg_left hp hAct
        _ = _ := by unfold d; ring
    unfold bound
    rw [show activity tag * (ENNReal.ofReal (d (j + 1)) * ENNReal.ofReal (g (j + 1))) *
        (ENNReal.ofReal decay * cap tag) =
        activity tag * (ENNReal.ofReal decay *
          (ENNReal.ofReal (d (j + 1)) * ENNReal.ofReal (g (j + 1)))) * cap tag by ring]
    exact mul_le_mul_left (mul_le_mul_right hmul _) _
  let Good (j : ℕ) := ∀ tag, Env (Row (j + 1) tag) (bound (j + 1) tag)
  have hAdvance j (hj : birth.getD 0 ≤ j) (hJ : j + 1 ≤ J) (ih : Good j) : Good (j + 1) :=
    advance j hj hJ ih
  exact unitMemory_from_birth (Good := Good) seed hAdvance

end Item5PrescribedExpansion

end TiltedIsing.Impl.RG.Packet3
