-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveInheritedStep
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedAdmissible
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveSideSuccessor

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryCutoffEnvelope
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedCurrent
import Mathlib.Tactic

/-! # The marked positive successor on fixed weights -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel (inheritedSingletonConstant)

/-- Propagate a positive-source mark through one inherited shell, at the
weights chosen for the ordinary and one-sided estimates. The two scalar
inequalities compare the sampler cost with the gap between the carry and
the required memory. The lower allocation count depends on strictly lower
marked orders. The tagged inequality also pays for a distinct untouched sibling. -/
theorem sourceRemainder_markedMemory_step_of_predecessors (D : KernelChart) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ Ctrim : ℝ, 0 < Ctrim ∧
      ∀ (P Q : Item5PrescribedExpansion D)
        {κWide τ b bWide ρ Cend Cz Cs c₁ cΓ M δ η q ℓ d B₀ Ctag₀ E ET K : ℝ} {J m : ℕ},
        P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
        Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
        0 ≤ τ → (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide →
        1 ≤ b → 0 ≤ c₁ → 0 < cΓ → 0 ≤ M → 0 ≤ Cs →
        0 ≤ δ → 0 ≤ q → 0 ≤ d → 0 ≤ B₀ → 0 ≤ E → 0 ≤ ET →
        Cz * δ ^ 2 ≤ 1 / 96 → Cz * δ ^ 2 ≤ δ →
        0 < ℓ → ℓ ≤ 1 / 192 → Cz * δ ^ 2 ≤ 1 - (2 : ℝ) ^ (-(2 * ℓ)) →
        4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
        ∀ (tags : Set (Option ℕ)), P.OrdinaryEndpointBudget κWide bWide J tags q →
        ∀ (F : Item5Cutoff) (j : ℕ), j + 1 ≤ J → D.sampler.Valid D.shell (j + 2) →
        ∀ (birth : Option ℕ), (∀ k, birth = some k → k < j + 1) →
        ∀ (B V : Bool → ℕ → ℝ), (∀ tag u, u ≤ m → 0 ≤ B tag u) →
        1 ≤ K → B₀ ≤ K → Ctag₀ ≤ K →
        (∀ tag u, u ≤ m → B tag u + (if tag then 0 else inheritedSingletonConstant b Cs) ≤ K) →
        (∀ tag u, u < m → V tag u ≤ K) →
        let old := birth.elim P.toPrimitive (P.toPrimitive.replaceBefore Q.toPrimitive)
        let new := P.toPrimitive.replaceBefore Q.toPrimitive (birth.elim 0 Nat.succ)
        let s := infraredScale D.shell (j + 1)
        let t := infraredScale D.shell (j + 2)
        let T := D.item5PositiveAddressTransport
        let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ v ∈ ts, v ∈ tags
        let w (tag : Bool) := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
        let N₀ (A : Item5RemainderSlot → Item5AddressFamily) (tag : Bool) :=
          Item5OrdinaryRow.mass (fun r => (A r.slot).cutoffMass F (w tag)) κ b s s
        let N (A : Item5RemainderSlot → Item5AddressFamily)
            (pull : Item5RelativeOccurrenceTransport A) (tag : Bool) (u : ℕ) (cap : ℝ) :=
          Env (item5RelativeOccurrenceRow A (pull u) F (w tag) κ b s s) (ENNReal.ofReal cap)
        let G := (2 : ℝ) ^ (η * (j + 1 : ℕ))
        let cap (tag : Bool) := if tag then ET else E
        let V' (tag : Bool) u := if u = m then cap tag else V tag u
        let activity (tag : Bool) := if tag then q else 1
        let U := max 1 (B₀ + D.item5OrdinaryBranchLocalConstant b M)
        let lam := c₁ / cΓ
        let L := ((ENNReal.ofReal K) ^ (m + 3) * item5SourceAllocationCount lam m).toReal + 1
        let Cb := max 1 (2 * lam * U ^ 2)
        let decay := (2 : ℝ) ^ (-(3 / 4 : ℝ))
        let gap := decay - (2 : ℝ) ^ (-(15 / 16 : ℝ))
        U * δ ≤ 1 → lam * (U * δ) ≤ 1 →
        Ctrim * ((item5SourceUnaryCost cΓ b + Cb * δ) * E + L) ≤ gap * E →
        Ctrim * ((item5SourceUnaryCost cΓ b + Cb * δ) * ET + Cb * E + U * L) ≤ gap * ET →
        (∀ Z : Item5PrimitivePrefix D, Z = old ∨ Z = new → ∀ tag,
          N₀ (Z.addressRemainder (j + 1)) tag ≤ ENNReal.ofReal (B₀ * (if tag then q else δ))) →
        (∀ tag, N₀ (old.addressRemainderChange new (j + 1)) tag ≤
          ENNReal.ofReal (d * activity tag * (if tag then Ctag₀ else B₀))) →
        (∀ Z : Item5PrimitivePrefix D, Z = old ∨ Z = new → ∀ tag u, u ≤ m →
          N (Z.addressRemainder (j + 1)) (T.remainder Z (j + 1)) tag u
            (activity tag * G ^ (u + 1) * B tag u)) →
        (∀ tag u, u ≤ m → N (old.addressRemainderChange new (j + 1))
          (T.marked old new (j + 1)) tag u (d * activity tag * G ^ (u + 1) * V' tag u)) →
        ∀ tag, Env (item5RelativeOccurrenceRow (old.addressRemainderChange new (j + 2))
          (T.marked old new (j + 2) m) F (w tag) κ b t t)
          (ENNReal.ofReal (decay * cap tag * activity tag * G ^ (m + 1) * d)) := by
  obtain ⟨κ₀, hκ₀, hstep⟩ := Item5PrimitivePrefix.markedRemainder_inherited_env_of_predecessor_and_wick D
  refine ⟨κ₀, hκ₀, fun κ hκ hk => ?_⟩
  obtain ⟨A, hA, hA₁, hstep⟩ := hstep κ hκ hk
  have htrim : 0 < A.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hA₁)) hA
  refine ⟨A.toReal, htrim, ?_⟩
  intro P Q κWide τ b bWide ρ Cend Cz Cs c₁ cΓ M δ η q ℓ d B₀ Ctag₀ E ET K J m
    hP hQ hτ hrate hb h₁ hΓ hM hCs hδ hq hd hB₀ hE hET hsmall hzδ hℓ₀ hℓ hratio hdegree
    tags hTag F j hj hv birth hbirth B V hB hK hK₀ hKt hKB hKV
    old new s t T keep w N₀ N G cap V' activity U lam L Cb decay gap hU hLam hPlain hTagged
    hOrd hOrdMark hSide hChanged
  have root : (1 : ℝ) ≤ Real.sqrt (Real.sqrt 2) :=
    Real.le_sqrt_of_sq_le (by simp)
  have hwide : κ ≤ κWide :=
    (le_add_of_nonneg_right hτ).trans ((le_mul_of_one_le_right (add_nonneg hκ.le hτ) root).trans hrate)
  have hG : 0 ≤ G := by unfold G; positivity
  have hU₀ : 0 ≤ U := zero_le_one.trans (le_max_left ..)
  have hL : 0 ≤ L := add_nonneg ENNReal.toReal_nonneg zero_le_one
  have hCb : 0 ≤ Cb := zero_le_one.trans (le_max_left ..)
  have hCu := item5SourceUnaryCost_nonneg (b := b) hΓ.le
  have lawOld : SourceLaw old.initial := by
    cases birth
    · exact hP.2.2.1
    · exact hQ.2.2.1
  have lawNew : SourceLaw new.initial := hQ.2.2.1
  obtain ⟨hHistory, hSource, _⟩ :=
    P.toPrimitive.inheritedCursors_current Q.toPrimitive (j + 1) birth hbirth
  have hNewHistory : new.history (j + 1) = P.history (j + 1) := by
    have hle : birth.elim 0 Nat.succ ≤ j + 1 := by
      cases birth with
      | none => exact Nat.zero_le _
      | some k => exact Nat.succ_le_of_lt (hbirth k rfl)
    simp only [new, Item5PrimitivePrefix.replaceBefore, Nat.not_lt.mpr hle, ite_false, toPrimitive]
  have hz : ‖(new.history (j + 1)).2‖ ≤ 1 - (2 : ℝ) ^ (-(2 * ℓ)) := by
    rw [hNewHistory]
    exact (hP.2.2.2.2.2.2 (j + 1) hj).2.1.trans hratio
  obtain ⟨hBranch, hBranchTag⟩ := P.sourceWickBranch_env_of_admissible Q hP hκ.le hτ hrate
    hb h₁ hΓ hM hCs hδ hq hd hB₀ hE hET hsmall hzδ hdegree tags hTag F j hj birth hbirth
    B V hB hK hK₀ hKt hKB hKV hU hLam hOrd hOrdMark hSide hChanged
  have pred (tag : Bool) :
      N (old.addressRemainderChange new (j + 1)) (T.marked old new (j + 1)) tag m
        (cap tag * (activity tag * G ^ (m + 1) * d)) := by
    have h := hChanged tag m le_rfl
    rwa [show d * activity tag * G ^ (m + 1) * V' tag m =
        cap tag * (activity tag * G ^ (m + 1) * d) by simp only [V', ite_eq_left rfl]; ring] at h
  let forcing (tag : Bool) := if tag then Cb * E + U * L else L
  have branch (tag : Bool) :
      Env (item5RelativeOccurrenceRow (old.sourceWickAddresses new (j + 1) false)
        (T.wick old new (j + 1) false m) F (w tag) κ b s t)
        (ENNReal.ofReal ((Cb * δ * cap tag + forcing tag) * (activity tag * G ^ (m + 1) * d))) := by
    cases tag
    · have he : (Cb * δ * E + L) * G ^ (m + 1) * d =
          (Cb * δ * cap false + forcing false) * (activity false * G ^ (m + 1) * d) := by
        simp only [cap, forcing, activity, Bool.false_eq_true, ite_false, one_mul, mul_assoc]
      unfold L item5SourceAllocationCount at he
      with_reducible exact hBranch.of_le (fun _ _ => le_rfl) (le_of_eq (congrArg ENNReal.ofReal he))
    · have he : (Cb * δ * ET + Cb * E + U * L) * q * G ^ (m + 1) * d =
          (Cb * δ * cap true + forcing true) * (activity true * G ^ (m + 1) * d) := by
        simp only [cap, forcing, activity, ite_true, mul_assoc, ← add_assoc]
      unfold L item5SourceAllocationCount at he
      with_reducible exact hBranchTag.of_le (fun _ _ => le_rfl) (le_of_eq (congrArg ENNReal.ofReal he))
  intro tag
  let factor := activity tag * G ^ (m + 1) * d
  have hf : 0 ≤ factor := by
    have hact : 0 ≤ activity tag := by cases tag <;> simp [activity, hq]
    unfold factor
    positivity
  have hcap : 0 ≤ cap tag := by cases tag <;> simp [cap, hE, hET]
  have hforce : 0 ≤ forcing tag := by cases tag <;> simp only [forcing, Bool.false_eq_true, ite_true, ite_false] <;> positivity
  have hu := P.sourceWickUnary_env_of_admissible Q hP hκ.le hwide (zero_lt_one.trans_le hb)
    hsmall hdegree F τ m (keep tag) (j + 1) (Nat.succ_pos j) hj birth hbirth (pred tag)
  have hunary : Env (item5RelativeOccurrenceRow (old.sourceWickAddresses new (j + 1) true)
        (T.wick old new (j + 1) true m) F (w tag) κ b s t)
        (ENNReal.ofReal (item5SourceUnaryCost cΓ b * (cap tag * factor))) := by
    refine hu.of_le (fun _ _ => le_rfl) ?_
    rw [ENNReal.ofReal_mul hCu]
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_of_le_one_left hCu (pow_le_one₀ (by norm_num) (by norm_num))
  let carry := (2 : ℝ) ^ (-(15 / 16 : ℝ))
  have hcarry : 0 ≤ carry := by unfold carry; positivity
  have hout := hstep old new lawOld lawNew j hv hHistory hSource F m b ℓ (w tag)
    (zero_lt_one.trans_le hb) hℓ₀ hℓ hz _ _ _ (pred tag) hunary (branch tag)
  refine hout.of_le (fun _ _ => le_rfl) ?_
  have hbound : A.toReal * ((item5SourceUnaryCost cΓ b + Cb * δ) * cap tag + forcing tag) ≤
      gap * cap tag := by
    cases tag
    · exact hPlain
    · simpa only [cap, forcing, ite_true, ← add_assoc] using hTagged
  have hbranch : 0 ≤ (Cb * δ * cap tag + forcing tag) * factor := by positivity
  have hu₀ : 0 ≤ item5SourceUnaryCost cΓ b * (cap tag * factor) := by positivity
  rw [← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_mul hcarry,
    ← ENNReal.ofReal_add hu₀ hbranch, ← ENNReal.ofReal_mul htrim.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = carry * (cap tag * factor) +
        (A.toReal * ((item5SourceUnaryCost cΓ b + Cb * δ) * cap tag + forcing tag)) * factor := by ring
    _ ≤ carry * (cap tag * factor) + (gap * cap tag) * factor :=
      add_le_add_right (mul_le_mul_of_nonneg_right hbound hf) _
    _ = _ := by unfold gap factor decay carry; ring

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
