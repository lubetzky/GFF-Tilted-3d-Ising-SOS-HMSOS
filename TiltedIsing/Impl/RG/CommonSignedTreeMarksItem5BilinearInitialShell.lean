-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FieldInitialMarks
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FieldInitialSide

import Mathlib.Tactic

/-! # The weighted singleton bilinear at shell zero -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- The initial bilinear estimate on the actual chronological cutoff,
with the endpoint and primitive costs paid separately. The ordinary tag
and every selected connecting segment remain in the mass on the left. -/
theorem weightedBilinear_zero_le_of_admissible {b c₁ cΓ M ρ Cend : ℝ}
    (hb : 1 ≤ b) (h₁ : 0 ≤ c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hρ : 0 < ρ) (hCend : 0 ≤ Cend) (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {D : KernelChart} (P Q : Item5PrescribedExpansion D) (J : ℕ)
      (F : Item5Cutoff) (tags : Set (Option ℕ)) {κ κWide τ bWide δ q Cz Cs η aIn : ℝ}
      {a : ℕ → ℝ},
      0 ≤ κ → 0 ≤ τ → 12 * κ + 12 * τ ≤ κWide →
      (12 * κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide → b ≤ bWide →
      0 ≤ δ → δ ≤ 1 → 0 ≤ q → c₁ / cΓ * δ ≤ 1 → Cz * δ ^ 2 ≤ 1 / 96 →
      (Item5InputComponent.all.card : ℝ) * δ ≤ 1 →
      c₁ / cΓ * ((Item5InputComponent.all.card : ℝ) * δ) ≤ 1 →
      P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
      P.OrdinaryEndpointBudget κWide bWide J tags q →
      Q.OrdinaryEndpointBudget κWide bWide J tags q →
      let X := P.toPrimitive
      let Y := Q.toPrimitive
      let select (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ k ∈ ts, k ∈ tags
      ∀ (tag : Bool)
        (keep : ∀ o : Item5Observation, (Item5Observation.addressChronological X Y 0 o).Ix → Prop)
        (path : ∀ o : Item5Observation, (Item5Observation.addressChronological X Y 0 o).ConnectingSegments),
      (∀ o i, keep o i → select tag ((Item5Observation.addressChronological X Y 0 o).ordinaryEndpoints i)) →
      jointSectorMass (Item5Observation.kernel (fun o =>
        ((Item5Observation.addressChronological X Y 0 o).markedMass D F τ (keep o) (path o) : ℂ)) 2)
        κ b (infraredScale D.shell 1) 2 0 ≤
          ENNReal.ofReal (C * (if tag then q else 1) * (aIn + a 0)) := by
  obtain ⟨CN, hCN, numerator⟩ := sourceFieldMarksAtPin_zero_le_of_admissible hb h₁ hΓ hM hρ hCend hdegree 0
  obtain ⟨CO, hCO, oldSide⟩ := sourceFieldRowsAtPin_zero_le_of_admissible
    (Cend := Cend) hb h₁ hΓ hM hρ hdegree 0
  let C : ℝ := 6 * (Fintype.card (Fin 2 → JetLeg) : ℝ) * (96 / 95 * CN + (96 / 95) ^ 2 * CO)
  have hcard : 0 < (Fintype.card (Fin 2 → JetLeg) : ℝ) := by
    letI : Nonempty (Fin 2 → JetLeg) := ⟨fun _ => (0, JetMultiIndex.zero)⟩
    exact_mod_cast Fintype.card_pos (α := Fin 2 → JetLeg)
  refine ⟨C, mul_pos (mul_pos (by norm_num) hcard)
    (add_pos_of_pos_of_nonneg (mul_pos (by norm_num) hCN) (mul_nonneg (sq_nonneg _) hCO)), ?_⟩
  intro D P Q J F tags κ κWide τ bWide δ q Cz Cs η aIn a hκ hτ hwide hrate hbb hδ hδ₁ hq hsmall
    hz hδc hδlc hP hQ hDiff hPT hQT X Y select tag keep path hkeep
  let act : ℝ := if tag then q else 1
  have hact : 0 ≤ act := by cases tag <;> simp [act, hq]
  have hκ' : 0 ≤ 12 * κ := by positivity
  have h := P.weightedBilinear_le_of_pinnedFieldBounds Q hP hQ hDiff hz hκ (zero_lt_one.trans_le hb)
    hτ (mul_nonneg hCN.le hact) (mul_nonneg hCO hact) 0 (Nat.zero_le J) F (select tag)
  have hout := h (fun i u => ?_) (fun i hi u => ?_) keep path hkeep
  · refine hout.trans_eq (congrArg ENNReal.ofReal ?_)
    simp only [Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one]
    have ha : activities 0 (1 / 4) aIn a = aIn + a 0 := by simp [activities, memory]
    rw [ha]
    unfold C
    ring
  · have hi : ((i : Option (Fin 1)).map Fin.val).getD 0 ≤ 0 := by
      cases i with
      | none => exact le_rfl
      | some k => exact Nat.le_of_lt_succ k.isLt
    have hn := numerator P Q J F tags hκ' hτ hwide hrate hbb hδ hδ₁ hq hsmall hz hδc hδlc
      hP hQ hDiff hPT hQT (i.map Fin.val) hi tag u
    have hc : memory (1 / 4) 0 ((i.map Fin.val).getD 0) = 1 := by simp [memory]
    simpa only [Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one, hc, act] using
      (show _ ≤ ENNReal.ofReal (CN * act * (i.map Fin.val).elim aIn a) from by cases i <;> exact hn)
  · let R := P.replaceBefore Q 0
    have hR := oldSide R J F tags hκ' hτ hwide hrate hbb hδ hδ₁ hq hsmall
      (admissible_replaceBefore hP hQ 0) (ordinaryEndpointBudget_replaceBefore hPT hQT 0) tag u
    rw [show R.toPrimitive = X.replaceBefore Y 0 from toPrimitive_replaceBefore P Q 0] at hR
    simpa only [Option.elim, hi, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one, act] using hR

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
