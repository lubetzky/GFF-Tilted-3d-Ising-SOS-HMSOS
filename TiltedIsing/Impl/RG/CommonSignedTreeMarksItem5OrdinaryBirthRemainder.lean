-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthLocal
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Prescribed

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryInheritedStep
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CovarianceBirthBudget
import Mathlib.Tactic

/-! # The ordinary birth through its actual remainder columns -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- The fixed ordinary trim prices the two carry contributions at
a primitive birth. The only fresh terms still to be priced in this
inequality are the two Wick sums. The same bound handles both tag
classes, including zero tagged activity. -/
theorem addressRemainderChange_ordinary_birth_le_of_predecessor
    (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ Ctrim : ℝ, 0 < Ctrim ∧ ∀ b : ℝ, 1 ≤ b →
        ∃ Clocal : ℝ, 0 < Clocal ∧
        ∀ (P Q : Item5PrescribedExpansion D) (j J : ℕ), j ≤ J →
        D.sampler.Valid D.shell (j + 1) →
        ∀ (F : Item5Cutoff) (τ : ℝ) (tags : Set (Option ℕ))
          {κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η aIn B q : ℝ} {a : ℕ → ℝ},
        0 ≤ δ → δ ≤ 1 → 0 ≤ q → 0 ≤ B → Cz * δ ^ 2 ≤ 1 / 96 →
        P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
        Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
        P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
        let X := P.toPrimitive.replaceBefore Q.toPrimitive j
        let Y := P.toPrimitive.replaceBefore Q.toPrimitive (j + 1)
        let s := infraredScale D.shell j
        let t := infraredScale D.shell (j + 1)
        let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ k ∈ ts, k ∈ tags
        let w tag := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
        ∀ tag,
          Item5OrdinaryRow.mass (fun r => (X.addressRemainder j r.slot).cutoffMass F (w tag))
            κ b s s ≤ ENNReal.ofReal (B * (if tag then q else δ)) →
          Item5OrdinaryRow.mass
            (fun r => (X.addressRemainderChange Y (j + 1) r.slot).cutoffMass F (w tag)) κ b t t ≤
            ENNReal.ofReal ((6 * Ctrim * B + Clocal) * (if tag then q else 1) * a j) +
              ENNReal.ofReal Ctrim *
                (X.ordinaryWickMarkMass Y F j true κ b τ (keep tag) +
                  X.ordinaryWickMarkMass Y F j false κ b τ (keep tag)) := by
  obtain ⟨capT, hcapT, hTrim⟩ := Item5OrdinaryTrimAddress.summedProbeMass_bound D
  have hLocal :
      ∃ capL : ℝ, 0 < capL ∧ ∀ κ : ℝ, 0 < κ → κ ≤ capL →
        ∀ b : ℝ, 1 ≤ b →
        ∃ C : ℝ, 0 < C ∧ ∀ (X Y : Item5PrimitivePrefix D) (j : ℕ) (F : Item5Cutoff)
          (keep : List (Option ℕ) → Prop) (a : ℝ),
          0 ≤ a → (X.history 0).2 = 0 → (Y.history 0).2 = 0 →
          ‖(X.history j).2‖ ≤ 1 / 96 → ‖(Y.history j).2‖ ≤ 1 / 96 →
          ‖(X.history j).1‖ ≤ 1 →
          ‖(Y.history j).1 - (X.history j).1‖ ≤ a →
          ‖(Y.history j).2 - (X.history j).2‖ ≤ a →
          D.sampler.Valid D.shell (j + 1) →
          let t := infraredScale D.shell (j + 1)
          Item5OrdinaryRow.mass (Item5OrdinaryTrimAddress.probeMass D F.1 j
            (X.ordinaryLocalBirthMass Y j keep)) κ b t t ≤
            if keep [] then ENNReal.ofReal (C * a) else 0 := by
    cases hD : D.loc
    · refine ⟨1, by norm_num, fun _ _ _ _ _ => ⟨1, by norm_num, ?_⟩⟩
      intro X Y j F keep a _ hx hy _ _ _ _ _ _ t
      simp only [X.ordinaryLocalBirthMass_taylor_probe_eq_zero Y hD hx hy,
        Item5OrdinaryRow.mass, mul_zero, ite_self, tsum_zero, zero_le]
    · exact Item5PrimitivePrefix.ordinaryLocalBirthMass_sine_probe_le_of_activity hD
  obtain ⟨capL, hcapL, hLocal⟩ := hLocal
  refine ⟨min capT capL, lt_min hcapT hcapL, fun κ hκ hk => ?_⟩
  obtain ⟨Ctrim, hCtrim, hTrim⟩ := hTrim κ hκ (hk.trans (min_le_left ..))
  refine ⟨Ctrim, hCtrim, fun b hb => ?_⟩
  obtain ⟨Clocal, hClocal, hLocal⟩ := hLocal κ hκ (hk.trans (min_le_right ..)) b hb
  refine ⟨Clocal, hClocal, ?_⟩
  intro P Q j J hj hv F τ tags κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η aIn B q a
    hδ hδ₁ hq hB hsmall hP hQ hDiff X Y s t keep w tag hPred
  have hXj : X.history j = P.history j := ite_eq_right (Nat.lt_irrefl _)
  have hYj : Y.history j = Q.history j := ite_eq_left (Nat.lt_succ_self _)
  have hx₀ : (X.history 0).2 = 0 := by
    by_cases h : 0 < j
    · exact (congrArg Prod.snd (ite_eq_left h)).trans hQ.1
    · exact (congrArg Prod.snd (ite_eq_right h)).trans hP.1
  have hy₀ : (Y.history 0).2 = 0 := by
    change (if 0 < j + 1 then Q.history 0 else P.history 0).2 = 0
    rw [ite_eq_left (Nat.zero_lt_succ j)]
    exact hQ.1
  have hx : ‖(X.history j).2‖ ≤ 1 / 96 := by
    rw [hXj]
    exact (hP.2.2.2.2.2.2 j hj).2.1.trans hsmall
  have hy : ‖(Y.history j).2‖ ≤ 1 / 96 := by
    rw [hYj]
    exact (hQ.2.2.2.2.2.2 j hj).2.1.trans hsmall
  have hxl : ‖(X.history j).1‖ ≤ 1 := by
    rw [hXj]
    exact (hP.2.2.2.2.2.2 j hj).1.trans hδ₁
  have ha : 0 ≤ a j := (hDiff.2.2.2 j hj).1
  have hdiff := (hDiff.2.2.2 j hj).2.1
  have hcd : ‖(Y.history j).1 - (X.history j).1‖ ≤ a j := by
    rw [hXj, hYj, norm_sub_rev]
    linarith only [hdiff, norm_nonneg ((P.history j).2 - (Q.history j).2),
      norm_nonneg (P.outgoing j - Q.outgoing j)]
  have hzd : ‖(Y.history j).2 - (X.history j).2‖ ≤ a j := by
    rw [hXj, hYj, norm_sub_rev]
    linarith only [hdiff, norm_nonneg ((P.history j).1 - (Q.history j).1),
      norm_nonneg (P.outgoing j - Q.outgoing j)]
  have hInv {z : ℂ} (hz : ‖z‖ ≤ 1 / 96) : 1 + z ≠ 0 ∧ ‖(1 + z)⁻¹‖ ≤ 4 / 3 := by
    have hlo := (ratio_norm_bounds hz).1
    have hp : 0 < ‖1 + z‖ := (by norm_num : (0 : ℝ) < 95 / 96).trans_le hlo
    refine ⟨norm_pos_iff.mp hp, ?_⟩
    rw [norm_inv, inv_le_iff_one_le_mul₀ hp]
    linarith
  obtain ⟨hX, hiX⟩ := hInv hx
  obtain ⟨hY, hiY⟩ := hInv hy
  let R := X.ordinaryRatioBirthMass Y j F (w tag)
  let L := X.ordinaryLocalBirthMass Y j (keep tag)
  let W (r : Item5OrdinaryRow) :=
    (X.addressFieldMarks Y j r.slot (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j)).cutoffMass F (w tag)
  let probe := Item5OrdinaryTrimAddress.probeMass D F.1 j
  have hrow (r : Item5OrdinaryRow) :
      (X.addressRemainderChange Y (j + 1) r.slot).cutoffMass F (w tag) =
        probe R r + probe L r + probe W r := by
    rw [X.addressRemainderChange_succ_ordinary_cutoffMass Y]
    have he : (fun i : Item5OrdinaryRow =>
        (X.addressFieldChange Y j i.slot (X.addressRemainder j) (Y.addressRemainder j)
          (X.addressRemainderChange Y j)).cutoffMass F (w tag)) =
        fun i => (R i + L i) + W i :=
      funext (P.toPrimitive.addressFieldChange_ordinary_birth_cutoffMass Q.toPrimitive j F τ (keep tag))
    rw [he, ordinaryProbeMass_add, ordinaryProbeMass_add]
  have hR := X.ordinaryRatioBirthMass_le_of_inverseBounds Y j F (w tag) (κ := κ)
    (zero_le_one.trans hb) hX hY hiX hiY
  let act := if tag then q else 1
  have hact : 0 ≤ act := by cases tag <;> simp [act, hq]
  have hpred' : Item5OrdinaryRow.mass (fun r => (X.addressRemainder j r.slot).cutoffMass F (w tag))
      κ b s s ≤ ENNReal.ofReal (B * act) := by
    refine hPred.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hB))
    cases tag <;> simp [act, hδ₁]
  have hRout : Item5OrdinaryRow.mass (probe R) κ b t t ≤
      ENNReal.ofReal (6 * Ctrim * B * act * a j) := by
    refine (hTrim b hb j hv F.1 R).trans ((mul_le_mul_right hR _).trans ?_)
    refine le_trans (mul_le_mul_right (mul_le_mul'
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hzd (by norm_num))) hpred') _) ?_
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 6 * a j), ← ENNReal.ofReal_mul hCtrim.le]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  have hLout : Item5OrdinaryRow.mass (probe L) κ b t t ≤
      ENNReal.ofReal (Clocal * act * a j) := by
    refine (hLocal X Y j F (keep tag) (a j) ha hx₀ hy₀ hx hy hxl hcd hzd hv).trans ?_
    cases tag with
    | false => simp [keep, act]
    | true => simp [keep]
  rw [funext hrow, Item5OrdinaryRow.mass_add, Item5OrdinaryRow.mass_add]
  rw [X.ordinaryWickMarkMass_add_eq Y F j κ b τ (keep tag)]
  refine add_le_add ((add_le_add hRout hLout).trans_eq ?_) (hTrim b hb j hv F.1 W)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact congrArg ENNReal.ofReal (by ring)

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
