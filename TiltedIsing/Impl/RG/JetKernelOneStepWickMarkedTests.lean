-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepWickColorSlice
public import TiltedIsing.Impl.RG.JetKernelOneStepRunningSlices
public import TiltedIsing.Impl.RG.JetKernelOneStepWickMarkedCoordinates
import Mathlib.Tactic

/-!
# Marked Wick tests for one complete input word

A frozen outside occurrence keeps its full label, including its
derivative order. Each internal loop supplies a splitting site and
flavor. The black and white rows share these data.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Data outside a single marked slot in a Wick matching. -/
inductive JetWickMarkedLeg (n : ℕ) where
  | retained (j : Fin n)
  | crossing (black : Bool) (outside : JetLeg × (ℤ × ℤ))
  | splitBlack (w : Fin 2) (site : ℤ × ℤ)
  | splitWhite (w : Fin 2) (site : ℤ × ℤ)

section
variable {R : ℝ} {n : ℕ} {f : Fin 2 → ℂ → ℂ}

/-- Turn the retained, crossing, and two split-loop rows into actual
spectral tests. The empty flavor sectors are represented by zero tests. -/
@[expose] noncomputable def JetWickMarkedLeg.low
    (slices : JetShellSlicesAt R f) (φ : JetLowFamily R n)
    (row : JetWickMarkedLeg n) (α : Fin 4) : JetLowFunction R α :=
  match row with
  | .retained j => φ j α
  | .crossing black (β, y) =>
    if (α.val % 2 = 0 ↔ black = true) then (slices α β.1 β.2 y).choose
    else jetShellZeroLow R α
  | .splitBlack w y =>
    if h : jetBlackLabel w = α then h ▸ jetShellBallSlice R (jetBlackLabel w) (jetShellSite y)
    else jetShellZeroLow R α
  | .splitWhite w y => (slices α (jetBlackLabel w) JetMultiIndex.zero y).choose

/-- Each row inserts exactly the Wick factor at a marked slot, for
every derivative label of the same low test. The split Black and White
rows fix the loop flavor before the marked label sums. -/
theorem JetWickMarkedLeg.low_jet
    (slices : JetShellSlicesAt R f) (φ : JetLowFamily R n)
    (row : JetWickMarkedLeg n) (a : JetLeg) (x : ℤ × ℤ) :
    ((row.low slices φ a.1).jet a.2).value (jetShellSite x) =
    match row with
    | .retained j => φ.jetValue j a x
    | .crossing black b =>
      if black then jetKernelOneStepShellPairing (jetShellMultiplierJets f) (a, x) b
      else jetKernelOneStepShellPairing (jetShellMultiplierJets f) b (a, x)
    | .splitBlack w y =>
      if jetBlackLabel w = a.1 then
        ((jetShellBallSlice R (jetBlackLabel w) (jetShellSite y)).jet a.2).value
          (jetShellSite x)
      else 0
    | .splitWhite w y =>
      if a.1 = jetWhiteLabel w then
        jetShellMultiplierJets f JetMultiIndex.zero a.2 w (y - x)
      else 0 := by
  cases row with
  | retained j => rfl
  | crossing black b =>
    have ha : a.1.val % 2 = 0 ∨ a.1.val % 2 = 1 := by omega
    cases black <;> rcases ha with h | h <;>
      simp [low, h]
    all_goals first
      | simpa [h] using (slices a.1 b.1.1 b.1.2 b.2).choose_spec.1 a.2 x
      | simp [jetKernelOneStepShellPairing, h]
  | splitBlack w y =>
    simp only [low]
    split_ifs with h
    · obtain ⟨α, m⟩ := a
      dsimp only at h
      subst α
      rfl
    · exact jetShellZeroLow_jet _ _ _ _
  | splitWhite w y =>
    rw [low, (slices a.1 (jetBlackLabel w) JetMultiIndex.zero y).choose_spec.1]
    obtain ⟨α, m⟩ := a
    fin_cases α <;> fin_cases w <;>
      simp [jetKernelOneStepShellPairing, jetBlackLabel, jetWhiteLabel, infraredLabelFlavor]

/-- A retained anchor or a crossing row gives a summable occurrence.
A white split row is summable as well. -/
theorem JetWickMarkedLeg.low_summable
    (slices : JetShellSlicesAt R f) (φ : JetLowFamily R n)
    (row : JetWickMarkedLeg n)
    (h : match row with
      | .retained j => ∀ a, Summable (fun x => ‖φ.jetValue j a x‖)
      | .crossing .. | .splitWhite .. => True
      | .splitBlack .. => False)
    (a : JetLeg) :
    Summable (fun x => ‖((row.low slices φ a.1).jet a.2).value (jetShellSite x)‖) := by
  cases row with
  | retained j => exact h a
  | crossing black b =>
    rcases b with ⟨⟨β, m⟩, y⟩
    by_cases hb : a.1.val % 2 = 0 ↔ black = true
    · simpa only [low, ite_eq_left hb] using (slices a.1 β m y).choose_spec.2 a.2
    · simp only [low, ite_eq_right hb, jetShellZeroLow_jet, norm_zero, summable_zero]
  | splitBlack w y => exact False.elim h
  | splitWhite w y =>
    exact (slices a.1 (jetBlackLabel w) JetMultiIndex.zero y).choose_spec.2 a.2

/-- The marked test family retains every occurrence in its original
order and carries the canonical color mask on every derivative. -/
@[expose] noncomputable def jetWickMarkedTest
    (slices : JetShellSlicesAt R f) (φ : JetLowFamily R n)
    {s : ℕ} (d : JetKernelOneStepColorDatum s) (i : Fin s)
    (rows : Fin (d.family.words i).length → JetWickMarkedLeg n) :
    JetLowFamily R (d.family.words i).length :=
  JetLowFamily.restrictLabels (fun j => (rows j).low slices φ)
    (fun t α => α.val % 2 = 0 ↔ d.color i (Fin.cast (d.length i) t) = true)

/-- The marked color mask transfers to the full product of row tests. -/
theorem jetWickMarkedTest_mul_product
    (slices : JetShellSlicesAt R f) (φ : JetLowFamily R n)
    {s : ℕ} (d : JetKernelOneStepColorDatum s) (i : Fin s)
    (rows : Fin (d.family.words i).length → JetWickMarkedLeg n)
    (a : Fin (d.family.words i).length → JetLeg)
    (x : Fin (d.family.words i).length → ℤ × ℤ) (u : ℂ) :
    (if d.mask i a then u else 0) *
      (∏ j, (((rows j).low slices φ (a j).1).jet (a j).2).value (jetShellSite (x j))) =
        u * ∏ j, (jetWickMarkedTest slices φ d i rows).jetValue j (a j) (x j) :=
  d.mask_mul_jetProduct i (fun j => (rows j).low slices φ) a x u

/-- The canonical mask preserves the chosen summable occurrence of
the marked family. -/
theorem jetWickMarkedTest_summable
    (slices : JetShellSlicesAt R f) (φ : JetLowFamily R n)
    {s : ℕ} (d : JetKernelOneStepColorDatum s) (i : Fin s)
    (rows : Fin (d.family.words i).length → JetWickMarkedLeg n)
    (j : Fin (d.family.words i).length)
    (h : match rows j with
      | .retained k => ∀ a, Summable (fun x => ‖φ.jetValue k a x‖)
      | .crossing .. | .splitWhite .. => True
      | .splitBlack .. => False) :
    ∀ a, Summable (fun x => ‖(jetWickMarkedTest slices φ d i rows).jetValue j a x‖) :=
  JetLowFamily.restrictLabels_summable _ _ j ((rows j).low_summable slices φ h)

end

end TiltedIsing.Impl.RG
