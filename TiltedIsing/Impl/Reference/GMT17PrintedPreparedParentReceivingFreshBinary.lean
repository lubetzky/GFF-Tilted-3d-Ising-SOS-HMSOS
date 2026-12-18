-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePreparedParentQuarticVertex
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSampledFastEntry
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSampledFast
import TiltedIsing.Impl.RG.JetKernelLowTranslation
import Mathlib.Tactic

/-! # Signed white-slot sampling for a pair of fresh quartics -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- Two independent white offsets of one fresh quartic, with the two
black positions pinned at the common vertex anchor. -/
@[expose] noncomputable def preparedParentFreshWhiteRow
    (D : InfraredShellData) (j : ℕ) (w : ℂ) (t : Position)
    (φ : JetLowFunction (chartCellSamplingRadius D j) 1)
    (ψ : JetLowFunction (chartCellSamplingRadius D j) 3) (xy : Position × Position) : ℂ :=
  (preparedParentPrintedQuarticKernel D j w).value 4 jetQuarticWord
    (preparedParentCarryTuple xy).val *
    (φ.value (jetShellSite (t - xy.1)) * ψ.value (jetShellSite (t - xy.2)))

/-- At fixed black anchors the two signed white-offset sums for a
binary parent can be performed together. Each attachment can be a
retained field or the white end of a fast line with fixed black end. -/
theorem printedPreparedFreshBinary_whiteRows_hasSum
    (D : InfraredShellData) (j : ℕ) (w₀ w₁ : ℂ) (t₀ t₁ : Position)
    (φ₀ φ₁ : JetLowFunction (chartCellSamplingRadius D j) 1)
    (ψ₀ ψ₁ : JetLowFunction (chartCellSamplingRadius D j) 3) :
    let A := preparedParentFreshWhiteRow D j w₀ t₀ φ₀ ψ₀
    let B := preparedParentFreshWhiteRow D j w₁ t₁ φ₁ ψ₁
    let x₀ := jetShellSite t₀ + preparedParentCarryWhiteOffset
    let x₁ := jetShellSite t₁ + preparedParentCarryWhiteOffset
    HasSum (fun u : (Position × Position) × (Position × Position) => A u.1 * B u.2)
      ((w₀ / 2 * (φ₀.value x₀ * ψ₀.value x₀)) *
        (w₁ / 2 * (φ₁.value x₁ * ψ₁.value x₁))) := by
  intro A B x₀ x₁
  have hA := preparedParentPrintedQuarticKernel_hasSum_whitePair D j le_rfl w₀ t₀ φ₀ ψ₀
  have hB := preparedParentPrintedQuarticKernel_hasSum_whitePair D j le_rfl w₁ t₁ φ₁ ψ₁
  change HasSum A _ at hA
  change HasSum B _ at hB
  apply hA.mul hB
  apply Summable.of_norm
  simpa only [norm_mul] using
    hA.summable.norm.mul_of_nonneg hB.summable.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)

private noncomputable def freshWhiteFast (D : InfraredShellData) (j : ℕ) (hj : 1 ≤ j)
    (h : Hist j) (hz : ‖KernelChart.z h‖ < 1) (ω : Fin 2) (u : Position) :
    JetLowFunction (chartCellSamplingRadius D j) (jetWhiteLabel ω) :=
  (fastLow D j hj (KernelChart.z h) hz ω (jetWhiteLabel ω)).translate (-jetShellSite u)

private theorem freshWhiteFast_value (D : InfraredShellData) (j : ℕ) (hj : 1 ≤ j)
    (h : Hist j) (hz : ‖KernelChart.z h‖ < 1) (ω : Fin 2) (u : Position) (x : ℂ) :
    (freshWhiteFast D j hj h hz ω u).value x =
      chartOrientedFourierLine j (KernelChart.z h) ω
        ((jetShellSite u).re - x.re, (jetShellSite u).im - x.im) := by
  have hs : jetLabelSign (jetWhiteLabel ω) = -1 := by fin_cases ω <;> rfl
  rw [freshWhiteFast, JetLowFunction.translate_value, fastLow_value, hs]
  congr 1
  apply Prod.ext <;> simp <;> ring

private theorem freshWhiteFast_at_integer (D : InfraredShellData) (j : ℕ) (hj : 1 ≤ j)
    (h : Hist j) (hz : ‖KernelChart.z h‖ < 1) (ω : Fin 2) (u v : Position) :
    (freshWhiteFast D j hj h hz ω u).value (jetShellSite v) =
      ((chartTwoStartUnitCandidate D).pair h).value
        (chartZeroJetSite (jetBlackLabel ω) u) (chartZeroJetSite (jetWhiteLabel ω) v) := by
  rw [freshWhiteFast_value]
  have ha : (jetBlackLabel ω).val % 2 = 0 := by fin_cases ω <;> rfl
  have hb : (jetWhiteLabel ω).val % 2 = 1 := by fin_cases ω <;> rfl
  have hc : infraredLabelFlavor (jetBlackLabel ω) = ω := by fin_cases ω <;> rfl
  have hd : infraredLabelFlavor (jetWhiteLabel ω) = ω := by fin_cases ω <;> rfl
  change _ = ((chartCellCandidate D).pair h).value
    ((jetBlackLabel ω, JetMultiIndex.zero), u) ((jetWhiteLabel ω, JetMultiIndex.zero), v)
  rw [preparedParentCellFastPairing_eq D h hz _ _ ha hb, hc, hd, ite_eq_left rfl]
  rfl

private theorem freshWhiteFast_at_evenStart (D : InfraredShellData) (j : ℕ) (hj : 1 ≤ j)
    (h : Hist j) (hz : ‖KernelChart.z h‖ < 1) (ω : Fin 2) (u v : Position) :
    (freshWhiteFast D j hj h hz ω u).value (jetShellSite v + preparedParentCarryWhiteOffset) =
      chartChargeFourierLine j (KernelChart.z h) (jetBlackLabel ω) (jetWhiteLabel ω)
        (chartCellDisplacement u) (chartCellDisplacement v) := by
  rw [freshWhiteFast_value]
  have ha : (jetBlackLabel ω).val % 2 = 0 := by fin_cases ω <;> rfl
  have hb : (jetWhiteLabel ω).val % 2 = 1 := by fin_cases ω <;> rfl
  have hc : infraredLabelFlavor (jetBlackLabel ω) = ω := by fin_cases ω <;> rfl
  have hd : infraredLabelFlavor (jetWhiteLabel ω) = ω := by fin_cases ω <;> rfl
  rw [chartChargeFourierLine]
  simp only [ha, hb, hc, hd, and_self, ite_true]
  congr 1
  fin_cases ω <;> apply Prod.ext <;>
    simp [jetShellSite, preparedParentCarryWhiteOffset, chartChargeCoordinate,
      chartCellDisplacement, chartCellMomentum, jetBlackLabel, jetWhiteLabel] <;> ring

/-- For the crossed two-line quartic row the actual chart pairings
are inside the two offset sums. Summing those offsets restores the
printed oriented fast entries at the original even sites, together
with the two uncontracted white packets. -/
theorem printedPreparedFreshBinary_crossedWhite_hasSum
    (D : InfraredShellData) (j : ℕ) (hj : 1 ≤ j) (h : Hist j)
    (hz : ‖KernelChart.z h‖ < 1) (w₀ w₁ : ℂ) (t₀ t₁ : Position)
    (φ : JetLowFunction (chartCellSamplingRadius D j) 1)
    (ψ : JetLowFunction (chartCellSamplingRadius D j) 3) :
    let K₀ := preparedParentPrintedQuarticKernel D j w₀
    let K₁ := preparedParentPrintedQuarticKernel D j w₁
    let g := ((chartTwoStartUnitCandidate D).pair h).value
    let x₀ := chartCellDisplacement t₀
    let x₁ := chartCellDisplacement t₁
    let f (a b : Position × Position) :=
      (K₀.value 4 jetQuarticWord (preparedParentCarryTuple a).val *
        (g (chartZeroJetSite 0 t₁) (chartZeroJetSite 1 (t₀ - a.1)) *
          ψ.value (jetShellSite (t₀ - a.2)))) *
      (K₁.value 4 jetQuarticWord (preparedParentCarryTuple b).val *
        (φ.value (jetShellSite (t₁ - b.1)) *
          g (chartZeroJetSite 2 t₀) (chartZeroJetSite 3 (t₁ - b.2))))
    HasSum (fun u : (Position × Position) × (Position × Position) => f u.1 u.2)
      ((w₀ / 2 * (chartChargeFourierLine j (KernelChart.z h) 0 1 x₁ x₀ *
        ψ.value (jetShellSite t₀ + preparedParentCarryWhiteOffset))) *
      (w₁ / 2 * (φ.value (jetShellSite t₁ + preparedParentCarryWhiteOffset) *
        chartChargeFourierLine j (KernelChart.z h) 2 3 x₀ x₁))) := by
  intro K₀ K₁ g x₀ x₁ f
  let L₀ : JetLowFunction (chartCellSamplingRadius D j) 1 := freshWhiteFast D j hj h hz 0 t₁
  let L₁ : JetLowFunction (chartCellSamplingRadius D j) 3 := freshWhiteFast D j hj h hz 1 t₀
  have H := printedPreparedFreshBinary_whiteRows_hasSum D j w₀ w₁ t₀ t₁ L₀ φ ψ L₁
  have h₀ : L₀.value (jetShellSite t₀ + preparedParentCarryWhiteOffset) =
      chartChargeFourierLine j (KernelChart.z h) 0 1 x₁ x₀ :=
    freshWhiteFast_at_evenStart D j hj h hz 0 t₁ t₀
  have h₁ : L₁.value (jetShellSite t₁ + preparedParentCarryWhiteOffset) =
      chartChargeFourierLine j (KernelChart.z h) 2 3 x₀ x₁ :=
    freshWhiteFast_at_evenStart D j hj h hz 1 t₀ t₁
  dsimp only at H
  rw [h₀, h₁] at H
  refine H.congr_fun fun u => ?_
  have hv₀ : L₀.value (jetShellSite (t₀ - u.1.1)) =
      g (chartZeroJetSite 0 t₁) (chartZeroJetSite 1 (t₀ - u.1.1)) :=
    freshWhiteFast_at_integer D j hj h hz 0 t₁ _
  have hv₁ : L₁.value (jetShellSite (t₁ - u.2.2)) =
      g (chartZeroJetSite 2 t₀) (chartZeroJetSite 3 (t₁ - u.2.2)) :=
    freshWhiteFast_at_integer D j hj h hz 1 t₀ _
  dsimp only [preparedParentFreshWhiteRow, f, K₀, K₁]
  rw [hv₀, hv₁]

end TiltedIsing.Impl.Reference.GMT17Printed
