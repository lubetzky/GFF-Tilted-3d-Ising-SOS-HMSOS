-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalNativeSineVariation
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalRebase
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelPreparation
import TiltedIsing.Impl.RG.CommonSignedTreeMarksSinePrimitiveReserve
import TiltedIsing.Impl.RG.CommonSignedTreeMarksSharedShell
import Mathlib.Tactic

/-! # Native prescribed history and its primitive shell directions -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- Shell zero is the fixed folded top on every supplied history with
zero incoming ratio. At a positive shell only that shell's ratio enters
the old-unit pairing. -/
theorem chartTwoStartUnit_prescribedPair (D : InfraredShellData)
    (h : ℕ → JetFlowLocalVector × ℂ) (h₀ : (h 0).2 = 0) :
    (chartTwoStartUnitCandidate D).physicalItem4Pair h 0 = chartOldUnitPairingData 0 0 ∧
    ∀ k, (chartTwoStartUnitCandidate D).physicalItem4Pair h (k + 1) =
      chartOldUnitPairingData (k + 1) (h (k + 1)).2 := by
  let K := chartTwoStartUnitCandidate D
  let H : Hist 0 := fun i => h i.val
  have hz : KernelChart.z H = 0 := h₀
  have hζ : 1 + KernelChart.z H ≠ 0 := by rw [hz, add_zero]; exact one_ne_zero
  refine ⟨?_, fun k => chartTwoStartUnit_oldUnitPair_eq D (fun i => h i.val)⟩
  change K.pair H = chartOldUnitPairingData 0 0
  rw [← K.rescale_oldUnitPair H hζ, chartTwoStartUnit_oldUnitPair_eq, hz, add_zero]
  apply pairing_ext
  funext l m
  simp [rescalePairing]

/-- The native old-unit tangent in a supplied history direction.
The initial ratio is fixed, so its pairing derivative is zero. -/
noncomputable def chartTwoStartUnit_prescribedTangent
    (v : ℕ → JetFlowLocalVector × ℂ) (h : ℕ → JetFlowLocalVector × ℂ) :
    ℕ → JetKernelOneStepPairingData chartCellFermi
  | 0 => rescalePairing (chartOldUnitPairingData 0 0) 0
  | k + 1 => chartOldUnitPairingTangent (k + 1) (h (k + 1)).2 (v (k + 1)).2

/-- Simultaneous primitive controls for the actual native pairing,
its tangent in the given history direction, and its reverse correction.
Only the ratio change at the specified shell enters its tangent budget. -/
def ChartTwoStartUnitPrescribedPrimitive (D : InfraredShellData) (c₁ cΓ cap : ℝ) : Prop :=
  ∀ {κ : ℝ}, 0 ≤ κ → κ ≤ cap →
    ∀ (h v : ℕ → JetFlowLocalVector × ℂ), (h 0).2 = 0 → (v 0).2 = 0 →
    ∀ η : ℕ → ℝ, (∀ k, 0 < η k) → (∀ k, ‖(v k).2‖ ≤ η k) →
    let K := chartTwoStartUnitCandidate D
    let dg := chartTwoStartUnit_prescribedTangent v h
    let M := chartInnerLineRadius D
    (Nonempty (JetKernelTreeShellControl (K.physicalItem4Pair h 0) κ (infraredScale D 0) c₁ cΓ) ∧
      Nonempty (JetKernelTreeShellControl (dg 0) κ (infraredScale D 0) (η 0 * c₁) (η 0 * cΓ))) ∧
    (∀ k, ‖(h (k + 1)).2‖ ≤ 1 / 2 →
      Nonempty (SineBranchShellControl (K.physicalItem4Pair h (k + 1)) κ
        (infraredScale D (k + 1)) c₁ cΓ M) ∧
      Nonempty (SineBranchShellControl (dg (k + 1)) κ
        (infraredScale D (k + 1)) (η (k + 1) * c₁) (η (k + 1) * cΓ) M)) ∧
    ∀ (t c : ℂ), 0 < ‖c‖ →
      let u := h + t • v
      let e k := rescalePairing
        ((K.physicalItem4Pair u k).perturb ((K.physicalItem4Pair h k).perturb (dg k) t) (-1))
        (-c⁻¹)
      Nonempty (JetKernelTreeShellControl (e 0) κ (infraredScale D 0) c₁ cΓ) ∧
      ∀ k, ‖(h (k + 1)).2‖ ≤ 1 / 2 → ‖(u (k + 1)).2‖ ≤ 1 / 2 →
        ‖t * (v (k + 1)).2‖ ^ 2 ≤ ‖c‖ →
        Nonempty (SineBranchShellControl (e (k + 1)) κ (infraredScale D (k + 1)) c₁ cΓ M)

/-- The native top at zero ratio and the folded positive-shell Fourier
bounds can be used at the same rate and with the same budgets. -/
theorem chartTwoStartUnit_prescribedPrimitive_of_topControl (D : InfraredShellData)
    {κTop cTop gTop : ℝ} (hκTop : 0 < κTop)
    (hTop : ∀ v : JetFlowLocalVector, Nonempty (JetKernelTreeShellControl
      ((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (v, 0)))
      κTop (infraredScale D 0) cTop gTop)) :
    ∃ c₁ cΓ cap : ℝ, 0 < c₁ ∧ 0 < cΓ ∧ 0 < cap ∧
      ChartTwoStartUnitPrescribedPrimitive D c₁ cΓ cap := by
  obtain ⟨cB, gB, κB, hcB, hgB, hκB, hBase⟩ := chartTwoStartUnit_sineBranchShellControl D
  obtain ⟨cT, gT, κT, hcT, hgT, hκT, hTan⟩ :=
    chartOldUnitPairing_tangent_and_reverseControls D
  let c := max cTop (max cB cT)
  let g := max gTop (max gB gT)
  let cap := min κTop (min κB κT)
  have hc : 0 < c := hcB.trans_le ((le_max_left _ _).trans (le_max_right _ _))
  have hg : 0 < g := hgB.trans_le ((le_max_left _ _).trans (le_max_right _ _))
  have hcTc : cT ≤ c := (le_max_right _ _).trans (le_max_right _ _)
  have hgTg : gT ≤ g := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨c, g, cap, hc, hg, lt_min hκTop (lt_min hκB hκT), ?_⟩
  intro κ hκ hcap h v hh hv η hη hηv K dg M
  have hκB' := hcap.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκT' := hcap.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hp := chartTwoStartUnit_prescribedPair D h hh
  let v₀ : ℕ → JetFlowLocalVector × ℂ := fun _ => (0, 0)
  obtain ⟨S⟩ := hTop (0 : JetFlowLocalVector)
  have hS : K.physicalItem4Pair v₀ 0 = chartOldUnitPairingData 0 0 :=
    (chartTwoStartUnit_prescribedPair D v₀ rfl).1
  have top : JetKernelTreeShellControl (chartOldUnitPairingData 0 0) κ (infraredScale D 0) c g :=
    hS ▸ enlargePlainShellBudgets (S.lowerRate hκ (hcap.trans (min_le_left _ _)))
      (le_max_left _ _) (le_max_left _ _)
  refine ⟨⟨⟨hp.1.symm ▸ top⟩, ⟨rescalePairing_shellControl top 0 (η 0) (hη 0)
    (by simpa using (hη 0).le)⟩⟩, ?_, ?_⟩
  · intro k hz
    let H : Hist (k + 1) := fun i => h i.val
    obtain ⟨B⟩ := hBase hκ hκB' (Nat.zero_lt_succ k) H hz
    obtain ⟨T⟩ := (hTan hκ hκT' (Nat.zero_lt_succ k) hz (v (k + 1)).2 (η (k + 1))
      (hη (k + 1)) (hηv (k + 1))).1
    exact ⟨⟨B.enlargeBudgets ((le_max_left _ _).trans (le_max_right _ _))
        ((le_max_left _ _).trans (le_max_right _ _))⟩,
      ⟨T.enlargeBudgets (mul_le_mul_of_nonneg_left hcTc (hη (k + 1)).le)
        (mul_le_mul_of_nonneg_left hgTg (hη (k + 1)).le)⟩⟩
  · intro t a ha u e
    have hu : (u 0).2 = 0 := by
      change (h 0).2 + t * (v 0).2 = 0
      rw [hh, hv, mul_zero, add_zero]
    have hp' := chartTwoStartUnit_prescribedPair D u hu
    have he : e 0 = rescalePairing (chartOldUnitPairingData 0 0) 0 := by
      dsimp only [e, dg, chartTwoStartUnit_prescribedTangent]
      rw [hp.1, hp'.1]
      apply pairing_ext
      funext l m
      simp [rescalePairing, JetKernelOneStepPairingData.perturb]
    have hZero : JetKernelTreeShellControl (rescalePairing (chartOldUnitPairingData 0 0) 0)
        κ (infraredScale D 0) c g := by
      simpa only [one_mul] using rescalePairing_shellControl top 0 1 one_pos (by simp)
    refine ⟨?_, ?_⟩
    · rw [he]
      exact ⟨hZero⟩
    intro k hz hzu hSize
    obtain ⟨E⟩ :=
      (hTan hκ hκT' (Nat.zero_lt_succ k) hz (v (k + 1)).2 (η (k + 1)) (hη _) (hηv _)).2
        hzu ha hSize
    dsimp only [e, dg, chartTwoStartUnit_prescribedTangent]
    rw [hp.2, hp'.2]
    exact ⟨E.enlargeBudgets hcTc hgTg⟩

end TiltedIsing.Impl.Reference.GMT17Native
