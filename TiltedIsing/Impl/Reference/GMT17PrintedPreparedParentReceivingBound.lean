-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticTest
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentDepthMass
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentDepthMass
import all TiltedIsing.Impl.Reference.GMT17NativePreparedParentCarryTrim
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelPreparation
import Mathlib.Tactic

/-! # The printed irrelevant representative in the joined receiving norm -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- The complete irrelevant child on its original raw contraction
address. The two-leg correction and the negative quartic carry mark
both use jets of that same raw kernel. -/
@[expose] noncomputable def printedPreparedReceivingRepresentative
    (D : InfraredShellData) (l : ℕ) (K : JetKernel chartCellFermi) : JetKernel chartCellFermi :=
  ((((chartTwoStartUnitCandidate D).rem l K).add
    (preparedParentInheritedQuarticMark D l K)).add (printedPreparedQuadraticCorrection D l K))

/-- The negative inherited quartic mark changes only the quartic
test. The two-leg identity is therefore the one of the full prepared
child, with the same two-leg test family. -/
theorem printedPreparedReceivingRepresentative_lowForm_quadratic
    (D : InfraredShellData) (l : ℕ) (K : JetKernel chartCellFermi) {R : ℝ}
    (φ : JetLowFamily R 2) :
    (printedPreparedReceivingRepresentative D l K).lowForm 0 φ =
      (((chartTwoStartUnitCandidate D).rem l K).add
        (printedPreparedQuadraticCorrection D l K)).lowForm 0 φ := by
  have h : (preparedParentInheritedQuarticMark D l K).value 2 = 0 :=
    trim_quadratic_zero_of_value_zero _ (carryKernel_quadratic_zero _ _) D l
  simp only [printedPreparedReceivingRepresentative, JetKernel.lowForm, JetKernel.add,
    Nat.zero_add, h, Pi.zero_apply, add_zero]

/-- Uniform receiving mass of the irrelevant prepared child.
The degree reserve and shell are quantified after the bound. -/
theorem printedPreparedReceivingRepresentative_joinedNormAt_le (D : InfraredShellData) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ B : ℝ, 0 < B ∧ ∀ (b : ℝ), 1 ≤ b → ∀ (j : ℕ) (K : JetKernel chartCellFermi),
        let s := infraredScale D j
        let t := infraredScale D (j + 1)
        let N := (wickJoinedReweight K κ s).pretrimNorm κ b s
        let Q := printedPreparedReceivingRepresentative D (j + 1) K
        let v := K.localReadout t
        let J := preparedParentPrintedQuadraticStencil D (j + 1)
          (fun w => (t : ℂ) * v.nu w) v.slope
        N < ⊤ → Q.IsIrrelevant ∧ wickJoinedNormAt Q κ b t ≤ ENNReal.ofReal B * N ∧
          ∀ (φ : JetLowFamily (chartCellSamplingRadius D (j + 1)) 2), φ.SummableFirst →
            Q.lowForm 0 φ = K.lowForm 0 φ - J.lowForm 0 φ := by
  let A := chartTwoStartUnitCandidate D
  obtain ⟨c₁, hc₁, htrim⟩ := A.sineRem_joinedNormAt_le_joinedPretrim_of_finiteAt rfl
  obtain ⟨c₂, C₂, hc₂, hC₂, hquartic⟩ := preparedParentInheritedQuarticRem_joinedMass_of_rawMass
  obtain ⟨c₃, hc₃, hquad⟩ := printedPreparedReceivingQuadratic D
  let cap := min c₁ (min c₂ c₃)
  refine ⟨cap, lt_min hc₁ (lt_min hc₂ hc₃), ?_⟩
  intro κ hκ hm
  obtain ⟨C₁, hC₁, htrim⟩ := htrim κ hκ (hm.trans (min_le_left _ _))
  have hκ₂ : κ ≤ c₂ := hm.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨C₃, hC₃, hquad⟩ := hquad κ hκ (hm.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨C₁ + C₂ + C₃, by positivity, ?_⟩
  intro b hb j K s t N Q v J hN
  have h := hquad b hb j K hN
  refine ⟨((A.rem_isIrrelevant (j + 1) K).add
    (@JetKernel.trim_isIrrelevant chartCellSampler _ _ D (j + 1))).add h.1, ?_, ?_⟩
  · exact receivingPreparation_bound D hκ hb hC₁.le hC₂.le hC₃.le (htrim b hb)
      (hquartic hκ.le hκ₂ D) (fun j K hN => (hquad b hb j K hN).2.1) j K hN
  · intro φ hφ
    exact (printedPreparedReceivingRepresentative_lowForm_quadratic D (j + 1) K φ).trans
      (h.2.2 φ hφ)

end TiltedIsing.Impl.Reference.GMT17Printed
