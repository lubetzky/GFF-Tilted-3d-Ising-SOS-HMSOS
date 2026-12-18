-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeSourceFormulaBase
public import TiltedIsing.Impl.RG.MovingFirstIntegrationPhysical
public import TiltedIsing.Impl.RG.JetKernelInitialEmbedding
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletBulkNorm
import TiltedIsing.Impl.RG.JetKernelTreeNormedAlgebra

/-! # Norm budget for the compensated input of the bare shell -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- The anchored moving series and the local compensation together
control the input to the bare shell. The compensated and uncompensated
norms used to periodize at the matching scale are both finite
(the proof of Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMatchedDispersion.bareInputBudget_of_anchored
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {A : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ A.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ A.parameterRange} (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (member : ι) (sites : ℕ ≃ HexCoord) (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching)
    {δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ)
    (a c radius : {x : ℝ // 0 < x})
    (hp : ∀ ω ω', ω ≠ ω' → 2 * radius.val <
      momentumTorusDistance (M.infrared.shell.p ω) (M.infrared.shell.p ω'))
    (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q D L packing 1 sites member) a c ≠ ⊤)
    (ε : ConditionalRGDegreeParameter) (κ : {x : ℝ // 0 < x}) (ρ η : ℝ)
    (hρ : 0 ≤ ρ) (hρε : ρ ≤ ε.val⁻¹) (hη : 0 < η) (hreserve : 4 / ε.val ≤ c.val) :
    let p := M.infrared.shell.p
    let s := infraredScale M.infrared.shell 0
    let K := movingFirstStepSignedKernel Q D L packing 1 sites member
    let V := (movingFirstStepPhysicalInteraction Q L packing D member sites a c radius p hp hK).toJetKernel
    let coeff : JetLocalCoefficients :=
      { nu := fun ω => if ω = 0 then M.physical.y.1 else star M.physical.y.1
        slope := fun ω j =>
          let v := if j = 0 then M.physical.y.2.1 else M.physical.y.2.2
          if ω = 0 then v else -star v
        quartic := 0 }
    s ≤ 1 → 2 * κ.val * Real.sqrt s + η ≤ a.val →
    M.bulk.initialInteraction = V.add (JetKernel.localize p s coeff) →
    V.FiniteAt κ.val ρ s ∧ M.bulk.initialInteraction.FiniteAt κ.val ρ s ∧
    M.bulk.initialInteraction.normAt κ.val ρ s ≤
      ENNReal.ofReal (16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (s ^ 2)⁻¹) * anchoredKernelNorm K a c +
        ENNReal.ofReal ((6 * ρ ^ 2 + ρ ^ 4) * (coeff.magnitude : ℝ)) := by
  intro p s K V coeff hs₁ hmargin htied
  have hs : 0 < s := div_pos M.infrared.shell.dStar.property (by positivity)
  have hV := lastMode_movingPhysicalJet_normAt_le_anchored Q D member sites L packing a c radius
    p hp hK ε ⟨s, hs⟩ κ ρ η hs₁ hρ hρε hη hmargin hreserve
  have hfin : V.FiniteAt κ.val ρ s :=
    hV.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hK))
  refine ⟨hfin, htied.symm ▸ ?_, ?_⟩
  · exact hfin.add (JetKernel.localize_finiteAt p κ.val ρ s coeff) hs.le
  · rw [htied]
    exact (V.add_normAt_le _ κ.val ρ s hs.le).trans
      (add_le_add hV (JetKernel.localize_normAt_le p κ.val ρ s hs coeff))

end TiltedIsing.Impl.Transfer
