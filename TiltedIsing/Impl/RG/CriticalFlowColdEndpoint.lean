-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowMatchingTrim
public import TiltedIsing.Impl.RG.CriticalFlowMatchingMemberEndpoint
public import TiltedIsing.Impl.RG.CriticalFlowMatchingReality
import TiltedIsing.Impl.RG.MatchedBulkFlowMatchedJets
import Mathlib.Tactic

/-! # Readout budgets of the actual corrected endpoint -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51 Dimers Lozenge
open scoped ENNReal

local instance packetFourColdEndpointOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The first-step zero-word mass pays all the initial readouts for the
cold matching equation after the native cutoff correction. The
readout constant precedes the ball multiplier `M` and temperature.
Manuscript the proof of Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]. -/
theorem physicalPacketFour_coldEndpoint_of_markedAndPairingBudgets :
    ∃ κmax : ℝ, 0 < κmax ∧ ∀ (κ : {u : ℝ // 0 < u}), κ.val ≤ κmax →
    ∀ (s : {u : ℝ // 0 < u}) (ρ η c₁ cΓ : ℝ), 1 ≤ ρ → 0 < η → 0 < c₁ → 0 < cΓ →
    ∃ E > 0, ∀ {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ}
      {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
      (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
      {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
      (P : VacuumPacketOneMember W support s b) (i : W.weights)
      (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord)
      (ε : ConditionalRGDegreeParameter) (a c : {u : ℝ // 0 < u}),
      s.val ≤ 1 → 4*κ.val*Real.sqrt s.val + η ≤ a.val → 4/ε.val ≤ c.val →
      2*ρ ≤ ε.val⁻¹ →
      (2 : ℝ)^(-(1/2 : ℝ)) + 4*(Real.sqrt cΓ/(2*ρ)) ≤ 1 →
      ∀ (M d : ℝ), 0 ≤ M → 0 ≤ d → ‖y.val‖ ≤ M*d →
      let O := P.O i y
      let G := physicalNativeShellChart (movingNativeChart O)
      let sₙ := infraredScale G.shell 0
      let A := 16*(1 + 4/η^2 + 24/η^4)*(s.val^2)⁻¹
      let L := 6*(2*ρ)^2+(2*ρ)^4
      (c₁/cΓ) * ((A+L*M)*d) ≤ 1 → (A+L*M)^2*d ≤ 1 →
      JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
        (2*κ.val) (infraredScale O.shell 0) c₁ cΓ →
      ∀ hh : firstBulkSourceMarkedNorm
        (movingFirstStepBulkKernel Q (P.K i) P.packingSize (P.packing i) sites y) a c 0 ≤ ENNReal.ofReal d,
      let V := physicalNativeUVBulkKernel O
        (physicalT2OuterInput Q P i y sites a c (hh.trans_lt ENNReal.ofReal_lt_top))
      let C := V.localReadout (infraredScale (criticalHalfCutoff G).shell 0)
      V.PhysicalReal ∧
      (@JetKernel.trim (jetF54SamplingKernel G) _ V G.shell 0).normAt κ.val ρ sₙ ≤
        ENNReal.ofReal (E*d) ∧
      |C.quartic.re| ≤ E*d ∧
      ‖packetFourMatchingParameter (criticalPlusQuadratic (C.nu, fun wi => C.slope wi.1 wi.2)) -
        y.val‖ ≤ E*d := by
  obtain ⟨κmax,hκmax,hRead⟩ := physicalPacketFour_readoutBudgets_of_compensatorRemainder
  refine ⟨κmax,hκmax,?_⟩
  intro κ hκ s ρ η c₁ cΓ hρ hη h₁ hΓ
  obtain ⟨K,hK,hB⟩ := hRead κ.val κ.property hκ
  let A := 16*(1+4/η^2+24/η^4)*(s.val^2)⁻¹
  let B := (4+4*jetKernelOneStepSelfConstant*(Real.sqrt cΓ/(2*ρ))^2)*A + 2*(c₁/cΓ)
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  have hB₀ : 0 < B := by dsimp only [B,A]; positivity [s.property]
  refine ⟨K*B,mul_pos hK hB₀,?_⟩
  intro Ξ _ F β hβ ξ hξ Q W support b P i y sites ε a c hs ha hc hρε hGram M d _ hd hy
    O G sₙ A' L hSmall hCold hShell hh V C
  have hO : O.shell.dStar = s := (P.chart i y).1
  have hu : infraredScale O.shell 0 = s.val := by
    rw [infraredScale,pow_zero,div_one,hO]
  have hu₂ : sₙ = s.val / 2 := by
    change O.shell.dStar.val / 2 / (2:ℝ)^0 = s.val / 2
    rw [show O.shell.dStar = s from hO, pow_zero, div_one]
  let J := JetKernel.localize O.shell.p (infraredScale O.shell 0) (coefficientRgCompensatingJet y.val)
  have hScale : 2*sₙ = infraredScale O.shell 0 := by rw [hu₂,hu]; ring
  have hN : (V.add (J.smul (-1))).normAt (2*κ.val) (2*ρ) sₙ ≤ ENNReal.ofReal (B*d) := by
    have h := physicalPacketFour_correctedRemainder_le_of_markedBudget Q P i y sites ε a c
      ⟨2*κ.val,by positivity [κ.property]⟩ hs hη (by linarith only [ha]) hc
      (by linarith : 0 < 2*ρ) hρε hd hy hGram hh hShell (by
        simp only [hu,O]
        change (c₁/cΓ) * (A*d + L*(M*d)) ≤ 1
        rwa [show A*d + L*(M*d) = (A+L*M)*d by ring])
    change (V.add (J.smul (-1))).normAt (2*κ.val) (2*ρ) (infraredScale O.shell 0 / 2) ≤ _ at h
    rw [hu, ← hu₂] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    change (4+4*jetKernelOneStepSelfConstant*(Real.sqrt cΓ/(2*ρ))^2)*(A*d) +
      2*(c₁/cΓ)*(A*d + L*(M*d))^2 ≤ B*d
    calc
      _ ≤ (4+4*jetKernelOneStepSelfConstant*(Real.sqrt cΓ/(2*ρ))^2)*(A*d) + 2*(c₁/cΓ)*d :=
        add_le_add le_rfl (physicalPacketFour_coldBranch_bound hd hCold (div_nonneg h₁.le hΓ.le))
      _ = _ := by dsimp only [B]; ring
  have hV : V.PhysicalReal := physicalPacketFour_correctedEndpoint_physicalReal
    Q P i y sites a c (hh.trans_lt ENNReal.ofReal_lt_top)
  have h := hB G V y.val ρ (B*d) hρ (mul_nonneg hB₀.le hd)
  have hN' : (V.add ((JetKernel.localize O.shell.p (2*sₙ)
      (coefficientRgCompensatingJet y.val)).smul (-1))).normAt (2*κ.val) (2*ρ) sₙ ≤
      ENNReal.ofReal (B*d) := by
    rw [hScale]
    exact hN
  obtain ⟨hTrim,hQuartic,hPlus⟩ := h hN'
  rw [← mul_assoc K B d] at hTrim hQuartic hPlus
  exact ⟨hV,hTrim,hQuartic,hPlus⟩

end TiltedIsing.Impl.RG.Packet3
