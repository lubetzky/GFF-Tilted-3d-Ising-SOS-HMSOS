-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowTunedJointZeroSource
import TiltedIsing.Impl.RG.BulkFirstStepRates

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge Packet3 Transfer Topology

/-- A compact family of tuned native zero-source members gives the joint
normalization and denominator used by the winding readout. The same
temperature-dependent floor serves every density in the compact set. -/
theorem physicalPacketFive_compactTunedNormalization_of_nativeProviders
    (F : Family) (W : CoefficientRgCompactLiquidWeightSet)
    (Q : Set OpenDensitySimplex) (hQ : IsCompact Q) (hksw : KSWDraft.Theorem1Statement)
    {support star : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s star)
    (lo hi ρ Cdet A S g Cd cd Cr Cu Cq K L B : ℝ)
    (hCdet : 0 < Cdet) (hA : 0 ≤ A) (hS : 0 ≤ S)
    (hg : 0 < g) (hSmall : S ≤ min (g / 2) (g ^ 2 / 8))
    (hL : 0 ≤ L) (hCd : 0 < Cd) (hcd : 0 < cd) (hB : 0 < B)
    (hNative : ∀ᶠ β : ℝ in atTop, ∃ N₀ : ℕ,
      ∀ (hb : β ∈ (F.D.slice β).betaRange) (ξ : F.K) (density : Q),
        ∃ (i : W.weights)
          (z : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar) (Δ : ℂ)
          (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart (P.O i z)) false) j),
          PhysicalPacketFiveTunedDispersionAt density.val i.val (sourceFastSetup (P.fast i) z)
            (B * coefficientRgMovingScale Cd cd β) ∧
          PhysicalT3NativeZeroSourceAt hb (coefficientRgSlopeMemSlice F.range ξ.property β)
            P i z Δ u (max 1 F.D.shapeConstant) lo hi ρ Cdet A S g Cd cd Cr Cu Cq K L N₀) :
    ∀ δ > (0 : ℝ), ∀ᶠ β : ℝ in atTop,
      ∀ (hb : β ∈ (F.D.slice β).betaRange) (ξ : F.K),
      ∃ b c C₀ : ℝ, 0 < b ∧ 0 < c ∧ 0 < C₀ ∧ ∃ Ntuned : ℕ,
      ∀ density ∈ Q, ∃ (w : W.weights) (setup : PhysicalDispersionSetup) (Δ : ℂ),
        PhysicalPacketFiveTunedDispersionAt density w.val setup δ ∧
        let D := rgDressedFourierDispersion setup
        let hξ := coefficientRgSlopeMemSlice F.range ξ.property β
        HmsosTunedBulkNormalizationAt hb hξ w.val Ntuned c C₀ (hmsosCanonicalBulkExponent D Δ) ∧
        ∀ (T : RGTorusShape) (hT : T ∈ (F.D.slice β).tori), Ntuned ≤ (T.scale : ℕ) →
          rgTorusShapeNorm T ≤ max 1 F.D.shapeConstant → ∀ counts : Fin 3 → ℕ,
          (∃ M : RGTorusPerfectEdgeMatching T, rgTorusPerfectMatchingOrientationCounts M = counts) →
          (∀ i, density.val i = (counts i : ℝ) / coefficientRgCanonicalVolume T) →
          b * hmsosCanonicalSourceNormalization T D Δ ≤ hmsosTunedSectorPartition hb hξ hT w.val counts := by
  intro δ hδ
  obtain ⟨b, c, C₀, hb, hc, hC₀, N, hJoint⟩ :=
    physicalPacketFive_tunedJointZeroSource_of_nativeProvider hksw Q hQ
      (max 1 F.D.shapeConstant) lo hi ρ Cdet A S g Cd cd Cr Cu Cq K L B
      hCdet hA hS hg hSmall hL hCd hcd hB
  have hDecay : Tendsto (fun β => B * coefficientRgMovingScale Cd cd β) atTop (𝓝 0) := by
    simpa only [coefficientRgMovingScale, mul_zero] using (firstBulkRate_tendsto_zero Cd cd hcd).const_mul B
  filter_upwards [hNative, hJoint, hDecay.eventually_le_const hδ] with β hNative hJoint hTol
  intro hβ ξ
  obtain ⟨N₀, hNative⟩ := hNative
  refine ⟨b, c, C₀, hb, hc, hC₀, max N N₀, ?_⟩
  intro density hd
  obtain ⟨i, z, Δ, u, hTuned, hZero⟩ := hNative hβ ξ ⟨density, hd⟩
  refine ⟨i, sourceFastSetup (P.fast i) z, Δ, ?_, ?_⟩
  · exact ⟨hTuned.chart, hTuned.zeros, fun j hj k hk => (hTuned.deviation j hj k hk).trans hTol⟩
  · exact hJoint P i z Δ u N₀ density ((F.D.shapeConstant_bound β hβ).trans (le_max_right ..))
      hd hTuned hZero

end TiltedIsing.Impl.RG.Weak51
