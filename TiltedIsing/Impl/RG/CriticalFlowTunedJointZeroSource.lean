-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowSectorMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSource
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceAssembly
import TiltedIsing.Impl.RG.CriticalFlowCanonicalNormalizationTransport

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Transfer Weak51

/-- A tuned native zero-source provider gives both partition estimates at its
own weight, dispersion and vacuum. The free-sector floor and the constants in
the canonical estimate are fixed before temperature and the member. -/
theorem physicalPacketFive_tunedJointZeroSource_of_nativeProvider
    (hksw : KSWDraft.Theorem1Statement)
    (Q : Set OpenDensitySimplex) (hQ : IsCompact Q)
    (H lo hi ρ Cdet A S g Cd cd Cr Cu Cq K L B : ℝ)
    (hCdet : 0 < Cdet) (hA : 0 ≤ A) (hS : 0 ≤ S)
    (hg : 0 < g) (hSmall : S ≤ min (g / 2) (g ^ 2 / 8))
    (hL : 0 ≤ L) (hCd : 0 < Cd) (hcd : 0 < cd) (hB : 0 < B) :
    ∃ b c C : ℝ, 0 < b ∧ 0 < c ∧ 0 < C ∧ ∃ N : ℕ,
    ∀ᶠ β : ℝ in atTop,
      ∀ {F : RGAdmissible (ℝ × ℝ)} {hb : β ∈ F.betaRange}
        {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange}
        {W : CoefficientRgCompactLiquidWeightSet} {support star : ℝ} {s : {x : ℝ // 0 < x}}
        (P : VacuumPacketOneMember W support s star) (i : W.weights)
        (z : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar) (Δ : ℂ)
        (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart (P.O i z)) false) j)
        (N₀ : ℕ) (density : OpenDensitySimplex),
      let setup := sourceFastSetup (P.fast i) z
      let D := rgDressedFourierDispersion setup
      F.shapeConstant ≤ H → density ∈ Q →
      PhysicalPacketFiveTunedDispersionAt density i.val setup (B * coefficientRgMovingScale Cd cd β) →
      PhysicalT3NativeZeroSourceAt hb hξ P i z Δ u H lo hi ρ Cdet A S g Cd cd Cr Cu Cq K L N₀ →
      HmsosTunedBulkNormalizationAt hb hξ i.val (max N N₀) c C (hmsosCanonicalBulkExponent D Δ) ∧
      ∀ (T : RGTorusShape) (hT : T ∈ F.tori), max N N₀ ≤ (T.scale : ℕ) →
        rgTorusShapeNorm T ≤ H → ∀ counts : Fin 3 → ℕ,
        (∃ M : RGTorusPerfectEdgeMatching T, rgTorusPerfectMatchingOrientationCounts M = counts) →
        (∀ r, density.val r = (counts r : ℝ) / coefficientRgCanonicalVolume T) →
        b * hmsosCanonicalSourceNormalization T D Δ ≤ hmsosTunedSectorPartition hb hξ hT i.val counts := by
  obtain ⟨b, hb, N, hMass⟩ :=
    physicalPacketFive_tunedSectorMass_of_boundaryProduct hksw Q hQ H L hL hCd hcd hB
  let c := (Cdet * Real.exp ρ)⁻¹ * (g ^ 2 / 8)
  let C := 4 * (Cdet * Real.exp ρ * ((A + S) ^ 2 + S) + 1)
  have hc : 0 < c := by dsimp only [c]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨b, c, C, hb, hc, hC, N, ?_⟩
  filter_upwards [hMass] with β hMass
  intro F hbF ξ hξ W support star s P i z Δ u N₀ density setup D hShape hDensity hTuned hNative
  obtain ⟨_, hNorm, hBoundary⟩ := Weak51.physicalT3_tunedZeroSource_of_nativeProvider
    hbF hξ P i z Δ u H lo hi ρ Cdet A S g Cd cd Cr Cu Cq K L N₀ hShape hCdet hA hS hg hSmall hNative
  have hp : hmsosCanonicalBulkExponent D Δ = hmsosTunedDressedPressure setup + Δ.re :=
    hmsosCanonicalBulkExponent_eq_of_tunedDispersion setup D Δ
      (fun k _ => rgDressedFourierDispersion_projection setup k)
  refine ⟨?_, hMass hDensity hTuned Δ N₀ hBoundary⟩
  rw [hp]
  exact fun T hT hN => hNorm T hT ((le_max_right ..).trans hN)

end TiltedIsing.Impl.RG.Packet3
