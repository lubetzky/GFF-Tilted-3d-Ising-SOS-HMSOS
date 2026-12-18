-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceTerminalVacuum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVTranslationReadout
import Mathlib.Tactic

/-! # Joint action and vacuum readout on the native terminal array -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Transfer Weak51
open scoped FirstSourceGaussianBanach

noncomputable section

local instance nativeTerminalReadoutRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

local instance nativeTerminalReadoutSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

local instance nativeTerminalReadoutSpace (n : ℕ) : NormedSpace ℂ (Algebra n) :=
  (FirstSourceGaussianBanach.externalAlgebra n).toNormedSpace

local instance nativeTerminalReadoutCoordinateNorm : Norm (Algebra 2 →L[ℂ] ℂ) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℂ)

/-- On the actual zero-source native terminal polynomial, one uniform
prepared radius controls the balanced action, the absolute vacuum sum and
the exact sum of the complex terminal vacuum orders. The retained kinetic coefficients
and the terminal augmentation belong to that same polynomial. -/
theorem physicalT3_nativeTerminalReadout_of_prepared
    (b : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
    ∀ m ≤ b, ∀ {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (hβ : β ∈ F.betaRange)
      {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange) {T : RGTorusShape} (hT : T ∈ F.tori)
      (G : CoefficientRgSampledPhysicalGrid T) (frame : LastModeMovingCoordinates T G.twist)
      (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
      (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart O) false) j)
      (J : ℕ) (selected : Fin 2 → Fin G.modes) (lo hi H : ℝ)
      (E : Fin (m + 2) ↪ Fin G.modes),
      let A := movingNativeChart O
      PhysicalT3TerminalGeometry G A u selected J lo hi → rgTorusShapeNorm T ≤ H →
      2 * ((2 * Real.pi) * (H / (T.scale : ℝ))) <
        dist (rgFourierProjection (A.shell.p 0)) (rgFourierProjection (A.shell.p 1)) →
      E ∘ Fin.natAdd m = selected →
      let g i := physicalT3TerminalCovariance G A J (u J).1 selected i i
      (∀ i, i ∉ Set.range (E ∘ Fin.castAdd 2) → g i = 0) →
      (∀ i, ‖g (E (Fin.castAdd 2 i)) / (T.scale : ℂ)‖ ≤ B) →
      let UV := physicalTorusCompensatedUVPolynomial F β ξ hT G frame O cut r G.sites
        (∅ : Finset CoefficientRgEdge) 0
      let μ := grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV J)
      let V := physicalT3NativeTerminalPrepared G A u J UV E
      μ ≠ 0 → ‖V‖ ≤ η →
      let W := physicalT3NativeStoppedPolynomial G A u J selected UV
      let aug := grassmannScalarPart 2 W
      let bare w := (T.scale : ℂ) *
        (physicalT3TerminalDenominator G A J (u J).1 (selected w) / (1 + KernelChart.z (u J).1))
      let order k := physicalT3NativeTerminalVacuumOrder G A u J selected UV k
      let ℓ := ∑' k, order k
      aug ≠ 0 ∧ Summable (fun k => ‖order k‖) ∧
        aug = μ * Complex.exp ℓ ∧ ‖ℓ‖ ≤ C * ‖V‖ ∧
        ∃ up um v : ℂ, aug⁻¹ • W = NormedSpace.exp
          ((bare 0 + up) • pair 0 0 + (bare 1 + um) • pair 1 1 + v • (pair 0 0 * pair 1 1)) ∧
          ‖up‖ + ‖um‖ + ‖v‖ ≤ C * ‖V‖ := by
  obtain ⟨ηc, Cc, hηc, hCc, hConnected⟩ := physicalT3_nativeTerminalConnected_le_of_prepared b B hB
  obtain ⟨ηs, Cl, hηs, hCl, hMass⟩ := physicalT3_nativeTerminalVacuum_mass_le_of_prepared b B hB
  let K := ‖((monomialBasis 2).coord {0, 2}).toContinuousLinearMap‖ +
    ‖((monomialBasis 2).coord {1, 3}).toContinuousLinearMap‖ +
    ‖((monomialBasis 2).coord Finset.univ).toContinuousLinearMap‖
  let η := min ηs (ηc/2)
  let C := max Cl (K * Cc)
  refine ⟨η, C, lt_min hηs (by positivity), hCl.trans_le (le_max_left _ _), ?_⟩
  intro m hm F β hβ ξ hξ T hT G frame O cut r u J selected lo hi H E A hGeo hshape hsep hE
    g hsupp hg UV μ V hμ hV W aug bare order ℓ
  have hEven : GrassmannEven UV :=
    physicalTorusCompensatedUVPolynomial_even F β ξ hT G frame O cut r G.sites ∅ 0
  have hVc : ‖V‖ < ηc := hV.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hηc))
  have hVs : ‖V‖ ≤ ηs := hV.trans (min_le_left _ _)
  obtain ⟨hA, hSmall⟩ := hConnected m hm G A u J selected UV E hE hsupp hg hEven hμ hVc
  have hShape := physicalT3_nativeStoppedInteraction_shape_of_geometry hβ hξ hT G frame O cut r u J
    selected lo hi H hGeo hshape hsep
  obtain ⟨hAug, up, um, v, hAct, hBound⟩ :=
    physicalT3_nativeTerminalAction_of_connectedBound G A u J selected UV (Cc * ‖V‖)
      hShape hA hSmall
  obtain ⟨hSum, hVacMass⟩ := hMass m hm G A u J selected UV E hsupp hg hVs
  have hVac : aug = μ * Complex.exp ℓ :=
    physicalT3_nativeTerminalVacuum_of_summableOrders G A u J selected UV hEven hμ hSum
  have hℓ : ‖ℓ‖ ≤ C * ‖V‖ := (norm_tsum_le_tsum_norm hSum).trans
    (hVacMass.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
  refine ⟨?_, hSum, hVac, hℓ, up, um, v, ?_, hBound.trans ?_⟩
  · simpa only [aug, W, hAug] using hA
  · simpa only [aug, W, hAug] using hAct
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (show K * Cc ≤ C from le_max_right _ _) (norm_nonneg _)

end

end TiltedIsing.Impl.RG.Packet3
