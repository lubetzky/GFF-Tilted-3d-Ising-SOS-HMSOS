-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMatchedInitialReality
public import TiltedIsing.Impl.Transfer.LastModeMatchedSamplingRadius

/-! # Reality and the sampling plateau for the compensated sampled seed -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge

/-- The same signed moving endpoint and its physical counterterm provide
reality for the finite vacuum expansion and an enlarged sampling plateau
for the initial retained-class identity (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledSeedGeometry_of_movingKernels
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (P : AdaptedInfraredCutoffData) (hpaired : P.shell.p 1 = -P.shell.p 0)
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching)
    {ι : Type*} {C : FirstStepFamilyConstants}
    (D : FirstStepFamilyData ι C) (member : ι) (sites : ℕ ≃ HexCoord)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.s₀.val F.bStar)
    (hfast : ∀ x, D.covariance.kernel member x = dressedSourceFastSpatialMatrixElement F z x)
    (hext : ∀ k, D.externalMultiplier member k =
      firstStepFamilyPeriodicExternal D.weights firstParametersProfile.toFun (2 * C.scale) k)
    (a c r : {x : ℝ // 0 < x})
    (hsep : ∀ ω ω', ω ≠ ω' → 2 * r.val < momentumTorusDistance (P.shell.p ω) (P.shell.p ω'))
    (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q D L packing 1 sites member) a c ≠ ⊤) :
    let U := (movingFirstStepPhysicalInteraction Q L packing D member sites a c r P.shell.p hsep hK).toJetKernel
    (coefficientRgCompensatedInitialInteraction U F.s₀.val z.val).PhysicalReal ∧
    ∃ W : RenormalizedQuasiparticleInteraction,
      W.fermiPoint = P.shell.p ∧
      (∀ q, momentumNorm (P.A q) ≤ 2 * infraredScale P.shell 0 → momentumNorm q ≤ W.radius) ∧
      W.radius = jetEnlargedSamplingRadius P 0 := by
  intro U
  refine ⟨lastMode_compensatedSeed_physicalReal_of_kernels P.shell.p hpaired Q L packing D member sites
    F z hfast hext a c r hsep hK, ?_⟩
  obtain ⟨R, hR, hrad, hball⟩ := lastMode_compensatedSeed_samplingRadius Q P D member L packing sites a c hK
  exact ⟨movingFirstStepPhysicalInteraction Q L packing D member sites a c R P.shell.p hR hK,
    rfl, hball, hrad⟩

end TiltedIsing.Impl.Transfer
