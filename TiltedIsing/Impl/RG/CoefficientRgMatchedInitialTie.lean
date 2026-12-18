-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMatchedCompensation
import TiltedIsing.Impl.RG.CoefficientRgMovingPackingIndependence
import TiltedIsing.Impl.RG.JetKernelInitialEmbedding

/-! # The corrected initial interaction for every split and enumeration -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge

/-- A split certificate is determined by the four prescribed coefficient functions. -/
theorem RGCoefficientSplitCertificate.eq_of_same_slice
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (P Q : RGCoefficientSplitCertificate F β hβ ξ hξ) :
    P = Q := by
  have ht : P.planarThinPart = Q.planarThinPart := by
    funext S
    rw [P.planar_thin_part_definition, Q.planar_thin_part_definition]
  have hf : P.planarFatPart = Q.planarFatPart := by
    funext S
    rw [P.planar_fat_part_definition, Q.planar_fat_part_definition]
  have hTt : P.torusThinPart = Q.torusThinPart := by
    funext T hT S
    rw [P.torus_thin_part_definition, Q.torus_thin_part_definition]
  have hTf : P.torusFatPart = Q.torusFatPart := by
    funext T hT S
    rw [P.torus_fat_part_definition, Q.torus_fat_part_definition]
  cases P
  cases Q
  cases ht
  cases hf
  cases hTt
  cases hTf
  rfl

/-- Equality of signed support coefficients gives equality of the corrected
moving jet kernels, with their original Fermi points and position phases. -/
theorem movingFirstStep_initialJetKernel_eq_of_signedKernel_eq
    [LinearOrder FieldOccurrence] {Ξ Ξ' : Type} [TopologicalSpace Ξ] [TopologicalSpace Ξ']
    {F : RGAdmissible Ξ} {F' : RGAdmissible Ξ'} {β : ℝ}
    {hβ : β ∈ F.betaRange} {hβ' : β ∈ F'.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} {ξ' : Ξ'} {hξ' : ξ' ∈ F'.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (Q' : RGCoefficientSplitCertificate F' β hβ' ξ' hξ')
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (y : ι)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites sites' : ℕ ≃ HexCoord)
    (a c r : {u : ℝ // 0 < u}) (p : Fin 2 → ℝ × ℝ)
    (hp : ∀ ω ω', ω ≠ ω' → 2 * r.val < momentumTorusDistance (p ω) (p ω'))
    (h : anchoredKernelNorm (movingFirstStepSignedKernel Q K L T 1 sites y) a c ≠ ⊤)
    (h' : anchoredKernelNorm (movingFirstStepSignedKernel Q' K L T 1 sites' y) a c ≠ ⊤)
    (he : movingFirstStepSignedKernel Q K L T 1 sites y =
      movingFirstStepSignedKernel Q' K L T 1 sites' y) :
    @Eq (JetKernel p)
      (movingFirstStepPhysicalInteraction Q L T K y sites a c r p hp h).toJetKernel
      (movingFirstStepPhysicalInteraction Q' L T K y sites' a c r p hp h').toJetKernel := by
  classical
  let V : JetKernel p := (movingFirstStepPhysicalInteraction Q L T K y sites a c r p hp h).toJetKernel
  let V' : JetKernel p := (movingFirstStepPhysicalInteraction Q' L T K y sites' a c r p hp h').toJetKernel
  refine @JetKernel.ext_value p V V' ?_
  exact congrArg (fun (G : Finset FieldOccurrence → ℂ) n (α : Fin n → JetLeg) x =>
    if 2 ≤ n ∧ ∀ i, (α i).2 = JetMultiIndex.zero then
      coefficientRgTorusFirstStepOrderedBulkKernel G p n (fun i => (α i).1) x
    else 0) he

/-- For fixed moving chart data, the compensated interaction from a single
physical first integration supplies the universal split-and-enumeration
clause of the matched tie (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem CoefficientRgMatchedBulkFlowOutput.initialFromCompensated_allSplits_of_one
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (y : ι)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (a c r : {x : ℝ // 0 < x}) {D : AdaptedInfraredCutoffData} {κ ρ : ℝ}
    {O : CoefficientRgMatchedBulkFlowOutput D κ ρ}
    (hp : ∀ ω ω', ω ≠ ω' → 2 * r.val < momentumTorusDistance (D.shell.p ω) (D.shell.p ω'))
    (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q K L T 1 sites y) a c ≠ ⊤)
    (s : ℝ) (v : PhysicalChartParameter)
    (hinit : O.InitialFromCompensated
      (movingFirstStepPhysicalInteraction Q L T K y sites a c r D.shell.p hp hK).toJetKernel s v) :
    ∀ (Q' : RGCoefficientSplitCertificate F β hβ ξ hξ) (sites' : ℕ ≃ HexCoord),
      ∃ hK' : anchoredKernelNorm (movingFirstStepSignedKernel Q' K L T 1 sites' y) a c ≠ ⊤,
        O.InitialFromCompensated
          (movingFirstStepPhysicalInteraction Q' L T K y sites' a c r D.shell.p hp hK').toJetKernel s v := by
  intro Q' sites'
  have hQ := Q'.eq_of_same_slice Q
  subst Q'
  have he := movingFirstStepSignedKernel_independent Q L T K y 1 sites' sites
  have hK' : anchoredKernelNorm (movingFirstStepSignedKernel Q K L T 1 sites' y) a c ≠ ⊤ :=
    he.symm ▸ hK
  refine ⟨hK', ?_⟩
  rw [movingFirstStep_initialJetKernel_eq_of_signedKernel_eq Q Q K y L T sites' sites
    a c r D.shell.p hp hK' hK he]
  exact hinit

end TiltedIsing.Impl.RG
