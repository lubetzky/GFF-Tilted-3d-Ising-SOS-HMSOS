-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalColdAssembly
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalColdCap
import Mathlib.Tactic

/-! # The all-pins cap `hCap` of the readback rows, from the patch-Gram envelope

`uvPlane_hCap_of_patchGram`: for family data `A` over the fast family `Fam`, the weighted assigned mass
of the positive fast histories, summed over every emitted slot and pinned at every position, is at
most `ofReal (6 * externalMass * d)`, at every radius `t'`, whenever the rooted primitive activity at
radius `t'` is at most `d` (`hsite`), the Gram representation `hGram` and the determinant regularity
`hdet` of the canonical split hold, the exponents `hext`, `hrowexp` dominate `(κ √2 + c) √s`, and
`hθ : 4 (8 e² rowMass d / v) ≤ 1/4`. This is the first half of
`uvPlaneExit_canonicalCell_coeffMass_le_of_patchGram`, with the radius as a variable and without the
unit and the cutoff.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

/-- **`hCap` of `uvPlaneRows_chartMass_le_rate` from the patch-Gram envelope.** -/
theorem uvPlane_hCap_of_patchGram
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants}
    (Fam : DressedDispersionSourceFastFamily) (zm : DressedSourceParameter Fam.s₀.val Fam.bStar)
    (A : FirstStepFamilyData (DressedSourceParameter Fam.s₀.val Fam.bStar) C₀)
    (hKA : ∀ x, A.covariance.kernel zm x = dressedSourceFastSpatialMatrixElement Fam zm x)
    (uG mg : ℝ) (Wg : HexCoord → CorrectGramSpace) (Bg : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation A.covariance A.weights zm
      (3 * C₀.ordinaryMass) uG Wg Bg)
    (L : ℕ+) (matching : Dimers.PlaneHoneycombMatching) (hm : 0 ≤ mg)
    (hdet : ∀ p tag, vacuumPlanarSplitCoefficient Q A.weights tag p ≠ 0 →
      (selectedPatchMatrix (vacuumPlanarInputPatch L matching tag p).2.2 A.weights).det ≠ 0)
    {κ s c η v d t' : ℝ} (ht' : 0 ≤ t') (hκ : 0 ≤ κ) (hs : 0 < s) (hc : 0 ≤ c) (hη : 0 < η)
    (hv : 0 < v) (hd : 0 ≤ d)
    (hext : (κ * Real.sqrt 2 + c) * Real.sqrt s ≤ C₀.externalExponent)
    (hrowexp : (κ * Real.sqrt 2 + c) * Real.sqrt s ≤ C₀.rowExponent)
    (hsite : ∀ x, (∑' P : TorusFirstTreesPlanarInput, if x ∈ P.support then
      uvPlaneExitActivity Q A.weights L matching Bg uG mg t' κ s c η C₀.externalMass P *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) P.support else 0) ≤
        ENNReal.ofReal d)
    (hθ : 4 * (8 * Real.exp 2 * C₀.rowMass * d / v) ≤ 1 / 4) :
    ∀ pin : Pt, ∑' h : UVPlanePositiveFastHistory, ∑ r : Fin h.2.2.val.degree,
      ∑' x : h.Outgoing, ENNReal.ofReal (Real.exp (c * Real.sqrt (s * h.2.2.val.outgoingLength
        (h.pinnedWord r pin x)))) * h.assignedMass D β ξ A.weights
          (A.covariance.kernel zm) (A.externalKernel zm) t' κ s pin r x ≤
        ENNReal.ofReal (6 * C₀.externalMass * d) := by
  have hM0 : 0 ≤ C₀.externalMass := C₀.externalMass_pos.le
  have hR0 : 0 ≤ 8 * Real.exp 2 * C₀.rowMass := by
    have := C₀.rowMass_pos
    positivity
  have hf : A.covariance.kernel zm = dressedSourceFastSpatialMatrixElement Fam zm := funext hKA
  have hcapOK := uvPlaneExit_cap_le (S := ∑' x : Pt, ENNReal.ofReal
      (firstIntegrationSpatialWeight ((κ * Real.sqrt 2 + c) * Real.sqrt s) x *
        ‖A.externalKernel zm x‖)) hd hR0 hv hM0 hθ (uvPlaneExit_external_tsum_le A zm hext)
  intro pin
  have hline := uvPlaneExit_select_tsum_le A zm hrowexp
  simp only [hKA] at hline
  have h := physicalT3_uvPlaneAssignedTuple_allSlotsMass_le_of_patchGram Q Fam zm A hKA uG Wg Bg
    hGram L matching hm hdet pin (A.externalKernel zm)
    (t := t') (κ := κ) (s := s) (sMax := s) (c := c) (η := η)
    (M := C₀.externalMass) (v := v) ht' hκ hs.le le_rfl hc hη hv
    (ENNReal.ofReal (8 * Real.exp 2 * C₀.rowMass)) (ENNReal.ofReal d) ENNReal.ofReal_ne_top
    hcapOK.1 (uvPlaneExit_external_tsum_le A zm hext) hline hsite
  rw [← hf] at h
  exact h.1.trans hcapOK.2

end TiltedIsing.Impl.RG.Packet3
