-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageExternalBudget
public import TiltedIsing.Impl.RG.FirstTreesConvolutionBudgets
public import TiltedIsing.Impl.RG.TorusFirstStepImageLineKernel
import TiltedIsing.Impl.RG.TorusFirstStepImagePhaseProduct
import TiltedIsing.Impl.RG.TorusFirstStepImagePlanarMismatch

/-! # A common pinned-leg profile for absolute external images -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped Classical ENNReal BigOperators

/-- At an arbitrary planar output, the principal image is bounded by
the selected column's centred scalar kernel. -/
theorem torusFirstStep_externalPrincipal_norm_le
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (hprofile : D.profile = firstParametersProfile)
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) <
      (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (sites : ℕ ≃ HexCoord)
    (x : FirstTreePatchLabel (fun v => (firstTreeCanonicalInputData L M (p v)).1))
    (o : HexVertex) :
    let S v := (firstTreeCanonicalInputData L M (p v)).2.2
    ‖torusFirstStepProjectedExternalImage T L M D y (1 / Real.sqrt D.cutoff.d.1)
      (1 * Real.sqrt D.cutoff.d.1) p hi 0 x o 0‖ ≤
      firstTreePatchLegScale D.cutoff.d.1 1 x *
        ‖firstTreePatchLegKernel S D.cutoff D.profile.toFun D.cutoff.d.1 x
          ((firstTreePatchLabelPosition S x).1 - selectedPatchFourierCoord (-o.1))‖ := by
  intro S
  let out := torusFirstStepImageOutputOccurrence o
  let outSet : Finset FieldOccurrence := Finset.univ.image (fun _ : Fin 1 => out)
  let d := firstTreeSupportWindowSize sites outSet
  obtain ⟨k, _, hk, _⟩ := firstTreeWindowLabels_exist sites (fun _ : Fin 1 => out)
    (fun _ _ _ => Subsingleton.elim _ _) (by
      intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      unfold out torusFirstStepImageOutputOccurrence firstTreePlanarOccurrence
      split <;> simp)
  have h := torusFirstStep_projectedExternal_zeroImage F T hT L M D hprofile y hy0 hy1 hy2
    p hi hsmall 0 x o sites d (k 0) (hk 0)
  rw [h, norm_mul, norm_mul, torusFirstStepProjectedExternalPhase_norm,
    torusFirstTreesPlanarOutputSign_norm, one_mul, one_mul]
  have hsite : firstTreeOutputCoordinate (firstTreeWindowSite sites d) (k 0) =
      selectedPatchFourierCoord (-o.1) := by
    have hout : (firstTreeWindowOutput sites d (k 0)).2 = selectedPatchFourierCoord (-o.1) :=
      congrArg Prod.snd (hk 0)
    by_cases ht : (k 0).val < d <;>
      simpa [firstTreeWindowOutput, firstTreeOutputCoordinate, firstTreeWindowSite, Fin.append,
        Fin.addCases, ht] using hout
  have hv := firstTreePatchConvolutionVector_pointwise S D.cutoff D.profile.toFun
    D.cutoff.d.val 1 zero_le_one (firstTreeWindowSite sites d) x (k 0)
  rw [hsite] at hv
  have hzero : (fun v => (S v).translate (0 : HexCoord)) = S := by
    funext v
    cases S v
    simp [SelectedPatchSupport.translate]
  change ‖firstTreePatchConvolutionVector (fun v => (S v).translate (0 : HexCoord)) D.cutoff
    D.profile.toFun D.cutoff.d.val 1 (firstTreeWindowSite sites d) x (k 0)‖ ≤ _
  rw [hzero]
  exact hv

end TiltedIsing.Impl.RG
