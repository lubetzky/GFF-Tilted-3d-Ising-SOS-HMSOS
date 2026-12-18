-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletOutputPin
public import TiltedIsing.Impl.RG.TorusFirstStepImageProjectedExternal
import Mathlib.Tactic

/-! # The signed external entry on a moving ultraviolet lift -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical

/-- At a lifted output the moving external entry is the zero image of
the projected external line with the input and output lifts substituted
before evaluation. This identity retains the black sign and all phases
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_ultravioletLiftedExternal_eq_projectedZero
    (T : RGTorusShape) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (rB rW : ℝ)
    {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (Z : Fin (r + 1) → rgPeriodLattice T.basis)
    (l : FirstTreePatchLabel (fun v => (firstTreeCanonicalInputData L M (p v)).1))
    (x : HexCoord) (o : Bool) (δ : rgPeriodLattice T.basis) :
    let Sc v := (firstTreeCanonicalInputData L M (p v)).2.2
    let K v := rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v))
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    lastModeUltravioletLiftedExternalEntry K D y rB rW
        (fun v => (Sc v).black) (fun v => (Sc v).white) l o x (Z l.1.1) δ =
      torusFirstStepProjectedExternalImage T L M D y rB rW p hi Z l (x + δ.val, o) 0 := by
  intro Sc K
  have h₀ : ((0 : torusFirstStepModePeriodLattice T) : HexCoord) = 0 := rfl
  simp only [lastModeUltravioletLiftedExternalEntry, torusFirstStepProjectedExternalImage,
    lastModeUltravioletPlanarExternal, h₀, AddChar.map_zero_eq_one, one_mul, add_zero]
  split
  · rfl
  · split
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [K, Sc, SelectedPatchSupport.translate]
      ring
    · rfl

/-- On a regular canonical lift the signed moving external entry is
the lifted planar window coefficient times the explicit slot phase and
the planar output sign. The same identity applies after fixing the
output period at the root to zero (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_ultravioletLiftedExternal_eq_planarWindow
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ A.tori)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (hprofile : D.profile = firstParametersProfile)
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    {r d : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) <
      (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ))
    (Z : Fin (r + 1) → rgPeriodLattice T.basis)
    (l : FirstTreePatchLabel (fun v => (firstTreeCanonicalInputData L M (p v)).1))
    (x : HexCoord) (o : Bool) (δ : rgPeriodLattice T.basis)
    (sites : ℕ ≃ HexCoord) (j : Fin (2 * d))
    (hj : firstTreeWindowOutput sites d j = torusFirstStepImageOutputOccurrence (x + δ.val, o)) :
    let Sc v := (firstTreeCanonicalInputData L M (p v)).2.2
    let K v := rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v))
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let S' v := (Sc v).translate (Z v).val
    lastModeUltravioletLiftedExternalEntry K D y (1 / Real.sqrt D.cutoff.d.1)
        (Real.sqrt D.cutoff.d.1) (fun v => (Sc v).black) (fun v => (Sc v).white)
        l o x (Z l.1.1) δ =
      torusFirstStepProjectedExternalPhase y (Sc l.1.1) (Z l.1.1).val l.1.2 l.2 (x + δ.val) *
        torusFirstTreesPlanarOutputSign j *
        firstTreePatchConvolutionVector S' D.cutoff D.profile.toFun D.cutoff.d.val 1
          (firstTreeWindowSite sites d) l j := by
  intro Sc K S'
  rw [lastMode_ultravioletLiftedExternal_eq_projectedZero T L M D y _ _ p hi Z l x o δ]
  simpa only [one_mul] using
    torusFirstStep_projectedExternal_zeroImage A T hT L M D hprofile y hy₀ hy₁ hy₂ p hi hsmall
      Z l (x + δ.val, o) sites d j hj

end TiltedIsing.Impl.Transfer
