-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingSelectedCovariance
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingFatTransport

/-! # The moving ultraviolet occurrence coefficients

The physical site tuple and its patch occurrence tuple have the same
absolute coefficient. This permits the finite spatial tree estimates
to work with either representation (the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]).
-/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- The moving external fields restricted to the patch occurrence labels. -/
@[expose] noncomputable def torusFirstTreesMovingPatchExternalVector
    {T : RGTorusShape} {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ} {d : ℕ}
    (S : ∀ v, RGTorusPatchSupport T (n v) (t v)) (y : Fin 3 → ℂ) (m : ℝ × ℝ → ℂ)
    (rB rW : ℝ) (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : FirstTreePatchLabel n) : GeneratorSpace d :=
  let ix := (rgBerezinCoordinateIndex T).symm
  let e := torusFirstTreesMovingSiteVector T y m rB rW out
  (if p.2 then e (ix ((S p.1.1).white p.1.2).val.1, false)
    else e (ix ((S p.1.1).black p.1.2).val.1, true)).2

/-- Reordering the original moving tuple into its complete occurrence
words preserves absolute coefficients, including when the original
weights or the determinant-normalized entries vanish. -/
theorem torusFirstTrees_movingSiteCumulant_norm_eq_patch
    {T : RGTorusShape} {V : Type*} [Fintype V] [LinearOrder V] {d : ℕ}
    {n t : V → ℕ} (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (fast slow : ℝ × ℝ → ℂ) (rB rW : ℝ)
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (P : V → RGTorusPattern T) (S : ∀ v, RGTorusPatchSupport T (n v) (t v))
    (hword : ∀ v, (torusFirstTreesPatternWord (P v)).Perm
      (List.ofFn (fun i : Fin (n v) =>
        ((rgBerezinCoordinateIndex T).symm ((S v).white i).val.1, (1 : Fin 2))) ++
       List.ofFn (fun i : Fin (n v) =>
        ((rgBerezinCoordinateIndex T).symm ((S v).black i).val.1, (0 : Fin 2)))))
    (coef : V → ℂ)
    (hdet : ∀ v, coef v ≠ 0 →
      (rgTorusPatchMatrix (S v) (torusEntropyPatches_actualBerezinPatchKernel T w y)).det ≠ 0)
    (U : Finset (Fin (2*d))) :
    let z v := coef v * ((P v).val.toList.map (rgBerezinEdgeCoefficient T w y)).prod
    let e := torusFirstTreesMovingPatchExternalVector S y slow rB rW out
    ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant
      (torusFirstTreesMovingSiteCovariance T y fast)
      (fun v => torusFirstTreesMovingSiteInput w y slow rB rW out (P v) (coef v)))‖ =
    ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant
      (torusFirstTreesMovingPatchCovariance S y fast)
      (fun v => z v • firstTreePatchFullInput e v))‖ := by
  classical
  intro z e
  let K v := rgTorusPatchMatrix (S v) (torusEntropyPatches_actualBerezinPatchKernel T w y)
  let C := torusFirstTreesMovingPatchCovariance S y fast
  obtain ⟨phase, hphase, h⟩ :=
    torusFirstTrees_movingCumulant_eq_selectedColumns_of_patchWord
      w y fast slow rB rW out P S hword coef hdet
  change _ = (∏ v, phase v) • gaussianCovarianceJointCumulant
    (torusFirstTreesSelectedCovariance K C)
    (fun v => (z v / (K v).det) • firstTreePatchFullInput
      (torusFirstTreesTransformExternal K e) v) at h
  have hdet' v (hv : z v ≠ 0) : (K v).det ≠ 0 := hdet v (left_ne_zero_of_mul hv)
  have h' : gaussianCovarianceJointCumulant C (fun v => z v • firstTreePatchFullInput e v) =
      gaussianCovarianceJointCumulant (torusFirstTreesSelectedCovariance K C)
        (fun v => (z v / (K v).det) • firstTreePatchFullInput
          (torusFirstTreesTransformExternal K e) v) :=
    torusFirstTrees_connectedCumulant_selectedColumns K C z e hdet'
  rw [h, ← h', map_smul, norm_smul, norm_prod]
  simp [hphase, C]

end TiltedIsing.Impl.RG
