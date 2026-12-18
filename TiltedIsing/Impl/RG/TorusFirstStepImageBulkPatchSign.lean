-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesSourceCumulants
import TiltedIsing.Impl.RG.FirstTreesVertexWeights

/-! # Signed planar patch coefficients for the first-step image expansion -/

public section

open scoped BigOperators Classical

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- The exact signed planar patch transformation, before extracting any coefficient.
The phase is attached to the reordering of each paired-edge word, and the selected
patch determinant stays in the denominator of the transformed vertex. -/
theorem torusFirstStep_bulkCanonicalSourceCumulant_eq_phase_smul_of_patchDet
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    {d r : ℕ} (site : Fin d → HexCoord)
    (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hdet : ∀ v, firstTreeCanonicalInputCoefficient Q D.weights twist (p v) ≠ 0 →
      (selectedPatchMatrix (firstTreeCanonicalInputData L M (p v)).2.2 D.weights).det ≠ 0) :
    ∃ phase : Fin (r + 1) → ℂ, (∀ v, ‖phase v‖ = 1) ∧
      firstTreeCanonicalSourceCumulant Q L M D twist ζ radius c site p =
        (∏ v, phase v) • firstTreeCanonicalCumulant Q L M D twist ζ radius c site p := by
  let S := fun v => (firstTreeCanonicalInputData L M (p v)).2.2
  let e := firstTreePatchOriginalExternal S D ζ radius c site
  let coefficient := fun v => firstTreeCanonicalInputCoefficient Q D.weights twist (p v)
  have hword (v : Fin (r + 1)) :
      ∃ z : ℂ, ‖z‖ = 1 ∧
        coefficient v • ((firstTreeCanonicalSourceWord L M (p v)).map
          (fun x => ExteriorAlgebra.ι ℂ (firstTreePatchFullVector e (⟨v, x.1⟩, x.2)))).prod =
        z • (coefficient v • firstTreePatchFullInput e v) := by
    obtain ⟨z, hz, he⟩ := firstTreeExteriorWord_perm_phase
      (firstTreeCanonicalSourceWord_perm L M (p v))
      (fun x => firstTreePatchFullVector e (⟨v, x.1⟩, x.2))
    refine ⟨z, hz, ?_⟩
    simp only [List.map_append, List.prod_append, List.map_ofFn, Function.comp_def,
      List.prod_ofFn, ← ExteriorAlgebra.ιMulti_apply] at he
    rw [he, smul_comm]
    rfl
  choose phase hphase hword using hword
  refine ⟨phase, hphase, ?_⟩
  unfold firstTreeCanonicalSourceCumulant
  change gaussianCovarianceJointCumulant (firstTreePatchOriginalCovariance S D)
    (fun v => coefficient v • ((firstTreeCanonicalSourceWord L M (p v)).map
      (fun x => ExteriorAlgebra.ι ℂ (firstTreePatchFullVector e (⟨v, x.1⟩, x.2)))).prod) = _
  simp_rw [hword]
  rw [firstTreeCovarianceCumulant_smul_inputs,
    firstTreePatchOriginalCumulant_eq S D ζ radius c site coefficient hdet]
  rfl

end TiltedIsing.Impl.RG
