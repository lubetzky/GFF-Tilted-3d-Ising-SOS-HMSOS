-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingTuple
public import TiltedIsing.Impl.RG.TorusFirstTreesPlanarChartCumulant

/-! # Moving planar words on the signed physical chart

The covariance and external row are the ones at the moving matched
member. The bulk slow row is even. The finite twisted row does not
enter this evenness step (the proof of Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- The ordinary moving external row at the selected profile has the
same even planar convolution as the original source fields. -/
theorem FirstStepFamilyData.movingExternalKernel_even_of_profile
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (q : ι)
    (hsmall : 2 * C.scale < firstIntegrationBoundaryScale K.weights)
    (hprofile : ∀ k, K.externalMultiplier q k =
      firstStepFamilyPeriodicExternal K.weights firstParametersProfile.toFun (2 * C.scale) k)
    (x : HexCoord) : K.externalKernel q (-x) = K.externalKernel q x := by
  have hd : 0 < 2 * C.scale := mul_pos (by norm_num) C.scale_pos
  have h (z : HexCoord) : K.externalKernel q z =
      firstIntegrationExternalKernel K.weights firstParametersProfile.toFun (2 * C.scale) 0 z := by
    rw [K.external_fourier, funext hprofile]
    symm
    simpa using firstStepFamily_periodicExternal_fourier K.weights
      firstParametersProfile.support hd hsmall 0 z
  rw [h, h]
  exact torusFirstTrees_canonicalExternalKernel_even K.weights (2 * C.scale) x

/-- The signed physical chart carries the actual moving combined word
at arbitrary fast row and even planar external row. -/
theorem movingFirstSourceCombinedRowsCumulant_eq_signedChartWords {r d s : ℕ}
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (g E : HexCoord → ℂ)
    (heven : ∀ x, E (-x) = E x) (scale c : ℝ)
    (site : Fin d → HexCoord) (chart : Fin s → HexCoord)
    (p : Fin (r+1) → FirstSourceCombinedInput) (coefficient : Fin (r+1) → ℂ) :
    let P v := (firstSourceCombinedData L M (p v)).2.2
    let n v := (firstSourceCombinedData L M (p v)).1
    let R := torusFirstStepModeCoordinates
    ∀ (B W : Fin (Fintype.card (Σ v : Fin (r+1), Fin (n v))) → Fin s),
      (∀ i, chart (B i) = R ((P (firstTreePatchEnum n i).1).black (firstTreePatchEnum n i).2)) →
      (∀ i, chart (W i) = R ((P (firstTreePatchEnum n i).1).white (firstTreePatchEnum n i).2)) →
      let word v := (firstSourceCombinedWord L M (p v)).map (fun x =>
        if x.2 then (W ((firstTreePatchEnum n).symm ⟨v,x.1⟩),false)
        else (B ((firstTreePatchEnum n).symm ⟨v,x.1⟩),true))
      let G : Matrix (Fin s) (Fin s) ℂ := Matrix.of fun i j => g (chart i-chart j)
      let X v := torusFirstTreesLocalConnectedInput chart (torusFirstTreesPlanarChartOutput site)
        (c/Real.sqrt scale) (c*Real.sqrt scale) (word v) (coefficient v) E
      ExteriorAlgebra.map (gaussianDiagonalScale (torusFirstTreesPlanarOutputSign (d := d)))
        (gaussianCovarianceJointCumulant G X) =
        movingFirstSourceCombinedRowsCumulant L M g E scale c site p coefficient := by
  intro P n R B W hB hW word G X
  let a := Fintype.card (Σ v : Fin (r+1), Fin (n v))
  let e (x : FirstTreePatchLabel n) : GeneratorSpace d :=
    if x.2 then firstTreeTwoColourVector
      (fun j => ((c * Real.sqrt scale : ℝ) : ℂ) *
        E (selectedPatchFourierCoord (-(P x.1.1).white x.1.2) - site j))
      (fun _ => 0)
    else firstTreeTwoColourVector (fun _ => 0)
      (fun j => ((c / Real.sqrt scale : ℝ) : ℂ) *
        E (selectedPatchFourierCoord (-(P x.1.1).black x.1.2) - site j))
  let J := gaussianExternalGeneratorMap (d := d) W B
  let S := gaussianDiagonalScale (torusFirstTreesPlanarOutputSign (d := d))
  let K := (LinearMap.id : GeneratorSpace s →ₗ[ℂ] GeneratorSpace s).prodMap S
  let Y v : GaussianExternalAlgebra a d := coefficient v •
    (((firstSourceCombinedWord L M (p v)).map fun x =>
      ExteriorAlgebra.ι ℂ (firstTreePatchFullVector e (⟨v,x.1⟩,x.2))).prod)
  let C : Matrix (Fin a) (Fin a) ℂ := fun i j =>
    g (selectedPatchFourierCoord (-(P (firstTreePatchEnum n j).1).black
      (firstTreePatchEnum n j).2) - firstTreePatchRows P i)
  have hG : G.submatrix W B = C := by
    ext i j
    simp only [G,C,Matrix.submatrix_apply,Matrix.of_apply,
      firstTreePatchRows,firstTreePatchWhitePosition]
    congr 1
    rw [hW,hB]
    change R _ - R _ = R (-_) - R (-_)
    rw [map_neg,map_neg]
    abel
  let rB := c/Real.sqrt scale
  let rW := c*Real.sqrt scale
  have hvec (v : Fin (r+1)) (x : Fin (n v) × Bool) :
      K (torusFirstTreesLocalConnectedField chart (torusFirstTreesPlanarChartOutput site) rB rW E
        (if x.2 then (W ((firstTreePatchEnum n).symm ⟨v,x.1⟩),false)
        else (B ((firstTreePatchEnum n).symm ⟨v,x.1⟩),true))) =
        J (firstTreePatchFullVector e (⟨v,x.1⟩,x.2)) := by
    rcases x with ⟨i,b⟩
    let z := (firstTreePatchEnum n).symm ⟨v,i⟩
    have hz : firstTreePatchEnum n z = ⟨v,i⟩ := (firstTreePatchEnum n).apply_symm_apply _
    have hW' := hW z
    have hB' := hB z
    rw [hz] at hW' hB'
    cases b
    · apply Prod.ext
      · simp [K,J,torusFirstTreesLocalConnectedField,firstTreePatchFullVector,
          gaussianExternalGeneratorMap,gaussianGeneratorMap_white]
      · change S (torusFirstTreesLocalConnectedField chart (torusFirstTreesPlanarChartOutput site)
          rB rW E (B z,true)).2 = e (⟨v,i⟩,false)
        rw [torusFirstTrees_planarExternal_eq_local site chart E heven rB rW (B z,true)]
        simp only [hB',e,ite_true,Bool.false_eq_true,ite_false,rB]
        congr 1
    · apply Prod.ext
      · simp [K,J,torusFirstTreesLocalConnectedField,firstTreePatchFullVector,
          gaussianExternalGeneratorMap,gaussianGeneratorMap_black]
      · change S (torusFirstTreesLocalConnectedField chart (torusFirstTreesPlanarChartOutput site)
          rB rW E (W z,false)).2 = e (⟨v,i⟩,true)
        rw [torusFirstTrees_planarExternal_eq_local site chart E heven rB rW (W z,false)]
        simp only [hW',e,ite_true,rW]
        congr 1
  have hin v : ExteriorAlgebra.map K (X v) = ExteriorAlgebra.map J (Y v) := by
    unfold X Y torusFirstTreesLocalConnectedInput
    simp only [word,map_smul,map_list_prod,List.map_map,Function.comp_def,ExteriorAlgebra.map_apply_ι]
    congr 1
    exact congrArg List.prod (List.map_congr_left (fun x _ =>
      congrArg (ExteriorAlgebra.ι ℂ) (hvec v x)))
  rw [← torusFirstStep_fastCumulant_naturality_of_external G S X]
  change gaussianCovarianceJointCumulant G (fun v => ExteriorAlgebra.map K (X v)) =
    gaussianCovarianceJointCumulant C Y
  simp_rw [hin]
  rw [gaussianCovarianceJointCumulant_naturality G W B,hG]


end TiltedIsing.Impl.RG
