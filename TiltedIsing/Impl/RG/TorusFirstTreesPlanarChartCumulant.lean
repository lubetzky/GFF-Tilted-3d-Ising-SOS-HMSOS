-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesPlanarWordComparison
public import TiltedIsing.Impl.RG.TorusFirstTreesLocalConnectedPiece
public import TiltedIsing.Impl.RG.FirstTreesMarkedConvolution
import TiltedIsing.Impl.RG.TorusFirstStepExternalCumulants
import Mathlib.Tactic

/-! # The planar Gaussian cumulant in a finite chart of original positions -/

@[expose] public section
open Classical
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers

/-- In the planar row/column layout the first colour is the physical
white field, and the planar Fourier position is minus the reflected
original lattice position. -/
@[expose] def torusFirstTreesPlanarChartOutput {d : ℕ} (site : Fin d → HexCoord)
    (j : Fin (2*d)) : HexVertex :=
  (-firstTreeOutputCoordinate site j,decide (d ≤ j.val))

/-- The fixed sign on the physical black output converts the signed
patch coordinates to the planar external-field convention. -/
@[expose] def torusFirstTreesPlanarOutputSign {d : ℕ} (j : Fin (2*d)) : ℂ :=
  if j.val < d then 1 else -1

/-- The two ordinary external legs of a local connected coefficient
are the same planar external convolution. The ordinary even kernel
accounts for the opposite Fourier displacement of the white leg. -/
theorem torusFirstTrees_planarExternal_eq_local {d n : ℕ} (site : Fin d → HexCoord)
    (chart : Fin n → HexCoord) (g : HexCoord → ℂ)
    (hg : ∀ x, g (-x) = g x) (rB rW : ℝ) (p : Fin n × Bool) :
    let S := gaussianDiagonalScale (torusFirstTreesPlanarOutputSign (d := d))
    S (torusFirstTreesLocalConnectedField chart (torusFirstTreesPlanarChartOutput site)
      rB rW g p).2 =
      if p.2 then firstTreeTwoColourVector (fun _ => 0)
        (fun j => (rB : ℂ)*g (-chart p.1-site j))
      else firstTreeTwoColourVector (fun j => (rW : ℂ)*g (-chart p.1-site j))
        (fun _ => 0) := by
  intro S
  obtain ⟨i,b⟩ := p
  funext j
  let sign (k : Fin (d+d)) : ℂ := if k.val < d then 1 else -1
  have hwhite (k : Fin (d+d)) :
      sign k * (if d ≤ k.val then 0 else (rW : ℂ)*g (chart i - -Fin.append site site k)) =
        Fin.append (fun j => (rW : ℂ)*g (-chart i-site j)) (fun _ => 0) k := by
    refine Fin.addCases ?_ ?_ k
    · intro l
      have h' : g (chart i + site l) = g (-chart i-site l) := by
        rw [← hg (chart i + site l)]
        congr 1
        abel
      simp [sign,l.isLt,not_le.mpr l.isLt,h']
    · intro l
      rw [Fin.append_right,Fin.append_right]
      have h : d ≤ (Fin.natAdd d l).val := by simp
      simp [sign,h,not_lt.mpr h]
  have hblack (k : Fin (d+d)) :
      sign k * (if d ≤ k.val then -(rB : ℂ)*g (-Fin.append site site k - chart i) else 0) =
        Fin.append (fun _ => 0) (fun j => (rB : ℂ)*g (-chart i-site j)) k := by
    refine Fin.addCases ?_ ?_ k
    · intro l
      simp [sign,l.isLt,not_le.mpr l.isLt]
    · intro l
      rw [Fin.append_right,Fin.append_right]
      have h : d ≤ (Fin.natAdd d l).val := by simp
      simp [sign,h,not_lt.mpr h,sub_eq_add_neg,add_comm]
  cases b
  · by_cases hj : j.val < d <;> by_cases hd : d ≤ j.val <;>
      simpa [S,sign,gaussianDiagonalScale,torusFirstTreesLocalConnectedField,
        torusFirstTreesPlanarChartOutput,torusFirstTreesPlanarOutputSign,
        firstTreeOutputCoordinate,firstTreeTwoColourVector,hj,hd] using hwhite (j.cast (two_mul d))
  · by_cases hj : j.val < d <;> by_cases hd : d ≤ j.val <;>
      simpa [S,sign,gaussianDiagonalScale,torusFirstTreesLocalConnectedField,
        torusFirstTreesPlanarChartOutput,torusFirstTreesPlanarOutputSign,
        firstTreeOutputCoordinate,firstTreeTwoColourVector,hj,hd] using hblack (j.cast (two_mul d))

/-- Reindex the original planar connected cumulant to a chart of the
physical occurrence positions. Repeated positions in distinct inputs
are handled by Gaussian pullback. This comparison concerns the raw
coefficient before applying any chosen fat transformation. -/
theorem torusFirstTrees_planarChartCumulant_eq {r d s : ℕ}
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (hprofile : D.profile = firstParametersProfile) (c : ℝ)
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
      let g := firstIntegrationFastKernel D.cutoff
      let E := firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun (2*D.cutoff.d.1) 0
      let G : Matrix (Fin s) (Fin s) ℂ := Matrix.of fun i j => g (chart i-chart j)
      let X v := torusFirstTreesLocalConnectedInput chart (torusFirstTreesPlanarChartOutput site)
        (c/Real.sqrt D.cutoff.d.1) (c*Real.sqrt D.cutoff.d.1) (word v) (coefficient v) E
      ExteriorAlgebra.map (gaussianDiagonalScale (torusFirstTreesPlanarOutputSign (d := d)))
        (gaussianCovarianceJointCumulant G X) =
        firstSourceCombinedCumulant L M D.cutoff D.profile.toFun D.cutoff.d.1 c site p coefficient := by
  intro P n R B W hB hW word g E G X
  let a := Fintype.card (Σ v : Fin (r+1), Fin (n v))
  let e := firstTreePatchOriginalExternal P D.cutoff D.profile.toFun D.cutoff.d.1 c site
  let J := gaussianExternalGeneratorMap (d := d) W B
  let S := gaussianDiagonalScale (torusFirstTreesPlanarOutputSign (d := d))
  let K := (LinearMap.id : GeneratorSpace s →ₗ[ℂ] GeneratorSpace s).prodMap S
  let Y v : GaussianExternalAlgebra a d := coefficient v •
    (((firstSourceCombinedWord L M (p v)).map fun x =>
      ExteriorAlgebra.ι ℂ (firstTreePatchFullVector e (⟨v,x.1⟩,x.2))).prod)
  have hG : G.submatrix W B = firstTreePatchOriginalCovariance P D.cutoff := by
    ext i j
    simp only [G,g,Matrix.submatrix_apply,Matrix.of_apply,firstTreePatchOriginalCovariance,
      firstTreePatchRows,firstTreePatchWhitePosition]
    congr 1
    rw [hW,hB]
    change R _ - R _ = R (-_) - R (-_)
    rw [map_neg,map_neg]
    abel
  have heven (x : HexCoord) : E (-x) = E x := by
    dsimp only [E]
    rw [hprofile]
    apply torusFirstTrees_canonicalExternalKernel_even
  let rB := c/Real.sqrt D.cutoff.d.1
  let rW := c*Real.sqrt D.cutoff.d.1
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
          gaussianExternalGeneratorMap,gaussianGeneratorMap_white,z]
      · change S (torusFirstTreesLocalConnectedField chart (torusFirstTreesPlanarChartOutput site)
          rB rW E (B z,true)).2 = e (⟨v,i⟩,false)
        rw [torusFirstTrees_planarExternal_eq_local site chart E heven rB rW (B z,true)]
        simp only [hB',e,firstTreePatchOriginalExternal,ite_true,Bool.false_eq_true,ite_false,
          rB,E]
        congr 1
    · apply Prod.ext
      · simp [K,J,torusFirstTreesLocalConnectedField,firstTreePatchFullVector,
          gaussianExternalGeneratorMap,gaussianGeneratorMap_black,z]
      · change S (torusFirstTreesLocalConnectedField chart (torusFirstTreesPlanarChartOutput site)
          rB rW E (W z,false)).2 = e (⟨v,i⟩,true)
        rw [torusFirstTrees_planarExternal_eq_local site chart E heven rB rW (W z,false)]
        simp only [hW',e,firstTreePatchOriginalExternal,ite_true,Bool.false_eq_true,ite_false,
          rW,E]
        congr 1
  have hin v : ExteriorAlgebra.map K (X v) = ExteriorAlgebra.map J (Y v) := by
    unfold X Y torusFirstTreesLocalConnectedInput
    simp only [word,map_smul,map_list_prod,List.map_map,Function.comp_def,ExteriorAlgebra.map_apply_ι]
    congr 1
    exact congrArg List.prod (List.map_congr_left (fun x _ =>
      congrArg (ExteriorAlgebra.ι ℂ) (hvec v x)))
  rw [← torusFirstStep_fastCumulant_naturality_of_external G S X]
  change gaussianCovarianceJointCumulant G (fun v => ExteriorAlgebra.map K (X v)) =
    gaussianCovarianceJointCumulant (firstTreePatchOriginalCovariance P D.cutoff) Y
  simp_rw [hin]
  rw [gaussianCovarianceJointCumulant_naturality G W B,hG]

end TiltedIsing.Impl.RG
