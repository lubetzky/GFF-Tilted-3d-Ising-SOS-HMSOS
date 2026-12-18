-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingProjected
public import TiltedIsing.Impl.RG.TorusFirstTreesFatCumulantTransport
public import TiltedIsing.Impl.RG.TorusFirstTreesPhysicalPatchWord

/-! # The actual moving paired cumulant in patch coordinates

The original edge scalars and the phases of the ordered words are
retained through the column transformation (§5.3 [`sec:first-integration`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]).
-/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- Separate the original labelled edge weights from the moving paired
word. Source and interaction coefficients both use this identity. -/
theorem torusFirstTrees_movingSiteInput_eq_weightedWord
    {T : RGTorusShape} {d : ℕ} (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (m : ℝ × ℝ → ℂ) (rB rW : ℝ)
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (P : RGTorusPattern T) (coef : ℂ) :
    let field := torusFirstTreesMovingSiteVector T y m rB rW out
    let k := rgBerezinEdgeCoefficient T w y
    torusFirstTreesMovingSiteInput w y m rB rW out P coef =
      (coef * (P.val.toList.map k).prod) •
        ((torusFirstTreesPatternWord P).map
          (fun p => ExteriorAlgebra.ι ℂ (field (p.1, p.2 = 0)))).prod := by
  classical
  intro field k
  let ix := (rgBerezinCoordinateIndex T).symm
  let F (p : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) × Fin 2) :=
    ExteriorAlgebra.ι ℂ (field (p.1, p.2 = 0))
  let B (e : RGTorusEdgeOrbit T) := field (ix (rgBerezinBlackEndpoint e).1, true)
  let W (e : RGTorusEdgeOrbit T) := field (ix (rgBerezinWhiteEndpoint e).1, false)
  have h (l : List (RGTorusEdgeOrbit T)) :
      (l.map (fun e => k e • (ExteriorAlgebra.ι ℂ (B e) * ExteriorAlgebra.ι ℂ (W e)))).prod =
      (l.map k).prod • ((l.flatMap torusFirstTreesPatternEdgeWord).map F).prod := by
    induction l with
    | nil => simp
    | cons e l ih =>
      simp only [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]
      simp [torusFirstTreesPatternEdgeWord, F, B, W, ix, mul_assoc]
  change coef • (P.val.toList.map (fun e => k e •
    (ExteriorAlgebra.ι ℂ (B e) * ExteriorAlgebra.ι ℂ (W e)))).prod = _
  rw [h, smul_smul]
  rfl

/-- Reindex the original finite moving cumulant by patch occurrences
and apply its original Kasteleyn matrices. The transformed covariance
is the cross-input column action, and each scalar divides by the
determinant of its own original patch matrix. -/
theorem torusFirstTrees_movingCumulant_eq_selectedColumns_of_patchWord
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
      (rgTorusPatchMatrix (S v) (torusEntropyPatches_actualBerezinPatchKernel T w y)).det ≠ 0) :
    let field := torusFirstTreesMovingSiteVector T y slow rB rW out
    let ix := (rgBerezinCoordinateIndex T).symm
    let white i := let j := firstTreePatchEnum n i
      ix ((S j.1).white j.2).val.1
    let black i := let j := firstTreePatchEnum n i
      ix ((S j.1).black j.2).val.1
    let e : FirstTreePatchLabel n → GeneratorSpace d := fun p =>
      (if p.2 then field (ix ((S p.1.1).white p.1.2).val.1, false)
        else field (ix ((S p.1.1).black p.1.2).val.1, true)).2
    let C := torusFirstTreesMovingSiteCovariance T y fast
    let C₀ := C.submatrix white black
    let K v := rgTorusPatchMatrix (S v) (torusEntropyPatches_actualBerezinPatchKernel T w y)
    let z v := coef v * ((P v).val.toList.map (rgBerezinEdgeCoefficient T w y)).prod
    ∃ phase : V → ℂ, (∀ v, ‖phase v‖ = 1) ∧
      gaussianCovarianceJointCumulant C
        (fun v => torusFirstTreesMovingSiteInput w y slow rB rW out (P v) (coef v)) =
      (∏ v, phase v) • gaussianCovarianceJointCumulant
        (Matrix.of fun i j => ∑ k, torusFirstTreesInputColumnMatrix K j k * C₀ i k)
        (fun v => (z v / (K v).det) •
          firstTreePatchFullInput (torusFirstTreesTransformExternal K e) v) := by
  classical
  intro field ix white black e C C₀ K z
  let G := gaussianExternalGeneratorMap (d := d) white black
  have hphase (v : V) : ∃ p : ℂ, ‖p‖ = 1 ∧
      torusFirstTreesMovingSiteInput w y slow rB rW out (P v) (coef v) =
        p • ExteriorAlgebra.map G (z v • firstTreePatchFullInput e v) := by
    let f (p : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) × Fin 2) :=
      field (p.1, p.2 = 0)
    obtain ⟨p, hp, hw⟩ := firstTreeExteriorWord_perm_phase (hword v) f
    have hw' : ((torusFirstTreesPatternWord (P v)).map
        (fun x => ExteriorAlgebra.ι ℂ (f x))).prod =
        p • (ExteriorAlgebra.ιMulti ℂ (n v) (fun i => field (ix ((S v).white i).val.1, false)) *
          ExteriorAlgebra.ιMulti ℂ (n v) (fun i => field (ix ((S v).black i).val.1, true))) := by
      simpa [List.map_append, List.prod_append, ExteriorAlgebra.ιMulti_apply,
        List.map_ofFn, Function.comp_def, f, ix] using hw
    refine ⟨p, hp, ?_⟩
    rw [torusFirstTrees_movingSiteInput_eq_weightedWord]
    change z v • ((torusFirstTreesPatternWord (P v)).map
      (fun x => ExteriorAlgebra.ι ℂ (f x))).prod = _
    rw [hw', map_smul, smul_comm (z v) p]
    congr 2
    rw [firstTreePatchFullInput, map_mul, ExteriorAlgebra.map_apply_ιMulti,
      ExteriorAlgebra.map_apply_ιMulti]
    congr 1 <;> congr 1
    · funext i
      let l := (firstTreePatchEnum n).symm ⟨v,i⟩
      change field (ix ((S v).white i).val.1, false) =
        (gaussianGeneratorMap white black (blackVector l), e (⟨v,i⟩,true))
      simp only [field, torusFirstTreesMovingSiteVector, Bool.false_eq_true, ite_false,
        gaussianGeneratorMap_black, l, white]
      rw [(firstTreePatchEnum n).apply_symm_apply ⟨v, i⟩]
      rfl
    · funext i
      let l := (firstTreePatchEnum n).symm ⟨v,i⟩
      change field (ix ((S v).black i).val.1, true) =
        (gaussianGeneratorMap white black (whiteVector l), e (⟨v,i⟩,false))
      simp only [field, torusFirstTreesMovingSiteVector, ite_true,
        gaussianGeneratorMap_white, l, black]
      rw [(firstTreePatchEnum n).apply_symm_apply ⟨v, i⟩]
      rfl
  choose phase hunit he using hphase
  refine ⟨phase, hunit, ?_⟩
  simp_rw [he]
  rw [firstTreeCovarianceCumulant_smul_inputs, gaussianCovarianceJointCumulant_naturality]
  apply congrArg ((∏ v, phase v) • ·)
  apply torusFirstTrees_connectedCumulant_selectedColumns K C₀ z e
  intro v hv
  apply hdet v
  exact left_ne_zero_of_mul hv

end TiltedIsing.Impl.RG
