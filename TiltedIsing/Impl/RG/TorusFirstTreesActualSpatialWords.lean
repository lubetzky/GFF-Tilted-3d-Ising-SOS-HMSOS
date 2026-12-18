-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesActualChartBudgets
public import TiltedIsing.Impl.RG.TorusFirstTreesPhysicalExternalFields
public import TiltedIsing.Impl.RG.TorusFirstTreesPhysicalPatchWord
import TiltedIsing.Impl.RG.FirstTreesSourceOrdering
import TiltedIsing.Impl.RG.FirstTreesVertexWeights
import Mathlib.Tactic

/-! # The connected spatial coefficients on the fixed physical torus carrier -/

public section
namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- The physical fast covariance in the signed patch convention:
the white position is the Gaussian row, and the black position the
Gaussian column. The normalization is inherited from the actual Fourier map. -/
@[expose] noncomputable def torusFirstTreesPhysicalSiteCovariance
    (T : RGTorusShape) (D : FirstIntegrationCutoff) (y : Fin 3 → ℂ) :
    Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ :=
  Matrix.of fun i j =>
    let ix := rgBerezinCoordinateIndex T
    torusFirstStepModeGauge y * torusFirstStepActualFastPhysicalValue D y (ix i - ix j)

/-- The physical site field in the patch convention, with the ordinary
actual external convolution at that site and the chosen balance factors. -/
@[expose] noncomputable def torusFirstTreesPhysicalSiteVector
    (T : RGTorusShape) (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (rB rW : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) × Fin 2) :
    GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) × GeneratorSpace d :=
  let m := torusFirstStepModeQuotientEquiv T
  let site := m (rgBerezinCoordinateIndex T p.1)
  let F := torusFirstStepActualExternalQuotientValue (T := T) D y 0
  if p.2 = 0 then (whiteVector p.1, fun j =>
    if (out j).2 = true then -(rB : ℂ) * F (m (out j).1 - site) else 0)
  else (blackVector p.1, fun j =>
    if (out j).2 = false then (rW : ℂ) * F (site - m (out j).1) else 0)

/-- Complete spatial input in the original labelled edge order. The
balance factors and colour sign are shared by all input types. -/
@[expose] noncomputable def torusFirstTreesPhysicalSiteInput
    {T : RGTorusShape} (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (rB rW : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (P : RGTorusPattern T) (coef : ℂ) :
    GaussianExternalAlgebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) d :=
  coef • ((torusFirstTreesPatternWord P).map
    (fun p => ExteriorAlgebra.ι ℂ (torusFirstTreesPhysicalSiteVector T D y rB rW out p))).prod

/-- Reindex the actual paired words on any quotient patch support
with the same occurrence words up to permutation. This retains the
signs and does not require a fundamental-domain cut for that support. -/
theorem torusFirstStep_physicalSiteCumulant_eq_phase_smul_of_patchWord
    {T : RGTorusShape} {V : Type*} [Fintype V] [LinearOrder V] {d : ℕ}
    {n t : V → ℕ}
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (P : V → RGTorusPattern T) (ST : ∀ v, RGTorusPatchSupport T (n v) (t v))
    (hword : ∀ v, (torusFirstTreesPatternWord (P v)).Perm
      (List.ofFn (fun i : Fin (n v) =>
        ((rgBerezinCoordinateIndex T).symm ((ST v).white i).val.1, (1 : Fin 2))) ++
       List.ofFn (fun i : Fin (n v) =>
        ((rgBerezinCoordinateIndex T).symm ((ST v).black i).val.1, (0 : Fin 2)))))
    (coef : V → ℂ) :
    let e := torusFirstTreesPhysicalExternalVector ST D y rB rW out
    ∃ phase : V → ℂ, (∀ v, ‖phase v‖ = 1) ∧
      gaussianCovarianceJointCumulant
        (torusFirstTreesPhysicalSiteCovariance T D.cutoff y)
        (fun v => torusFirstTreesPhysicalSiteInput D y rB rW out (P v) (coef v)) =
      (∏ v, phase v) • gaussianCovarianceJointCumulant
        (torusFirstTreesPhysicalPatchCovariance ST D.cutoff y)
        (fun v => coef v • firstTreePatchFullInput e v) := by
  classical
  intro e
  let C := torusFirstTreesPhysicalSiteCovariance T D.cutoff y
  let ix := rgBerezinCoordinateIndex T
  let white i := let j := firstTreePatchEnum n i
    ix.symm ((ST j.1).white j.2).val.1
  let black i := let j := firstTreePatchEnum n i
    ix.symm ((ST j.1).black j.2).val.1
  let G := gaussianExternalGeneratorMap (d := d) white black
  let z v := coef v • firstTreePatchFullInput e v
  have hC : C.submatrix white black = torusFirstTreesPhysicalPatchCovariance ST D.cutoff y := by
    ext i j
    simp only [C, torusFirstTreesPhysicalSiteCovariance, Matrix.of_apply, Matrix.submatrix_apply,
      torusFirstTreesPhysicalPatchCovariance, white, black, ix, Equiv.apply_symm_apply]
  have hnaturality := gaussianCovarianceJointCumulant_naturality C white black z
  rw [hC] at hnaturality
  have hphase (v : V) : ∃ p : ℂ, ‖p‖ = 1 ∧
      torusFirstTreesPhysicalSiteInput D y rB rW out (P v) (coef v) =
        p • ExteriorAlgebra.map G (z v) := by
    let field := torusFirstTreesPhysicalSiteVector T D y rB rW out
    obtain ⟨p, hp, hw⟩ := firstTreeExteriorWord_perm_phase (hword v) field
    have hw' : ((torusFirstTreesPatternWord (P v)).map
        (fun x => ExteriorAlgebra.ι ℂ (field x))).prod =
        p • (ExteriorAlgebra.ιMulti ℂ (n v) (fun i => field (ix.symm ((ST v).white i).val.1, 1)) *
          ExteriorAlgebra.ιMulti ℂ (n v) (fun i => field (ix.symm ((ST v).black i).val.1, 0))) := by
      simpa only [List.map_append, List.prod_append, ExteriorAlgebra.ιMulti_apply,
        List.map_ofFn, Function.comp_def, ix] using hw
    refine ⟨p, hp, ?_⟩
    unfold torusFirstTreesPhysicalSiteInput
    change coef v • (((torusFirstTreesPatternWord (P v)).map
      (fun x => ExteriorAlgebra.ι ℂ (field x))).prod) = p • ExteriorAlgebra.map G (z v)
    rw [hw', show z v = coef v • firstTreePatchFullInput e v from rfl, map_smul, smul_comm (coef v) p]
    congr 2
    rw [firstTreePatchFullInput, map_mul, ExteriorAlgebra.map_apply_ιMulti, ExteriorAlgebra.map_apply_ιMulti]
    congr 1 <;> congr 1
    · funext i
      let l := (firstTreePatchEnum n).symm ⟨v,i⟩
      change field (ix.symm ((ST v).white i).val.1, 1) =
        (gaussianGeneratorMap white black (blackVector l), e (⟨v,i⟩,true))
      simp only [field, torusFirstTreesPhysicalSiteVector, show (1 : Fin 2) ≠ 0 by decide,
        ite_false, gaussianGeneratorMap_black, l, white, Equiv.apply_symm_apply, ix]
      rw [(firstTreePatchEnum n).apply_symm_apply ⟨v,i⟩]
      rfl
    · funext i
      let l := (firstTreePatchEnum n).symm ⟨v,i⟩
      change field (ix.symm ((ST v).black i).val.1, 0) =
        (gaussianGeneratorMap white black (whiteVector l), e (⟨v,i⟩,false))
      simp only [field, torusFirstTreesPhysicalSiteVector, ite_true,
        gaussianGeneratorMap_white, l, black, Equiv.apply_symm_apply, ix]
      rw [(firstTreePatchEnum n).apply_symm_apply ⟨v,i⟩]
      rfl
  choose phase hphase he using hphase
  refine ⟨phase, hphase, ?_⟩
  simp_rw [he]
  rw [firstTreeCovarianceCumulant_smul_inputs, hnaturality]

/-- Reindex the actual paired words on the patch labels and retain
their phases in the signed cumulant. -/
theorem torusFirstStep_physicalSiteCumulant_eq_phase_smul
    {T : RGTorusShape} {V : Type*} [Fintype V] [LinearOrder V] {d : ℕ}
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (P : V → RGTorusPattern T) (ch : ∀ v, TorusFirstTreesInputChart (P v))
    (coef : V → ℂ) :
    let n v := (ch v).n
    let ST v := torusEntropyPatches_quotientPatchSupport T (ch v).a (ch v).b (P v)
      (ch v).selected (ch v).black_range (ch v).white_range
    let e := torusFirstTreesPhysicalExternalVector ST D y rB rW out
    ∃ phase : V → ℂ, (∀ v, ‖phase v‖ = 1) ∧
      gaussianCovarianceJointCumulant
        (torusFirstTreesPhysicalSiteCovariance T D.cutoff y)
        (fun v => torusFirstTreesPhysicalSiteInput D y rB rW out (P v) (coef v)) =
      (∏ v, phase v) • gaussianCovarianceJointCumulant
        (torusFirstTreesPhysicalPatchCovariance ST D.cutoff y)
        (fun v => coef v • firstTreePatchFullInput e v) := by
  intro n ST e
  exact torusFirstStep_physicalSiteCumulant_eq_phase_smul_of_patchWord D y rB rW out P ST
    (fun v => torusFirstTrees_patternWord_perm_patch T (ch v).a (ch v).b (P v)
      (ch v).selected (ch v).size_eq (ch v).black_range (ch v).white_range) coef

/-- For arbitrary repeated pattern inputs, their original paired word
has the same connected coefficient norms as the corresponding patch
word. Each input's exact unit reordering phase disappears only in the
norm. The spatial covariance and the external algebra are fixed. -/
theorem torusFirstTrees_physicalSiteCumulant_norm_eq
    {T : RGTorusShape} {V : Type*} [Fintype V] [LinearOrder V] {d : ℕ}
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (P : V → RGTorusPattern T) (ch : ∀ v, TorusFirstTreesInputChart (P v))
    (coef : V → ℂ) (U : Finset (Fin (2*d))) :
    let n v := (ch v).n
    let ST v := torusEntropyPatches_quotientPatchSupport T (ch v).a (ch v).b (P v)
      (ch v).selected (ch v).black_range (ch v).white_range
    let e := torusFirstTreesPhysicalExternalVector ST D y rB rW out
    ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant
      (torusFirstTreesPhysicalSiteCovariance T D.cutoff y)
      (fun v => torusFirstTreesPhysicalSiteInput D y rB rW out (P v) (coef v)))‖ =
    ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant
      (torusFirstTreesPhysicalPatchCovariance ST D.cutoff y)
      (fun v => coef v • firstTreePatchFullInput e v))‖ := by
  intro n ST e
  obtain ⟨phase, hphase, he⟩ :=
    torusFirstStep_physicalSiteCumulant_eq_phase_smul D y rB rW out P ch coef
  rw [he, map_smul, norm_smul, norm_prod]
  simp [hphase, ST, e]

end TiltedIsing.Impl.RG
