-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletChartRoots
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletMarkedHistories
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletMarkedHistories
import TiltedIsing.Impl.RG.TorusFirstTreesPhysicalPatchWord
import TiltedIsing.Impl.RG.FirstTreesSourceOrdering
import TiltedIsing.Impl.RG.TorusFirstStepExternalCumulants
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation
import Mathlib.Tactic

/-! # Signed chart transport for the moving sampled ultraviolet tuples -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann Lozenge RG
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
private theorem sampledUVAtom_eq_patternProduct
    {T : RGTorusShape} {S : Finset (RGTorusEdgeOrbit T)} (p : TorusFirstTreesInput T S) :
    hmsosSampledUVAtom p =
      ((torusFirstTreesPatternWord (torusFirstTreesInputPattern p)).map
        (fun x => ExteriorAlgebra.ι ℂ (torusFirstTreesPatternWordVector x))).prod := by
  rw [← sampledUVInputWord_product p]
  cases p with
  | inl Q => rfl
  | inr e =>
    simp [hmsosSampledUVInputWord, torusFirstTreesInputPattern, torusFirstTreesPatternWord,
      torusFirstTreesFreeSourcePattern]

set_option backward.isDefEq.respectTransparency false in
/-- Exact transport of the original sampled ultraviolet cumulant to
selected patch occurrences (the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
The phase accounts for the occurrence permutation and the signed fast
colour exchange. The original external field may be read in any linear
coordinates. The selected chart changes neither that readout nor the
moving sampled covariance. -/
theorem hmsosSampledUVChartCumulant_eq_phase_smul
    {T : RGTorusShape} {S : Finset (RGTorusEdgeOrbit T)}
    {V : Type*} [Fintype V] [LinearOrder V] {d : ℕ}
    (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup)
    (p : V → TorusFirstTreesInput T S)
    (ch : ∀ v, TorusFirstTreesInputChart (torusFirstTreesInputPattern (p v)))
    (coef : V → ℂ)
    (L : GeneratorSpace (torusFirstStepSiteCount T) →ₗ[ℂ] GeneratorSpace d) :
    let n v := (ch v).n
    let ST v := torusEntropyPatches_quotientPatchSupport T (ch v).a (ch v).b
      (torusFirstTreesInputPattern (p v)) (ch v).selected (ch v).black_range (ch v).white_range
    let ix := (rgBerezinCoordinateIndex T).symm
    let e (x : FirstTreePatchLabel n) :=
      if x.2 then L (whiteVector (ix ((ST x.1.1).white x.1.2).val.1))
      else -L (blackVector (ix ((ST x.1.1).black x.1.2).val.1))
    ∃ phase : V → ℂ, (∀ v, ‖phase v‖ = 1) ∧
      gaussianCovarianceJointCumulant (hmsosSampledUVSiteCovariance T y P)
        (fun v => ExteriorAlgebra.map (LinearMap.id.prod L) (coef v • hmsosSampledUVAtom (p v))) =
      (∏ v, phase v) • gaussianCovarianceJointCumulant (hmsosSampledUVPatchCovariance ST y P)
        (fun v => coef v • firstTreePatchFullInput e v) := by
  intro n ST ix e
  let C := hmsosSampledUVSiteCovariance T y P
  let white i := let j := firstTreePatchEnum n i
    ix ((ST j.1).white j.2).val.1
  let black i := let j := firstTreePatchEnum n i
    ix ((ST j.1).black j.2).val.1
  let G := gaussianExternalGeneratorMap (d := d) white black
  let swap := (torusFirstStepSignedColourSwap (torusFirstStepSiteCount T)).prodMap
    (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
  let field (x : Fin (torusFirstStepSiteCount T) × Fin 2) :=
    let u := torusFirstTreesPatternWordVector x
    (u, L u)
  let z v := coef v • firstTreePatchFullInput e v
  have hphase (v : V) : ∃ α : ℂ, ‖α‖ = 1 ∧
      ExteriorAlgebra.map (LinearMap.id.prod L) (coef v • hmsosSampledUVAtom (p v)) =
        α • ExteriorAlgebra.map swap (ExteriorAlgebra.map G (z v)) := by
    have hword := torusFirstTrees_patternWord_perm_patch T (ch v).a (ch v).b
      (torusFirstTreesInputPattern (p v)) (ch v).selected (ch v).size_eq
      (ch v).black_range (ch v).white_range
    obtain ⟨α, hα, hw⟩ := firstTreeExteriorWord_perm_phase hword field
    let W (i : Fin (n v)) := field (ix ((ST v).white i).val.1, 1)
    let B (i : Fin (n v)) := field (ix ((ST v).black i).val.1, 0)
    have hw' : ((torusFirstTreesPatternWord (torusFirstTreesInputPattern (p v))).map
        (fun x => ExteriorAlgebra.ι ℂ (field x))).prod =
        α • (ExteriorAlgebra.ιMulti ℂ (n v) W * ExteriorAlgebra.ιMulti ℂ (n v) B) := by
      simpa only [List.map_append, List.prod_append, ExteriorAlgebra.ιMulti_apply,
        List.map_ofFn, Function.comp_def, W, B, ST, ix] using hw
    have hW (i : Fin (n v)) :
        swap (G (firstTreePatchFullVector e (⟨v, i⟩, true))) = W i := by
      simp only [G, swap, firstTreePatchFullVector, ite_true, gaussianExternalGeneratorMap,
        LinearMap.prodMap_apply, gaussianGeneratorMap_black, torusFirstStep_signedColourSwap_black,
        LinearMap.id_apply, white, e, W, field, torusFirstTreesPatternWordVector,
        show (1 : Fin 2) ≠ 0 by decide, ite_false]
      rw [(firstTreePatchEnum n).apply_symm_apply ⟨v, i⟩]
    have hB (i : Fin (n v)) :
        swap (G (firstTreePatchFullVector e (⟨v, i⟩, false))) = -B i := by
      simp only [G, swap, firstTreePatchFullVector, Bool.false_eq_true, ite_false,
        gaussianExternalGeneratorMap, LinearMap.prodMap_apply, gaussianGeneratorMap_white,
        torusFirstStep_signedColourSwap_white, LinearMap.id_apply, black,
        e, B, field, torusFirstTreesPatternWordVector, ite_true]
      rw [(firstTreePatchEnum n).apply_symm_apply ⟨v, i⟩]
      rfl
    let sign : ℂ := (-1 : ℂ) ^ n v
    have hsign : ‖sign‖ = 1 := by simp [sign, norm_pow]
    have hsq : sign * sign = 1 := by
      rw [show sign = (-1 : ℂ) ^ n v from rfl, ← mul_pow]
      norm_num
    have hneg : ExteriorAlgebra.ιMulti ℂ (n v) (fun i => -B i) =
        sign • ExteriorAlgebra.ιMulti ℂ (n v) B := by
      simpa [sign, neg_one_smul] using
        (ExteriorAlgebra.ιMulti ℂ (n v)).toMultilinearMap.map_smul_univ
          (fun _ => (-1 : ℂ)) B
    refine ⟨α * sign, by rw [norm_mul, hα, hsign, mul_one], ?_⟩
    rw [sampledUVAtom_eq_patternProduct, map_smul, map_list_prod, List.map_map]
    simp only [Function.comp_def, ExteriorAlgebra.map_apply_ι]
    change coef v • (((torusFirstTreesPatternWord (torusFirstTreesInputPattern (p v))).map
      (fun x => ExteriorAlgebra.ι ℂ (field x))).prod) = _
    rw [hw']
    simp only [z, firstTreePatchFullInput, map_smul, map_mul, ExteriorAlgebra.map_apply_ιMulti,
      Function.comp_def, hW, hB, hneg, mul_smul_comm, smul_smul]
    rw [show α * sign * (coef v * sign) = coef v * α by
      calc
        _ = coef v * α * (sign * sign) := by ring
        _ = _ := by rw [hsq, mul_one]]
  choose phase hphase he using hphase
  refine ⟨phase, hphase, ?_⟩
  simp_rw [he]
  rw [firstTreeCovarianceCumulant_smul_inputs]
  exact congrArg ((∏ v, phase v) • ·) (hmsosSampledUVPatchCumulant_eq ST y P z)

private theorem sampledUVMap_preserves_scalar {d e : ℕ}
    (L : GeneratorSpace d →ₗ[ℂ] GeneratorSpace e) (A : Algebra d) :
    (monomialBasis e).coord ∅ (ExteriorAlgebra.map L A) = (monomialBasis d).coord ∅ A := by
  have h : (ExteriorAlgebra.algebraMapInv : Algebra e →ₐ[ℂ] ℂ).comp (ExteriorAlgebra.map L) =
      (ExteriorAlgebra.algebraMapInv : Algebra d →ₐ[ℂ] ℂ) := by
    ext x
    simp [ExteriorAlgebra.algebraMapInv]
  change grassmannScalarPart e (ExteriorAlgebra.map L A) = grassmannScalarPart d A
  rw [grassmannScalarPart_eq_augmentation, grassmannScalarPart_eq_augmentation]
  exact DFunLike.congr_fun h A

set_option backward.isDefEq.respectTransparency false in
/-- The absolute vacuum coefficient of the physical moving cumulant is
the selected-chart vacuum coefficient. Any compatible exterior readout
can be used for that chart, since its linear substitution preserves the
vacuum (the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVChartVacuum_norm_eq
    {T : RGTorusShape} {S : Finset (RGTorusEdgeOrbit T)}
    {V : Type*} [Fintype V] [LinearOrder V] {d : ℕ}
    (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup)
    (p : V → TorusFirstTreesInput T S)
    (ch : ∀ v, TorusFirstTreesInputChart (torusFirstTreesInputPattern (p v)))
    (coef : V → ℂ)
    (L : GeneratorSpace (torusFirstStepSiteCount T) →ₗ[ℂ] GeneratorSpace d) :
    let n v := (ch v).n
    let ST v := torusEntropyPatches_quotientPatchSupport T (ch v).a (ch v).b
      (torusFirstTreesInputPattern (p v)) (ch v).selected (ch v).black_range (ch v).white_range
    let ix := (rgBerezinCoordinateIndex T).symm
    let e (x : FirstTreePatchLabel n) :=
      if x.2 then L (whiteVector (ix ((ST x.1.1).white x.1.2).val.1))
      else -L (blackVector (ix ((ST x.1.1).black x.1.2).val.1))
    ‖(monomialBasis _).coord ∅ (gaussianCovarianceJointCumulant
      (hmsosSampledUVSiteCovariance T y P)
      (fun v => ExteriorAlgebra.map (LinearMap.id.prod LinearMap.id)
        (coef v • hmsosSampledUVAtom (p v))))‖ =
    ‖(monomialBasis d).coord ∅ (gaussianCovarianceJointCumulant
      (hmsosSampledUVPatchCovariance ST y P) (fun v => coef v • firstTreePatchFullInput e v))‖ := by
  intro n ST ix e
  let C := hmsosSampledUVSiteCovariance T y P
  let X v := ExteriorAlgebra.map (LinearMap.id.prod LinearMap.id) (coef v • hmsosSampledUVAtom (p v))
  have hmap := torusFirstStep_fastCumulant_naturality_of_external C L X
  have he (v : V) : ExteriorAlgebra.map ((LinearMap.id (R := ℂ)).prodMap L) (X v) =
      ExteriorAlgebra.map (LinearMap.id.prod L) (coef v • hmsosSampledUVAtom (p v)) := by
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
    rfl
  simp only [he] at hmap
  obtain ⟨phase, hphase, h⟩ := hmsosSampledUVChartCumulant_eq_phase_smul y P p ch coef L
  dsimp only at h
  rw [← sampledUVMap_preserves_scalar L (gaussianCovarianceJointCumulant C X), ← hmap, h,
    map_smul, norm_smul, norm_prod]
  simp [hphase, ST, e, ix, n]

end TiltedIsing.Impl.Transfer

end
