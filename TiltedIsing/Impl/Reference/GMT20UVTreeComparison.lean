-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT20UVVertexComparison
public import TiltedIsing.Impl.Reference.GMT20UVConnectedLog
import TiltedIsing.Impl.RG.DiracParityReferenceFinite
import TiltedIsing.Impl.Reference.GMT17PureLocalFirstReadout
import Mathlib.Tactic

/-!
# The finite scale-zero connected coefficient in canonical field units

The field addition and its exterior basis are preserved before taking the
connected coefficient. The inverse field map is applied to the retained
probes before restricting to the native scale-zero carrier.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TwoBlock
open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Dimers

private theorem colourGen_ext {n : ℕ} {V : Type*} [AddCommMonoid V] [Module ℂ V]
    {f g : GeneratorSpace n →ₗ[ℂ] V}
    (hB : ∀ i, f (blackVector i) = g (blackVector i))
    (hW : ∀ i, f (whiteVector i) = g (whiteVector i)) : f = g := by
  apply (Pi.basisFun ℂ (Fin (2 * n))).ext
  intro j
  rw [Pi.basisFun_apply]
  by_cases h : j.val < n
  · exact hB ⟨j.val, h⟩
  · let i : Fin n := ⟨j.val - n, by have := j.isLt; omega⟩
    have hj : (⟨n + i.val, by have := i.isLt; omega⟩ : Fin (2 * n)) = j := by
      apply Fin.ext
      dsimp only [i]
      omega
    have hw : whiteVector i = (Pi.single j 1 : GeneratorSpace n) := by
      unfold whiteVector
      rw [hj]
    simpa only [hw] using hW i

/-- Put a black-white field pair back in the adjacent native external
coordinates, without adding an integrated field. -/
noncomputable def gmt20NativeUVExternalGen (m : ℕ) : GeneratorSpace m →ₗ[ℂ] Gen m :=
  (Pi.basisFun ℂ (Fin (2 * m))).constr ℂ fun j =>
    if h : j.val < m then Pi.single (phiIdx ⟨j.val, h⟩ false) 1
    else Pi.single (phiIdx ⟨j.val - m, by have := j.isLt; omega⟩ true) 1

private theorem nativeUVExternalGen_black {m : ℕ} (i : Fin m) :
    gmt20NativeUVExternalGen m (blackVector i) = Pi.single (phiIdx i false) 1 := by
  have he : blackVector i = (Pi.basisFun ℂ (Fin (2 * m))) (i.castLE (by omega)) := by
    rw [Pi.basisFun_apply]
    rfl
  rw [he, gmt20NativeUVExternalGen, Module.Basis.constr_basis]
  simp only [Fin.val_castLE, i.isLt, dite_true]

private theorem nativeUVExternalGen_white {m : ℕ} (i : Fin m) :
    gmt20NativeUVExternalGen m (whiteVector i) = Pi.single (phiIdx i true) 1 := by
  have he : whiteVector i = (Pi.basisFun ℂ (Fin (2 * m))) ⟨m + i.val, by omega⟩ := by
    rw [Pi.basisFun_apply]
    rfl
  rw [he, gmt20NativeUVExternalGen, Module.Basis.constr_basis]
  simp only [show ¬ m + i.val < m by omega, Nat.add_sub_cancel_left]
  rfl

private theorem nativeUVExternal_restore_phi {m : ℕ} (p : Bool) (i : Fin m) :
    ExteriorAlgebra.map (gmt20NativeUVExternalGen m)
      (gmt20NativeUVBareColourMap m (phi p i)) = phi p i := by
  change ExteriorAlgebra.map (gmt20NativeUVExternalGen m)
    (ExteriorAlgebra.map (xiGen.comp shiftGen)
      (ExteriorAlgebra.ι ℂ (Pi.single (phiIdx i p) 1))) = _
  simp only [ExteriorAlgebra.map_apply_ι, LinearMap.comp_apply]
  have h := congrArg Prod.fst (split_shift_phiIdx i p)
  change xiGen (shiftGen (Pi.single (phiIdx i p) 1)) = _ at h
  rw [h]
  cases p
  · simp only [Bool.false_eq_true, ite_false, nativeUVExternalGen_black, phi, gen]
  · simp only [ite_true, nativeUVExternalGen_white, phi, gen]

private theorem nativeUVExternal_restore_vertex (P : GMT20Parameters) (v : GMT20NativePotential)
    (g : ℂ) (L : ℝ) (N : ℤ) :
    let m := irDim (gmt20NativeUVRadius N) L
    let V := gmt20NativeUVVertex P gmt20ProjectNativeUVProfile v g L N
    ExteriorAlgebra.map (gmt20NativeUVExternalGen m) (gmt20NativeUVBareColourMap m V) = V := by
  classical
  intro m V
  let F := (ExteriorAlgebra.map (gmt20NativeUVExternalGen m)).comp (gmt20NativeUVBareColourMap m)
  change F V = V
  have h (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
      F (if gmt20ProjectNativeUVProfile.cutoff P L N n = 0 then 0
          else phiMode (gmt20NativeUVRadius N) L p n w) =
        (if gmt20ProjectNativeUVProfile.cutoff P L N n = 0 then 0
          else phiMode (gmt20NativeUVRadius N) L p n w) := by
    by_cases hcut : gmt20ProjectNativeUVProfile.cutoff P L N n = 0
    · simp only [ite_eq_left hcut, map_zero]
    · simp only [ite_eq_right hcut, phiMode]
      split_ifs
      · exact nativeUVExternal_restore_phi _ _
      · exact map_zero F
  simp only [V, gmt20NativeUVVertex, map_smul, map_sum, map_mul, h]

private theorem nativeUVExternal_split_add {m : ℕ} :
    let A := gmt20NativeUVExternalGen m
    (LinearMap.prod xiGen phiGen).comp (shiftGen.comp A) =
      (LinearMap.id.prodMap (phiGen.comp A)).comp (diracFieldDiagonal m) := by
  intro A
  apply colourGen_ext
  · intro i
    simp only [LinearMap.comp_apply, nativeUVExternalGen_black, A, split_shift_phiIdx,
      Bool.false_eq_true, ite_false]
    change (blackVector i, phiGen (Pi.single (phiIdx i false) 1)) =
      (blackVector i, phiGen (gmt20NativeUVExternalGen m (blackVector i)))
    rw [nativeUVExternalGen_black]
  · intro i
    simp only [LinearMap.comp_apply, nativeUVExternalGen_white, A, split_shift_phiIdx,
      ite_true]
    change (whiteVector i, phiGen (Pi.single (phiIdx i true) 1)) =
      (whiteVector i, phiGen (gmt20NativeUVExternalGen m (whiteVector i)))
    rw [nativeUVExternalGen_white]

private theorem nativeUVExternal_embed {m : ℕ} :
    let A := gmt20NativeUVExternalGen m
    phiEmbedGen.comp (phiGen.comp A) = A := by
  intro A
  apply colourGen_ext
  · intro i
    simp only [LinearMap.comp_apply, A, nativeUVExternalGen_black, phiGen_single]
    apply phiEmbedGen_phiPart
    have := i.isLt
    simp only [phiIdx, Bool.false_eq_true, ite_false]
    omega
  · intro i
    simp only [LinearMap.comp_apply, A, nativeUVExternalGen_white, phiGen_single]
    apply phiEmbedGen_phiPart
    have := i.isLt
    simp only [phiIdx, ite_true]
    omega

private theorem nativeUVStepLog_eq_colourConnected {m : ℕ} (C : Fin m → ℂ)
    (V : Algebra m) (r : ℕ) :
    let A := gmt20NativeUVExternalGen m
    stepLogCoefficient C (substitute (ExteriorAlgebra.map A V)) r =
      ExteriorAlgebra.map A (diracSuccessiveConnectedCoefficient [Matrix.diagonal C] V r) := by
  intro A
  have hs : splitAlg (substitute (ExteriorAlgebra.map A V)) =
      ExteriorAlgebra.map (LinearMap.id.prodMap (phiGen.comp A))
        (ExteriorAlgebra.map (diracFieldDiagonal m) V) := by
    simp only [splitAlg, substitute, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
    exact congrArg (fun f => ExteriorAlgebra.map f V) (nativeUVExternal_split_add (m := m))
  have hc : diracSuccessiveConnectedCoefficient [Matrix.diagonal C] V r =
      diracConnectedCoefficient (Matrix.diagonal C)
        (ExteriorAlgebra.map (diracFieldDiagonal m) V) r := by
    simp [diracSuccessiveConnectedCoefficient, diracSuccessiveMoment, diracGaussianIntegration,
      diracLogMomentCoefficient, diracConnectedCoefficient, map_pow]
  rw [hc, stepLogCoefficient_eq_cumulant, hs, ← diracConnectedCoefficient_eq_cumulant]
  rw [diracConnectedCoefficient_naturality (Matrix.diagonal C) LinearMap.id (phiGen.comp A)
    (by simp), ← AlgHom.comp_apply, phiEmbed, ExteriorAlgebra.map_comp_map, nativeUVExternal_embed]

/-- The inverse of the signed field map on the finite canonical carrier.
It restores both the chirality labels and the field factors. -/
noncomputable def gmt20NativeUVInverseFieldMap (P : GMT20Parameters)
    (L : ℝ) (hL : 0 < L) (N : ℕ) :
    GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) →ₗ[ℂ]
      GeneratorSpace (irDim (gmt20NativeUVRadius N) L) :=
  let e := ((irEquiv (gmt20NativeUVRadius N) L).symm.trans
    (gmt20NativeUVModeEquiv L hL N)).trans (referenceDensityTorusFieldModeEquiv L hL N)
  let a := ((Real.sqrt P.sqrtDisc : ℝ) : ℂ)
  firstStepGaussianLinearGeneratorMap
    (fun i j => if e.symm i = j then -a else 0) (fun i j => if e.symm i = j then a else 0)

private theorem nativeUVInverseFieldMap_comp (P : GMT20Parameters)
    (L : ℝ) (hL : 0 < L) (N : ℕ) :
    (gmt20NativeUVInverseFieldMap P L hL N).comp (gmt20NativeUVSignedFieldMap P L hL N) =
      LinearMap.id := by
  classical
  have ha : ((Real.sqrt P.sqrtDisc : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr P.sqrtDisc_pos).ne'
  apply colourGen_ext
  · intro i
    simp only [LinearMap.comp_apply, gmt20NativeUVSignedFieldMap, gmt20NativeUVInverseFieldMap,
      firstStepGaussianLinearGeneratorMap_black, ite_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, map_smul, Equiv.symm_apply_apply, smul_smul, neg_mul_neg,
      inv_mul_cancel₀ ha, one_smul, LinearMap.id_apply]
  · intro i
    simp only [LinearMap.comp_apply, gmt20NativeUVSignedFieldMap, gmt20NativeUVInverseFieldMap,
      firstStepGaussianLinearGeneratorMap_white, ite_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, map_smul, Equiv.symm_apply_apply, smul_smul,
      inv_mul_cancel₀ ha, one_smul, LinearMap.id_apply]

/-- Each finite connected-log coefficient on the radius-two native carrier
is the canonical band coefficient with the same interaction and field units.
Applying an exterior basis coordinate gives the equality for any retained word. -/
theorem gmt20NativeUVStepLog_eq_signedBandConnected
    (α₁ α₂ β₁ β₂ Z : ℝ) (hΔ : 0 < α₁ * β₂ - α₂ * β₁) (hZ : 0 < Z)
    (v : GMT20NativePotential) (g : ℂ) (L : ℝ) (hL : 0 < L) (N r : ℕ) :
    let P := gmt20ProjectParameters α₁ α₂ β₁ β₂ Z hΔ hZ
    let b := gmt20NativeUVRadius N
    let C := gmt20NativeUVCovariance P gmt20ProjectNativeUVProfile 2 L N
    let V := gmt20NativeUVVertex P gmt20ProjectNativeUVProfile v g L N
    let E := (gmt20NativeRestrictModes b 2 L).comp
      (ExteriorAlgebra.map ((gmt20NativeUVExternalGen (irDim b L)).comp
        (gmt20NativeUVInverseFieldMap P L hL N)))
    gmt20NativeRestrictModes b 2 L (stepLogCoefficient C (substitute V) r) =
      E (diracSuccessiveConnectedCoefficient [-referenceUV_bandCovariance L hL 0 N N]
        (referenceDensityTorusInteraction L hL N (g / (P.discriminant : ℂ))
          (gmt20NativeUVTransfer v L)) r) := by
  intro P b C V E
  let U := gmt20NativeUVBareColourMap (irDim b L) V
  have hV : ExteriorAlgebra.map (gmt20NativeUVExternalGen (irDim b L)) U = V :=
    nativeUVExternal_restore_vertex P v g L N
  have hleft := nativeUVStepLog_eq_colourConnected C U r
  dsimp only at hleft
  rw [hV] at hleft
  have hvertex : ExteriorAlgebra.map (gmt20NativeUVSignedFieldMap P L hL N) U =
      referenceDensityTorusInteraction L hL N (g / (P.discriminant : ℂ))
        (gmt20NativeUVTransfer v L) :=
    gmt20NativeUVVertex_eq_signedInteraction P v g L hL N
  have hcov := gmt20NativeUVSignedFieldMap_connected α₁ α₂ β₁ β₂ Z hΔ hZ L hL N U r
  change diracSuccessiveConnectedCoefficient [-referenceUV_bandCovariance L hL 0 N N]
    (ExteriorAlgebra.map (gmt20NativeUVSignedFieldMap P L hL N) U) r =
      ExteriorAlgebra.map (gmt20NativeUVSignedFieldMap P L hL N)
        (diracSuccessiveConnectedCoefficient [Matrix.diagonal C] U r) at hcov
  rw [hleft, ← hvertex, hcov]
  dsimp only [E, AlgHom.comp_apply]
  rw [← AlgHom.comp_apply (ExteriorAlgebra.map _) (ExteriorAlgebra.map _),
    ExteriorAlgebra.map_comp_map, LinearMap.comp_assoc, nativeUVInverseFieldMap_comp,
    LinearMap.comp_id]

private theorem functional_stepLogSum_eq_tsum {m : ℕ} (f : Alg m →ₗ[ℂ] ℂ)
    (C : Fin m → ℂ) (X : Alg m)
    (hSum : ∀ U, Summable fun r => ‖(basis m).coord U (stepLogCoefficient C X r)‖) :
    f (stepLogSum C X) = ∑' r, f (stepLogCoefficient C X r) := by
  classical
  calc
    _ = ∑ U, (∑' r, (basis m).coord U (stepLogCoefficient C X r)) * f (basis m U) := by
      simp only [stepLogSum, map_sum, map_smul, smul_eq_mul]
    _ = ∑' r, ∑ U, (basis m).coord U (stepLogCoefficient C X r) * f (basis m U) := by
      simp_rw [← tsum_mul_right]
      exact (Summable.tsum_finsetSum (fun U _ => (hSum U).of_norm.mul_right _)).symm
    _ = _ := tsum_congr fun r => by
      have h := congrArg f ((basis m).sum_repr (stepLogCoefficient C X r))
      simpa only [map_sum, map_smul, Module.Basis.coord_apply, smul_eq_mul] using h

/-- On a nonempty retained word, a summable finite connected expansion
can be tested after restriction. This gives the sum of the coefficients
identified by `gmt20NativeUVStepLog_eq_signedBandConnected`. -/
theorem gmt20NativeUVLog_coord_eq_restrictedSeries_of_summable
    (P : GMT20Parameters) (χ : GMT20NativeUVProfile) (c : ℝ)
    (v : GMT20NativePotential) (g : ℂ) (L : ℝ) (N : ℤ)
    (S : Finset (Fin (4 * irDim c L))) (hS : S.Nonempty) :
    let b := gmt20NativeUVRadius N
    let C := gmt20NativeUVCovariance P χ c L N
    let X := substitute (gmt20NativeUVVertex P χ v g L N)
    let R := gmt20NativeRestrictModes b c L
    (∀ U, Summable fun r => ‖(basis _).coord U (stepLogCoefficient C X r)‖) →
    (basis _).coord S (logNormalized (gmt20NativeUVWeight P χ c v g L N)) =
      ∑' r, (basis _).coord S (R (stepLogCoefficient C X r)) := by
  intro b C X R hSum
  let f := ((basis (irDim c L)).coord S).comp R.toLinearMap
  obtain ⟨_, _, hLog⟩ := gmt20NativeUVLog_eq_connected_of_summable P χ c v g L N hSum
  have hdrop (A : Alg (irDim b L)) (a : ℂ) :
      (basis (irDim c L)).coord S (R (A - algebraMap ℂ (Alg (irDim b L)) a)) = f A := by
    rw [map_sub, map_sub, R.commutes, coord_algebraMap_of_nonempty hS, sub_zero]
    rfl
  calc
    _ = f (stepLogSum C X) :=
      (congrArg ((basis (irDim c L)).coord S) hLog).trans (hdrop _ _)
    _ = _ := functional_stepLogSum_eq_tsum f C X hSum

end TiltedIsing.Impl.Reference

