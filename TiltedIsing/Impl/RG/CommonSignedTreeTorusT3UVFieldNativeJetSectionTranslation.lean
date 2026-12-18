-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldNativeJetOuterRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVTranslation
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVTranslationReadout
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Common translation of native quotient-section receiving entries -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical Matrix

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

private def uvJetShift {T : RGTorusShape} (t : Q[T]) :
    JetLeg × Q[T] ≃ JetLeg × Q[T] :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.addRight t)

private theorem uvJetShift_apply {T : RGTorusShape} (t : Q[T]) (u : JetLeg × Q[T]) :
    uvJetShift t u = (u.1, u.2+t) := rfl

private theorem uvJetCovarianceEntry_translate
    {T : RGTorusShape} (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (u v : JetLeg × Q[T]) (t : Q[T]) (a : FiniteVolumeBBFGrid Γ[T]) (g : ℂ) :
    finiteVolumeBBFGridBlack Γ[T] τ (finiteVolumeBBFSiteLeg Γ[T] (uvJetShift t u)) a * g *
        finiteVolumeBBFGridWhite Γ[T] τ (finiteVolumeBBFSiteLeg Γ[T] (uvJetShift t v)) a =
      finiteVolumeBBFGridBlack Γ[T] τ (finiteVolumeBBFSiteLeg Γ[T] u) a * g *
        finiteVolumeBBFGridWhite Γ[T] τ (finiteVolumeBBFSiteLeg Γ[T] v) a := by
  have hχ : a.2 t * (a.2 t)⁻¹ = 1 := mul_inv_cancel₀ (a.2.val_isUnit t).ne_zero
  simp only [uvJetShift_apply,
    finiteVolumeBBFSiteLeg, finiteVolumeBBFGridBlack, finiteVolumeBBFGridWhite,
    AddChar.map_add_eq_mul, mul_inv_rev]
  by_cases hb : infraredLabelFlavor u.1.1 = a.1 <;>
    by_cases hw : infraredLabelFlavor v.1.1 = a.1
  · simp only [hb, hw, ite_true]
    calc
      _ = (((Fintype.card Q[T] : ℂ)⁻¹ *
          jetLegMultiplier (jetBlackLabel a.1) u.1.2
            (finiteVolumeBBFGridMomentum Γ[T] τ a) * a.2 u.2 * g) *
          (jetLegMultiplier (jetWhiteLabel a.1) v.1.2
            (finiteVolumeBBFGridMomentum Γ[T] τ a) * (a.2 v.2)⁻¹)) *
          (a.2 t * (a.2 t)⁻¹) := by ring
      _ = _ := by rw [hχ, mul_one]
  all_goals simp [hb, hw]

/-- The native covariance keeps its derivative labels and is unchanged
when both section sites move by the same quotient translation. The
Fourier diagonal may include the outer cutoff mask. -/
theorem uvFieldNativeSection_covariance_translate
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData) {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T])
    (g : Fin G.modes → ℂ) (u v : JetLeg × Q[T]) (t : Q[T]) :
    let B : Matrix (Fin m) (Fin G.modes) ℂ := fun l i => finiteVolumeBBFGridBlack Γ[T]
      (G.flavorTwist O) (finiteVolumeBBFSiteLeg Γ[T] (ix l)) (G.grid i)
    let W : Matrix (Fin m) (Fin G.modes) ℂ := fun l i => finiteVolumeBBFGridWhite Γ[T]
      (G.flavorTwist O) (finiteVolumeBBFSiteLeg Γ[T] (ix l)) (G.grid i)
    let C := B * Matrix.diagonal g * W.transpose
    C (ix.symm (u.1, u.2 + t)) (ix.symm (v.1, v.2 + t)) = C (ix.symm u) (ix.symm v) := by
  intro B W C
  change (∑ i, (B * Matrix.diagonal g) (ix.symm (u.1,u.2+t)) i *
      W (ix.symm (v.1,v.2+t)) i) = ∑ i, (B * Matrix.diagonal g) (ix.symm u) i * W (ix.symm v) i
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal g B (ix.symm (u.1,u.2+t)) i, Matrix.mul_diagonal g B (ix.symm u) i]
  simp only [B, W, Equiv.apply_symm_apply]
  exact uvJetCovarianceEntry_translate (G.flavorTwist O) u v t (G.grid i) (g i)

/-- A common translation of its site indices fixes the onsite
compensator, including the white derivative slot. -/
theorem uvFieldNativeSection_compensator_translate
    {T : RGTorusShape} {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T])
    (P : PhysicalDispersionSetup) (u v : JetLeg × Q[T]) (t : Q[T]) :
    let J := uvFieldNativeSectionCompensator P ix
    J (ix.symm (u.1, u.2 + t)) (ix.symm (v.1, v.2 + t)) = J (ix.symm u) (ix.symm v) := by
  intro J
  rcases u with ⟨ul, ux⟩
  rcases v with ⟨vl, vx⟩
  simp only [J, uvFieldNativeSectionCompensator, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun a _ => ?_
  let coeff := lastMode_compensatingJetCoefficient P w a
  let entry (x : Q[T]) (z z' : JetLeg × Q[T]) :=
    Matrix.single (ix.symm ((jetBlackLabel w, JetMultiIndex.zero), x))
      (ix.symm ((jetWhiteLabel w, a.elim JetMultiIndex.zero JetMultiIndex.unit), x))
      coeff (ix.symm z) (ix.symm z')
  change (∑ x, entry x (ul, ux+t) (vl, vx+t)) = ∑ x, entry x (ul, ux) (vl, vx)
  rw [← Equiv.sum_comp (Equiv.addRight t) (fun x => entry x (ul, ux+t) (vl, vx+t))]
  refine Finset.sum_congr rfl fun x _ => ?_
  change entry (x+t) (ul,ux+t) (vl,vx+t) = entry x (ul,ux) (vl,vx)
  simp [entry, Matrix.single, Prod.mk.injEq]

private theorem uvJetInverse_submatrix_eq
    {m : ℕ} (e : Fin m ≃ Fin m) (A B : Matrix (Fin m) (Fin m) ℂ)
    (hA : A.submatrix e e = A) (hB : B.submatrix e e = B) :
    ((1 + A * B)⁻¹).submatrix e e = (1 + A * B)⁻¹ := by
  rw [← Matrix.inv_submatrix_equiv]
  change ((1 : Matrix (Fin m) (Fin m) ℂ).submatrix e e + (A * B).submatrix e e)⁻¹ = _
  rw [Matrix.submatrix_one_equiv e, ← Matrix.submatrix_mul_equiv A B e e e, hA, hB]

/-- Simultaneous translation of a covariance and the onsite
compensator is preserved by both absorbing inverses. -/
theorem uvFieldNativeSection_receive_translate_of_invariant
    {T : RGTorusShape} {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T])
    (C J : Matrix (Fin m) (Fin m) ℂ) (t : Q[T])
    (hC : ∀ u v : JetLeg × Q[T],
      C (ix.symm (u.1, u.2+t)) (ix.symm (v.1, v.2+t)) = C (ix.symm u) (ix.symm v))
    (hJ : ∀ u v : JetLeg × Q[T],
      J (ix.symm (u.1, u.2+t)) (ix.symm (v.1, v.2+t)) = J (ix.symm u) (ix.symm v))
    (u v : JetLeg × Q[T]) :
    uvFieldNativeSection_receive ix C J (u.1, u.2+t) (v.1, v.2+t) =
      uvFieldNativeSection_receive ix C J u v := by
  let e := (ix.trans (uvJetShift t)).trans ix.symm
  have hShift (u : JetLeg × Q[T]) : e (ix.symm u) = ix.symm (u.1, u.2+t) := by
    simp only [e, Equiv.trans_apply, Equiv.apply_symm_apply, uvJetShift_apply]
  have hC' : C.submatrix e e = C := by
    ext i j
    simpa only [Matrix.submatrix_apply, e, uvJetShift_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
      using hC (ix i) (ix j)
  have hJ' : J.submatrix e e = J := by
    ext i j
    simpa only [Matrix.submatrix_apply, e, uvJetShift_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
      using hJ (ix i) (ix j)
  have hCt : C.transpose.submatrix e e = C.transpose := by
    rw [← Matrix.transpose_submatrix, hC']
  have hJt : J.transpose.submatrix e e = J.transpose := by
    rw [← Matrix.transpose_submatrix, hJ']
  unfold uvFieldNativeSection_receive
  simp only
  rw [← hShift u, ← hShift v]
  split_ifs
  · exact congrArg (fun M : Matrix (Fin m) (Fin m) ℂ => M (ix.symm u) (ix.symm v))
      (uvJetInverse_submatrix_eq e C J.transpose hC' hJt)
  · rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose]
    exact congrArg (fun M : Matrix (Fin m) (Fin m) ℂ => M (ix.symm u) (ix.symm v))
      (uvJetInverse_submatrix_eq e C.transpose J hCt hJ')

/-- The native absorbing receiving entries commute with common
translation on the actual shifted torus grid, including the active mode
mask. The statement is for all derivative labels before emission. -/
theorem uvFieldNativeSection_receive_translate
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData) {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T])
    (P : PhysicalDispersionSetup) (u v : JetLeg × Q[T]) (t : Q[T]) :
    let τ := G.flavorTwist O
    let q := finiteVolumeBBFGridMomentum Γ[T] τ ∘ G.grid
    let I := coefficientRgRetainedCutoffModes O 0 q
    let M := Matrix.diagonal (fun i : Fin G.modes => if i ∈ I then (1 : ℂ) else 0)
    let B : Matrix (Fin m) (Fin G.modes) ℂ := fun l i => finiteVolumeBBFGridBlack Γ[T]
      τ (finiteVolumeBBFSiteLeg Γ[T] (ix l)) (G.grid i)
    let W : Matrix (Fin m) (Fin G.modes) ℂ := fun l i => finiteVolumeBBFGridWhite Γ[T]
      τ (finiteVolumeBBFSiteLeg Γ[T] (ix l)) (G.grid i)
    let C := (B * M) * Matrix.diagonal (physicalTorusUVIntegratedDiagonal G O 0) * (W * M).transpose
    let J := uvFieldNativeSectionCompensator P ix
    uvFieldNativeSection_receive ix C J (u.1, u.2+t) (v.1, v.2+t) =
      uvFieldNativeSection_receive ix C J u v := by
  intro τ q I M B W C J
  apply uvFieldNativeSection_receive_translate_of_invariant ix C J t
    ?_ (fun a b => uvFieldNativeSection_compensator_translate ix P a b t)
  intro a b
  let f (i : Fin G.modes) : ℂ := if i ∈ I then 1 else 0
  let g := physicalTorusUVIntegratedDiagonal G O 0
  have h : C = B * Matrix.diagonal (fun i => f i * g i * f i) * W.transpose := by
    change (B * Matrix.diagonal f) * Matrix.diagonal g * (W * Matrix.diagonal f).transpose = _
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
    calc
      _ = B * ((Matrix.diagonal f * Matrix.diagonal g) * Matrix.diagonal f) * W.transpose := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  rw [h]
  exact uvFieldNativeSection_covariance_translate G O ix _ a b t

/-- The original outgoing site lift and the section receiving entry
move together. The finite reindexing preserves the outgoing colour and
all derivative labels. -/
theorem uvFieldNativeSection_outerReceive_translate_of_receivingTranslation
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (C J : Matrix (Fin m) (Fin m) ℂ)
    (cut : TorusFirstStepCutoff) (r : ℝ) (t : X[T])
    (p : Fin (Fintype.card X[T]) × Fin 2) (l : JetLeg × Q[T]) :
    let s := torusFirstStepModeQuotientEquiv T t
    let receive := uvFieldNativeSection_receive ix C J
    let lift := physicalTorusUVSiteLift cut G.twist r G.sites
    let rB := r / Real.sqrt cut.cutoff.d.val
    let rW := r * Real.sqrt cut.cutoff.d.val
    (∀ a b : JetLeg × Q[T], receive (a.1, a.2+s) (b.1, b.2+s) = receive a b) →
    uvFieldNativeSection_outerReceive G ix C J rB rW G.sites
      (lift (physicalTorusOuterWordVector (physicalT3NativeSiteTranslate T t p.1, p.2)))
      (l.1, l.2+s) =
    uvFieldNativeSection_outerReceive G ix C J rB rW G.sites
      (lift (physicalTorusOuterWordVector p)) l := by
  intro s receive lift rB rW hReceive
  let e := nativeUVOutputIndexTranslate G t
  let S := physicalT3NativeSiteTranslate T t
  let v := lift (physicalTorusOuterWordVector p)
  have hWord : gaussianGeneratorMap S S (physicalTorusOuterWordVector p) =
      physicalTorusOuterWordVector (S p.1, p.2) := by
    by_cases hp : p.2 = 0 <;> simp [physicalTorusOuterWordVector, hp]
  have hLift : lift (physicalTorusOuterWordVector (S p.1, p.2)) = nativeUVOutputTranslate G t v := by
    rw [← hWord]
    exact (LinearMap.congr_fun (nativeUVSiteLift_comp_translate G cut r t) _).symm
  rw [hLift]
  unfold uvFieldNativeSection_outerReceive
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  have hSite := nativeUVOutputIndexTranslate_site G t j
  have hCol : (G.sites (e j)).2 = (G.sites j).2 := by
    have h := congrArg Prod.snd hSite
    exact h
  have hPos : torusFirstStepModeQuotientEquiv T (G.sites (e j)).1 =
      torusFirstStepModeQuotientEquiv T (G.sites j).1 + s := by
    have h := congrArg Prod.fst hSite
    change (G.sites (e j)).1 = (G.sites j).1 + t at h
    rw [h, map_add]
  have hV : nativeUVOutputTranslate G t v (e j) = v j := by
    change v (e.symm (e j)) = v j
    rw [Equiv.symm_apply_apply]
  rw [hV, hCol, hPos]
  congr 1
  exact Finset.sum_congr rfl fun w _ =>
    hReceive ((if (G.sites j).2 then jetWhiteLabel w else jetBlackLabel w, JetMultiIndex.zero),
      torusFirstStepModeQuotientEquiv T (G.sites j).1) l

end TiltedIsing.Impl.RG.Packet3
