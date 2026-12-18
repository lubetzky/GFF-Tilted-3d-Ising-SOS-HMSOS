-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldSectionMoment
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldIncident
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialLine
import Mathlib.Tactic

/-! # Zero-jet entries of the full cutoff-one emitted columns -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Matrix

private theorem mulVec_blockDiagonal_at {X F : Type*} [Fintype X] [Fintype F] [DecidableEq F]
    (A : F → Matrix X X ℂ) (v : X × F → ℂ) (x : X) (f : F) :
    (Matrix.blockDiagonal A *ᵥ v) (x,f) = (A f *ᵥ fun y => v (y,f)) x := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The black outgoing column of the actual full inverse reduces to
the direct inverse wave on the selected flavour. Every other flavour
at the outer zero jet has coefficient zero. -/
theorem vacuumPlanarSpatial_cutoffOneBlackZeroJetColumn_eq
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves P O M) {n : ℕ}
    (V : Finset Pt) (ix : Fin n ≃ JetLeg × V) (i : Fin G.modes) (x : V) (f : Fin 2) :
    let Γ := torusFirstStepModePeriodLattice T
    let N : ℂ := Fintype.card (Pt ⧸ Γ)
    let q := finiteVolumeBBFGridMomentum Γ (G.flavorTwist O) (G.grid i)
    let w := (G.grid i).1
    let b (x : V × Fin 2) := ix.symm ((jetBlackLabel x.2,JetMultiIndex.zero),x.1)
    let C := vacuumPlanarSpatial_sectionCutoffMatrix O 1 V ix
    let J := vacuumPlanarSpatial_windowCompensator P V ix
    let a (x : Pt) := shellInverseFourierInterpolation
      (fun k => vacuumPlanarSectionDiagonal O 1 w k * vacuumPlanarSectionJet P w k)
      (rgIntegerDisplacement x)
    let A : Matrix V V ℂ := fun x y => a (x.val-y.val)
    let χ (x : Pt) := Complex.exp (Complex.I * (momentumPairing q (rgIntegerDisplacement x) : ℂ))
    let v (j : Fin n) := (vacuumPlanarSpatial_gridEmit G O V ix (blackVector j)) (i.castLE (by omega))
    ((1+C*J.transpose)⁻¹ *ᵥ v) (b (x,f)) =
      if f = w then N⁻¹ * ((1+A)⁻¹ *ᵥ (fun y : V => χ y.val)) x else 0 := by
  classical
  intro Γ N q w b C J a A χ v
  let L : Matrix (V × Fin 2) (Fin n) ℂ := fun x u => if u = b x then 1 else 0
  let R : Matrix (Fin n) (V × Fin 2) ℂ := fun u x => ∑ t : Option (Fin 2),
    if u = ix.symm ((jetWhiteLabel x.2,t.elim JetMultiIndex.zero JetMultiIndex.unit),x.1) then
      lastMode_compensatingJetCoefficient P x.2 t else 0
  let D := 1 + (L*C)*R
  let block (f : Fin 2) : Matrix V V ℂ := 1 + Matrix.of (fun x y =>
    shellInverseFourierInterpolation
      (fun k => vacuumPlanarSectionDiagonal O 1 f k * vacuumPlanarSectionJet P f k)
      (rgIntegerDisplacement (x.val-y.val)))
  have hDet : (1+J.transpose*C).det ≠ 0 :=
    (vacuumPlanarSpatial_sectionAbsorption_of_memberInverseReserves P O M hM 1
      (vacuumPlanarSpatial_sectionDiagonal_white_integrable P O hM 1) V ix).1
  have hi₀ : L *ᵥ ((1+C*J.transpose)⁻¹ *ᵥ v) = D⁻¹ *ᵥ (L *ᵥ v) :=
    (vacuumPlanarSpatial_sectionFieldInverse_eq_reduced P V ix C v 0 hDet).2.1
  have hD : D⁻¹ = Matrix.blockDiagonal (fun g => (block g)⁻¹) :=
    (vacuumPlanarSpatial_cutoffOneFieldReduced_eq_blocks P O hM V ix).2
  have hL (p : V × Fin 2) (u : Fin n → ℂ) : (L *ᵥ u) p = u (b p) := by
    simp only [Matrix.mulVec,dotProduct,L,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true]
  have hv (p : V × Fin 2) : (L *ᵥ v) p = if p.2 = w then N⁻¹ * χ p.1.val else 0 := by
    rw [hL]
    exact vacuumPlanarSpatial_gridEmit_black_zeroJet G O V ix p.1 p.2 i
  rw [← hL (x,f) ((1+C*J.transpose)⁻¹ *ᵥ v), hi₀, hD, mulVec_blockDiagonal_at]
  simp_rw [hv]
  by_cases hf : f = w
  · subst f
    simp only [if_pos rfl]
    change ((block w)⁻¹ *ᵥ (N⁻¹ • (fun y : V => χ y.val))) x = _
    rw [Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul]
    rfl
  · simp [hf, Matrix.mulVec, dotProduct]

/-- On the white zero jet, the actual full transpose inverse leaves
the bare incident wave and subtracts the unabsorbed site row tested
against the reduced transpose wave with the full onsite jet symbol. -/
theorem vacuumPlanarSpatial_cutoffOneWhiteZeroJetColumn_eq
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves P O M) {n : ℕ}
    (V : Finset Pt) (ix : Fin n ≃ JetLeg × V) (i : Fin G.modes) (x : V) (f : Fin 2) :
    let Γ := torusFirstStepModePeriodLattice T
    let q := finiteVolumeBBFGridMomentum Γ (G.flavorTwist O) (G.grid i)
    let w := (G.grid i).1
    let z (x : V × Fin 2) (d : JetMultiIndex) := ix.symm ((jetWhiteLabel x.2,d),x.1)
    let C := vacuumPlanarSpatial_sectionCutoffMatrix O 1 V ix
    let J := vacuumPlanarSpatial_windowCompensator P V ix
    let a (x : Pt) := shellInverseFourierInterpolation
      (fun k => vacuumPlanarSectionDiagonal O 1 w k * vacuumPlanarSectionJet P w k)
      (rgIntegerDisplacement x)
    let c (x : Pt) := shellInverseFourierInterpolation
      (vacuumPlanarSectionDiagonal O 1 w) (rgIntegerDisplacement x)
    let A : Matrix V V ℂ := fun x y => a (x.val-y.val)
    let χ (x : Pt) := Complex.exp (Complex.I * (momentumPairing q (rgIntegerDisplacement x) : ℂ))
    let t := (1+A.transpose)⁻¹ *ᵥ (fun y : V => χ (-y.val))
    let v (j : Fin n) := (vacuumPlanarSpatial_gridEmit G O V ix (whiteVector j)) ⟨G.modes+i.val,by omega⟩
    ((1+J.transpose*C).transpose⁻¹ *ᵥ v) (z (x,f) JetMultiIndex.zero) =
      if f = w then χ (-x.val) -
        vacuumPlanarSectionJet P w q * ∑ y : V, c (y.val-x.val) * t y else 0 := by
  classical
  intro Γ q w z C J a c A χ t v
  let b (x : V × Fin 2) := ix.symm ((jetBlackLabel x.2,JetMultiIndex.zero),x.1)
  let L : Matrix (V × Fin 2) (Fin n) ℂ := fun x u => if u = b x then 1 else 0
  let R : Matrix (Fin n) (V × Fin 2) ℂ := fun u x => ∑ d : Option (Fin 2),
    if u = z x (d.elim JetMultiIndex.zero JetMultiIndex.unit) then
      lastMode_compensatingJetCoefficient P x.2 d else 0
  let D := 1 + (L*C)*R
  let block (f : Fin 2) : Matrix V V ℂ := 1 + Matrix.of (fun x y =>
    shellInverseFourierInterpolation
      (fun k => vacuumPlanarSectionDiagonal O 1 f k * vacuumPlanarSectionJet P f k)
      (rgIntegerDisplacement (x.val-y.val)))
  let j := vacuumPlanarSectionJet P w q
  have hDet : (1+J.transpose*C).det ≠ 0 :=
    (vacuumPlanarSpatial_sectionAbsorption_of_memberInverseReserves P O M hM 1
      (vacuumPlanarSpatial_sectionDiagonal_white_integrable P O hM 1) V ix).1
  have hi₀ : (1+J.transpose*C).transpose⁻¹ *ᵥ v =
      v - (L*C).transpose *ᵥ (D.transpose⁻¹ *ᵥ (R.transpose *ᵥ v)) := by
    rw [Matrix.transpose_add,Matrix.transpose_one]
    exact (vacuumPlanarSpatial_sectionFieldInverse_eq_reduced P V ix C 0 v hDet).2.2
  have hD : D.transpose⁻¹ = Matrix.blockDiagonal (fun g => (block g)⁻¹.transpose) := by
    rw [← Matrix.transpose_nonsing_inv,
      (vacuumPlanarSpatial_cutoffOneFieldReduced_eq_blocks P O hM V ix).2,
      Matrix.blockDiagonal_transpose]
  have hv (p : V × Fin 2) (d : JetMultiIndex) : v (z p d) =
      if p.2 = w then jetLegMultiplier (jetWhiteLabel p.2) d q * χ (-p.1.val) else 0 :=
    vacuumPlanarSpatial_gridEmit_white_jet G O V ix p.1 p.2 i d
  have hR (p : V × Fin 2) : (R.transpose *ᵥ v) p = if p.2 = w then j * χ (-p.1.val) else 0 := by
    change (∑ u, R u p * v u) = _
    simp only [R,Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,hv]
    obtain ⟨y,g⟩ := p
    by_cases h : g = w
    · subst g
      simp only [if_pos rfl]
      exact vacuumPlanarSpatial_whiteInputJet_factor P w q (χ (-y.val))
    · simp [h,Matrix.mulVec,dotProduct]
  let vT := D.transpose⁻¹ *ᵥ (R.transpose *ᵥ v)
  have hvT (y : V) (g : Fin 2) : vT (y,g) = if g = w then j * t y else 0 := by
    change (D.transpose⁻¹ *ᵥ (R.transpose *ᵥ v)) (y,g) = _
    rw [hD,mulVec_blockDiagonal_at]
    simp_rw [hR]
    by_cases h : g = w
    · subst g
      simp only [if_pos rfl]
      change (((block w)⁻¹.transpose) *ᵥ (j • fun y : V => χ (-y.val))) y = _
      rw [Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,Matrix.transpose_nonsing_inv,
        Matrix.transpose_add,Matrix.transpose_one]
      rfl
    · simp [h,Matrix.mulVec,dotProduct]
  have hL (p : V × Fin 2) (u : Fin n) : (L*C) p u = C (b p) u := by
    change (∑ k, L p k * C k u) = _
    simp only [L,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have hb (g : Fin 2) : infraredLabelFlavor (jetBlackLabel g) = g := by fin_cases g <;> decide
  have hw (g : Fin 2) : infraredLabelFlavor (jetWhiteLabel g) = g := by fin_cases g <;> decide
  have hCov (y : V) : C (b (y,w)) (z (x,f) JetMultiIndex.zero) =
      if f = w then c (y.val-x.val) else 0 := by
    by_cases h : f = w
    · subst f
      simp only [if_pos rfl,C,b,z,vacuumPlanarSpatial_sectionCutoffMatrix,Equiv.apply_symm_apply]
      let H := sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 1)
      have he := H.translate x.val
        ((jetBlackLabel w,JetMultiIndex.zero),y.val-x.val) ((jetWhiteLabel w,JetMultiIndex.zero),0)
      have ht : H.value ((jetBlackLabel w,JetMultiIndex.zero),y.val) ((jetWhiteLabel w,JetMultiIndex.zero),x.val) =
          H.value ((jetBlackLabel w,JetMultiIndex.zero),y.val-x.val)
            ((jetWhiteLabel w,JetMultiIndex.zero),0) := by
        simpa only [sub_add_cancel,zero_add] using he
      change H.value _ _ = _
      rw [ht]
      simpa only [c,ite_true,jetLegMultiplier_zero,one_mul] using vacuumPlanarSpatial_line_eq_inverse O
        (vacuumPlanarSectionDiagonal O 1) w JetMultiIndex.zero (y.val-x.val)
    · have hn : w ≠ f := Ne.symm h
      simp only [C,b,z,vacuumPlanarSpatial_sectionCutoffMatrix,Equiv.apply_symm_apply,
        sourceRGShellPairing,jetKernelOneStepShellPairingData,jetKernelOneStepShellPairing,
        hb,hw,hn,h,and_false,ite_false]
  have hLine : ((L*C).transpose *ᵥ vT) (z (x,f) JetMultiIndex.zero) =
      if f = w then j * ∑ y : V, c (y.val-x.val) * t y else 0 := by
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.transpose_apply,hL,hvT,
      mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,hCov]
    split_ifs
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring
    · simp
  rw [hi₀,Pi.sub_apply,hLine,hv]
  simp only [jetLegMultiplier_zero,one_mul]
  split_ifs <;> simp [j]

end TiltedIsing.Impl.RG.Packet3

