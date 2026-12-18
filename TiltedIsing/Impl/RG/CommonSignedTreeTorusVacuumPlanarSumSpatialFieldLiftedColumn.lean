-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldZeroJetColumn
import Mathlib.Tactic

/-! # The full exterior lift of a cutoff-one field column -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Matrix

private theorem black_comp_coord {n m d : ℕ} (E : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d)
    (B W : Fin n → Fin m → ℂ) (RB RW : Fin m → Fin m → ℂ)
    (i : Fin n) (j : Fin (2*d)) :
    E (firstStepGaussianLinearGeneratorMap RB RW
      (firstStepGaussianLinearGeneratorMap B W (blackVector i))) j =
      ∑ k, B i k * (Matrix.of RB *ᵥ fun l => E (blackVector l) j) k := by
  rw [firstStepGaussianLinearGeneratorMap_black B W i]
  simp only [map_sum,map_smul,firstStepGaussianLinearGeneratorMap_black RB RW,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,Matrix.of_apply]

private theorem white_comp_coord {n m d : ℕ} (E : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d)
    (B W : Fin n → Fin m → ℂ) (RB RW : Fin m → Fin m → ℂ)
    (i : Fin n) (j : Fin (2*d)) :
    E (firstStepGaussianLinearGeneratorMap RB RW
      (firstStepGaussianLinearGeneratorMap B W (whiteVector i))) j =
      ∑ k, W i k * (Matrix.of RW *ᵥ fun l => E (whiteVector l) j) k := by
  rw [firstStepGaussianLinearGeneratorMap_white B W i]
  simp only [map_sum,map_smul,firstStepGaussianLinearGeneratorMap_white RB RW,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,Matrix.of_apply]

private theorem fermiPhase_black (p : Fin 2 → ℝ × ℝ) (f : Fin 2) (x : Pt) :
    vacuumPlanarSpatial_jetPhase p (vacuumPlanarSpatial_flavorColor (f,0)) x =
      Complex.exp (Complex.I * (momentumPairing (p f) (rgIntegerDisplacement x) : ℂ)) := by
  fin_cases f <;> rfl

private theorem fermiPhase_white (p : Fin 2 → ℝ × ℝ) (f : Fin 2) (x : Pt) :
    vacuumPlanarSpatial_jetPhase p (vacuumPlanarSpatial_flavorColor (f,1)) x =
      Complex.exp (Complex.I * (momentumPairing (p f) (rgIntegerDisplacement (-x)) : ℂ)) := by
  have hf : infraredLabelFlavor (vacuumPlanarSpatial_flavorColor (f,1)) = f := by
    fin_cases f <;> rfl
  have hs : (vacuumPlanarSpatial_flavorColor (f,1)).val % 2 ≠ 0 := by
    fin_cases f <;> decide
  simp only [vacuumPlanarSpatial_jetPhase,infraredSignedMomentum,hf,hs,ite_false]
  congr 1
  simp only [sourceMomentumDot,momentumPairing,rgIntegerDisplacement,Prod.fst_neg,Prod.snd_neg]
  push_cast
  ring

/-- The full inverse, evaluated between the actual outer lift and
native grid evaluation, gives the two scalar reduced convolutions.
Here the native projection acts on the grid columns afterwards. -/
theorem vacuumPlanarSpatial_cutoffOneLiftedColumns_eq
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) {M₀ : ℝ}
    (hM : VacuumPlanarMemberInverseReserves P O M₀)
    {n m : ℕ} (V : Finset Pt) (ix : Fin m ≃ JetLeg × V)
    (B W : Fin n → V → ℂ) (h : Fin n) (i : Fin G.modes) :
    let Γ := torusFirstStepModePeriodLattice T
    let N : ℂ := Fintype.card (Pt ⧸ Γ)
    let q := finiteVolumeBBFGridMomentum Γ (G.flavorTwist O) (G.grid i)
    let w := (G.grid i).1
    let p := O.shell.p w
    let C := vacuumPlanarSpatial_sectionCutoffMatrix O 1 V ix
    let J := vacuumPlanarSpatial_windowCompensator P V ix
    let d := vacuumPlanarSectionDiagonal O 1 w
    let j := vacuumPlanarSectionJet P w q
    let c (x : Pt) := shellInverseFourierInterpolation d (rgIntegerDisplacement x)
    let a (x : Pt) := shellInverseFourierInterpolation (fun k => d k * vacuumPlanarSectionJet P w k)
      (rgIntegerDisplacement x)
    let χ (r : ℝ × ℝ) (x : Pt) := Complex.exp
      (Complex.I * (momentumPairing r (rgIntegerDisplacement x) : ℂ))
    let A : Matrix V V ℂ := fun x y => a (x.val-y.val)
    let u := (1+A)⁻¹ *ᵥ (fun y : V => χ q y.val)
    let t := (1+A.transpose)⁻¹ *ᵥ (fun y : V => χ q (-y.val))
    let v (x : V) := χ q (-x.val) - j * ∑ y : V, c (y.val-x.val) * t y
    let E := vacuumPlanarSpatial_gridEmit G O V ix
    let L := firstStepGaussianLinearGeneratorMap
      (vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 0 B)
      (vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 1 W)
    let R := firstStepGaussianLinearGeneratorMap
      ((1+C*J.transpose)⁻¹ : Matrix (Fin m) (Fin m) ℂ)
      ((1+J.transpose*C).transpose⁻¹ : Matrix (Fin m) (Fin m) ℂ)
    (E (R (L (blackVector h)))) (i.castLE (by omega)) =
      N⁻¹ * ∑ x : V, B h x * (χ p x.val * u x) ∧
    (E (R (L (whiteVector h)))) ⟨G.modes+i.val,by omega⟩ =
      ∑ x : V, W h x * (χ p (-x.val) * v x) := by
  classical
  intro Γ N q w p C J d j c a χ A u t v E L R
  have hb (f : Fin 2) : vacuumPlanarSpatial_flavorColor (f,0) = jetBlackLabel f := by
    fin_cases f <;> rfl
  have hw (f : Fin 2) : vacuumPlanarSpatial_flavorColor (f,1) = jetWhiteLabel f := by
    fin_cases f <;> rfl
  constructor
  · dsimp only [L,R]
    rw [black_comp_coord E (vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 0 B)
      (vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 1 W)
      ((1+C*J.transpose)⁻¹ : Matrix (Fin m) (Fin m) ℂ)
      ((1+J.transpose*C).transpose⁻¹ : Matrix (Fin m) (Fin m) ℂ)
      h (i.castLE (by omega)), vacuumPlanarSpatial_fieldLift_mulVec]
    simp_rw [fermiPhase_black,hb]
    change (∑ f : Fin 2, ∑ x : V, (B h x * χ (O.shell.p f) x.val) *
      (((1+C*J.transpose)⁻¹ : Matrix (Fin m) (Fin m) ℂ) *ᵥ
        (fun l => E (blackVector l) (i.castLE (by omega)))) (ix.symm ((jetBlackLabel f,JetMultiIndex.zero),x))) = _
    simp_rw [show ∀ (f : Fin 2) (x : V), (((1+C*J.transpose)⁻¹ : Matrix (Fin m) (Fin m) ℂ) *ᵥ
        (fun l => E (blackVector l) (i.castLE (by omega)))) (ix.symm ((jetBlackLabel f,JetMultiIndex.zero),x)) =
          if f = w then N⁻¹ * u x else 0 from fun f x =>
      vacuumPlanarSpatial_cutoffOneBlackZeroJetColumn_eq G P O hM V ix i x f]
    rw [Finset.sum_eq_single w,Finset.mul_sum]
    · simp only [ite_true,p]
      apply Finset.sum_congr rfl
      intro x _
      ring
    · intro f _ hf
      simp [hf]
    · simp
  · dsimp only [L,R]
    rw [white_comp_coord E (vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 0 B)
      (vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 1 W)
      ((1+C*J.transpose)⁻¹ : Matrix (Fin m) (Fin m) ℂ)
      ((1+J.transpose*C).transpose⁻¹ : Matrix (Fin m) (Fin m) ℂ)
      h ⟨G.modes+i.val,by omega⟩, vacuumPlanarSpatial_fieldLift_mulVec]
    simp_rw [fermiPhase_white,hw]
    change (∑ f : Fin 2, ∑ x : V, (W h x * χ (O.shell.p f) (-x.val)) *
      (((1+J.transpose*C).transpose⁻¹ : Matrix (Fin m) (Fin m) ℂ) *ᵥ
        (fun l => E (whiteVector l) ⟨G.modes+i.val,by omega⟩)) (ix.symm ((jetWhiteLabel f,JetMultiIndex.zero),x))) = _
    simp_rw [show ∀ (f : Fin 2) (x : V), (((1+J.transpose*C).transpose⁻¹ : Matrix (Fin m) (Fin m) ℂ) *ᵥ
        (fun l => E (whiteVector l) ⟨G.modes+i.val,by omega⟩)) (ix.symm ((jetWhiteLabel f,JetMultiIndex.zero),x)) =
          if f = w then v x else 0 from fun f x =>
      vacuumPlanarSpatial_cutoffOneWhiteZeroJetColumn_eq G P O hM V ix i x f]
    rw [Finset.sum_eq_single w]
    · simp only [ite_true,p,mul_assoc]
    · intro f _ hf
      simp [hf]
    · simp

end TiltedIsing.Impl.RG.Packet3

