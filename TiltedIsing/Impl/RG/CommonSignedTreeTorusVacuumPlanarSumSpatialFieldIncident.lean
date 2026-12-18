-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldWaveGeometry
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSectionLift
import Mathlib.Tactic

/-! # Incident columns and zero-jet evaluation of the emitted site field -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

/-- An exterior lift tests the outgoing column only at the original
zero-jet sites, with the original reflected Fermi phase. -/
theorem vacuumPlanarSpatial_fieldLift_mulVec
    {n m : ℕ} (V : Finset Pt) (ix : Fin m ≃ JetLeg × V)
    (p : Fin 2 → ℝ × ℝ) (c : Fin 2) (A : Fin n → V → ℂ)
    (u : Fin n) (v : Fin m → ℂ) :
    (∑ j, vacuumPlanarSpatial_sectionLiftWeights V ix p c A u j * v j) =
      ∑ f : Fin 2, ∑ x : V,
        let a := vacuumPlanarSpatial_flavorColor (f,c)
        (A u x * vacuumPlanarSpatial_jetPhase p a x.val) *
          v (ix.symm ((a,JetMultiIndex.zero),x)) := by
  classical
  simp only [vacuumPlanarSpatial_sectionLiftWeights,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

/-- A black zero jet has exactly one relative incident wave at the
selected flavour. The factor of inverse volume is retained. -/
theorem vacuumPlanarSpatial_gridEmit_black_zeroJet
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData) {m : ℕ} (V : Finset Pt)
    (ix : Fin m ≃ JetLeg × V) (x : V) (f : Fin 2) (i : Fin G.modes) :
    let Γ := torusFirstStepModePeriodLattice T
    let N : ℂ := Fintype.card (Pt ⧸ Γ)
    let q := finiteVolumeBBFGridMomentum Γ (G.flavorTwist O) (G.grid i)
    let a := ix.symm ((jetBlackLabel f,JetMultiIndex.zero),x)
    (vacuumPlanarSpatial_gridEmit G O V ix (blackVector a)) (Fin.castLE (by omega) i) =
      if f = (G.grid i).1 then
        N⁻¹ * Complex.exp (Complex.I * (momentumPairing q (rgIntegerDisplacement x.val) : ℂ))
      else 0 := by
  intro Γ N q a
  have hfl : infraredLabelFlavor (jetBlackLabel f) = f := by fin_cases f <;> decide
  simp only [vacuumPlanarSpatial_gridEmit,firstStepGaussianLinearGeneratorMap_black,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp only [blackVector,Pi.single_eq_same,mul_one,a,Equiv.apply_symm_apply,
      hfl,jetLegMultiplier_zero,one_mul,mul_ite,mul_zero]
    rfl
  · intro j _ hj
    rw [blackVector, Pi.single_eq_of_ne (fun h => hj (Fin.castLE_injective _ h.symm)),mul_zero]
  · simp

/-- The white incident column keeps the full jet multiplier and the
opposite relative phase on the corresponding flavour. -/
theorem vacuumPlanarSpatial_gridEmit_white_jet
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData) {m : ℕ} (V : Finset Pt)
    (ix : Fin m ≃ JetLeg × V) (x : V) (f : Fin 2) (i : Fin G.modes)
    (d : JetMultiIndex) :
    let Γ := torusFirstStepModePeriodLattice T
    let q := finiteVolumeBBFGridMomentum Γ (G.flavorTwist O) (G.grid i)
    let a := ix.symm ((jetWhiteLabel f,d),x)
    (vacuumPlanarSpatial_gridEmit G O V ix (whiteVector a)) (⟨G.modes+i.val,by omega⟩) =
      if f = (G.grid i).1 then jetLegMultiplier (jetWhiteLabel f) d q *
        Complex.exp (Complex.I * (momentumPairing q (rgIntegerDisplacement (-x.val)) : ℂ))
      else 0 := by
  intro Γ q a
  have hfl : infraredLabelFlavor (jetWhiteLabel f) = f := by fin_cases f <;> decide
  have hq : momentumPairing q (rgIntegerDisplacement (-x.val)) =
      -1 * momentumPairing q (rgIntegerDisplacement x.val) := by
    simp only [rgIntegerDisplacement,momentumPairing,Prod.fst_neg,Prod.snd_neg,neg_mul,one_mul]
    push_cast
    ring
  simp only [vacuumPlanarSpatial_gridEmit,firstStepGaussianLinearGeneratorMap_white,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp only [whiteVector,Pi.single_eq_same,mul_one,a,Equiv.apply_symm_apply,hfl,hq]
    rfl
  · intro j _ hj
    have hne : (⟨G.modes+i.val,by omega⟩ : Fin (2*G.modes)) ≠
        ⟨G.modes+j.val,by omega⟩ := by
      intro h
      apply hj
      have hv : G.modes+i.val = G.modes+j.val := congrArg Fin.val h
      exact Fin.ext (Nat.add_left_cancel hv).symm
    rw [whiteVector,Pi.single_eq_of_ne hne,mul_zero]
  · simp

end TiltedIsing.Impl.RG.Packet3

