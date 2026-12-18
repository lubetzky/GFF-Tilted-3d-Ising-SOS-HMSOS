-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceQuarterTurnModes
import all TiltedIsing.Impl.RG.O4ReferenceQuarterTurnModes
import all TiltedIsing.Impl.RG.O4ReferenceSourceCharge
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
import TiltedIsing.Impl.Reference.GMT17PureLocalProbeBridge
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFSelectedCumulant
import Mathlib.Tactic

/-! # Wick integration commutes with the S5 quarter-turn

The proof uses the two-block splitting and naturality of the signed
external covariance functional. Each integrated plus leg contributes
the phase that compensates the rotated propagator.
-/

public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock Grassmann

private theorem turnGenerators_comp_shiftGen {m : ℕ} (E : Equiv.Perm (Fin m))
    (phase : Fin m → ℂ) :
    (o4TurnGenerators E phase).comp shiftGen = shiftGen.comp (o4TurnGenerators E phase) := by
  apply (Pi.basisFun ℂ (Fin (4*m))).ext
  intro i
  simp only [LinearMap.comp_apply, Pi.basisFun_apply]
  rcases gen_cases i with ⟨a, p, rfl⟩ | ⟨a, p, rfl⟩
  · simp only [shiftGen_phiIdx, turnGenerators_phi, turnGenerators_xi, map_add, map_smul, smul_add]
  · have hz (a : Fin m) :
        shiftGen (Pi.single (xiIdx a p) 1) = (0 : Gen m) := by
      rw [← Pi.basisFun_apply, shiftGen, Module.Basis.constr_basis,
        dite_eq_right (show ¬ (xiIdx a p).val < 2*m from notInPhi a p)]
    rw [hz, map_zero, turnGenerators_xi, map_smul, hz, smul_zero]

/-- The substitution that creates the slow and integrated copies of
each generator commutes with the rotation of the two blocks. -/
theorem o4ExteriorQuarterTurn_substitute (b L : ℝ) (hb : 0 < b) (hL : 0 < L)
    (X : Alg (irDim b L)) :
    o4ExteriorQuarterTurn b L hb hL (substitute X) =
      substitute (o4ExteriorQuarterTurn b L hb hL X) := by
  change ((o4ExteriorQuarterTurn b L hb hL).comp substitute) X =
    (substitute.comp (o4ExteriorQuarterTurn b L hb hL)) X
  simp only [o4ExteriorQuarterTurn, substitute, ExteriorAlgebra.map_comp_map, turnGenerators_comp_shiftGen]

private noncomputable def retainedTurn {m : ℕ} (E : Equiv.Perm (Fin m)) (phase : Fin m → ℂ) :
    GeneratorSpace m →ₗ[ℂ] GeneratorSpace m :=
  phiGen.comp ((o4TurnGenerators E phase).comp phiEmbedGen)

private theorem turn_phiEmbedGen {m : ℕ} (E : Equiv.Perm (Fin m)) (phase : Fin m → ℂ) :
    phiEmbedGen.comp (retainedTurn E phase) = (o4TurnGenerators E phase).comp phiEmbedGen := by
  apply (Pi.basisFun ℂ (Fin (2*m))).ext
  intro j
  let i : Fin (4*m) := ⟨j.val, by omega⟩
  have hi : i.val < 2*m := j.isLt
  have hj : (Pi.basisFun ℂ (Fin (2*m))) j = phiPart i := by
    simp [phiPart, hi, i]
  rcases gen_cases i with ⟨a, p, ha⟩ | ⟨a, p, ha⟩
  · simp only [hj, LinearMap.comp_apply, retainedTurn, ha, turnGenerators_phi,
      map_smul, phiGen_single, phiEmbedGen_phiPart (inPhi _ _)]
  · rw [ha] at hi
    exact (notInPhi a p hi).elim

private theorem turn_phiGen {m : ℕ} (E : Equiv.Perm (Fin m)) (phase : Fin m → ℂ) :
    phiGen.comp (o4TurnGenerators E phase) = (retainedTurn E phase).comp phiGen := by
  apply (Pi.basisFun ℂ (Fin (4*m))).ext
  intro i
  simp only [LinearMap.comp_apply, Pi.basisFun_apply]
  rcases gen_cases i with ⟨a, p, rfl⟩ | ⟨a, p, rfl⟩
  · rw [phiGen_single]
    change phiGen (o4TurnGenerators E phase (Pi.single (phiIdx a p) 1)) =
      phiGen (o4TurnGenerators E phase (phiEmbedGen (phiPart (phiIdx a p))))
    rw [phiEmbedGen_phiPart (inPhi a p)]
  · rw [turnGenerators_xi, map_smul, phiGen_single, phiGen_single,
      phiPart_of_le (Nat.le_of_not_gt (notInPhi (E a) p)), smul_zero,
      phiPart_of_le (Nat.le_of_not_gt (notInPhi a p)), map_zero]

private noncomputable def turnBlack {m : ℕ} (E : Equiv.Perm (Fin m)) (i j : Fin m) : ℂ :=
  if j = E i then 1 else 0

private noncomputable def turnWhite {m : ℕ} (E : Equiv.Perm (Fin m)) (phase : Fin m → ℂ)
    (i j : Fin m) : ℂ :=
  if j = E i then phase i else 0

private theorem turn_xiGen {m : ℕ} (E : Equiv.Perm (Fin m)) (phase : Fin m → ℂ) :
    xiGen.comp (o4TurnGenerators E phase) =
      (firstStepGaussianLinearGeneratorMap (turnBlack E) (turnWhite E phase)).comp xiGen := by
  apply (Pi.basisFun ℂ (Fin (4*m))).ext
  intro i
  simp only [LinearMap.comp_apply, Pi.basisFun_apply]
  rcases gen_cases i with ⟨a, p, rfl⟩ | ⟨a, p, rfl⟩
  · rw [turnGenerators_phi, map_smul, xiGen_single, xiGen_single,
      xiPart_of_lt (inPhi (E a) p), smul_zero, xiPart_of_lt (inPhi a p), map_zero]
  · rw [turnGenerators_xi, map_smul, xiGen_single, xiGen_single]
    cases p
    · simp [xiPart_xiIdx_false, turnBlack, Finset.sum_ite_eq']
    · simp [xiPart_xiIdx_true, turnWhite, Finset.sum_ite_eq']

private theorem turn_pullback_covariance {m : ℕ} (E : Equiv.Perm (Fin m)) (phase cov : Fin m → ℂ)
    (hc : ∀ i, phase i * cov (E i) = cov i) :
    (Matrix.of fun i j => ∑ s, ∑ t,
      turnBlack E i s * (Matrix.diagonal cov) s t * turnWhite E phase j t) =
      Matrix.diagonal cov := by
  ext i j
  simp only [Matrix.of_apply]
  rw [Finset.sum_eq_single (E i)]
  · rw [Finset.sum_eq_single (E j)]
    · simp only [turnBlack, turnWhite, ite_true, one_mul, Matrix.diagonal_apply, E.injective.eq_iff]
      split_ifs with h
      · subst j
        rw [mul_comm, hc]
      · rw [zero_mul]
    · intro k _ hk
      simp only [turnWhite, ite_eq_right hk, mul_zero]
    · simp
  · intro k _ hk
    simp only [turnBlack, ite_eq_right hk, zero_mul, Finset.sum_const_zero]
  · simp

private theorem partialWick_map_turn {m : ℕ} (E : Equiv.Perm (Fin m)) (phase cov : Fin m → ℂ)
    (hc : ∀ i, phase i * cov (E i) = cov i) (X : Alg m) :
    partialWick cov (ExteriorAlgebra.map (o4TurnGenerators E phase) X) =
      ExteriorAlgebra.map (o4TurnGenerators E phase) (partialWick cov X) := by
  let T := o4TurnGenerators E phase
  let t := retainedTurn E phase
  let G := firstStepGaussianLinearGeneratorMap (turnBlack E) (turnWhite E phase)
  have hs : (LinearMap.prod xiGen phiGen).comp T =
      (G.prodMap t).comp (LinearMap.prod xiGen phiGen) := by
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · exact LinearMap.congr_fun (turn_xiGen E phase) x
    · exact LinearMap.congr_fun (turn_phiGen E phase) x
  have hsplit : splitAlg.comp (ExteriorAlgebra.map T) =
      (ExteriorAlgebra.map (G.prodMap t)).comp splitAlg := by
    rw [splitAlg, ExteriorAlgebra.map_comp_map, ExteriorAlgebra.map_comp_map, hs]
  have hemb : phiEmbed.comp (ExteriorAlgebra.map t) =
      (ExteriorAlgebra.map T).comp phiEmbed := by
    rw [phiEmbed, ExteriorAlgebra.map_comp_map, ExteriorAlgebra.map_comp_map,
      turn_phiEmbedGen E phase]
  rw [partialWick_eq_external]
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [← AlgHom.comp_apply splitAlg, hsplit, AlgHom.comp_apply]
  rw [externalCovarianceFunctional_colourLinear_naturality, turn_pullback_covariance E phase cov hc]
  exact AlgHom.congr_fun hemb _

/-- The quarter-turn commutes with any diagonal covariance whose
rotation is compensated by the plus-leg phase. Both the initial UV
band and the later absorbed shells have this property. -/
theorem o4ExteriorQuarterTurn_partialWick (b L : ℝ) (hb : 0 < b) (hL : 0 < L)
    (cov : Fin (irDim b L) → ℂ)
    (hc : ∀ i, o4TurnPhase ((irEquiv b L).symm i).2 *
      cov (o4ModeQuarterTurn b L hb hL i) = cov i) (X : Alg (irDim b L)) :
    partialWick cov (o4ExteriorQuarterTurn b L hb hL X) =
      o4ExteriorQuarterTurn b L hb hL (partialWick cov X) :=
  partialWick_map_turn (o4ModeQuarterTurn b L hb hL)
    (fun a => o4TurnPhase ((irEquiv b L).symm a).2) cov hc X

end TiltedIsing.Impl.RG
