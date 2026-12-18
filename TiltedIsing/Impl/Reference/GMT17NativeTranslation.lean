-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeTwistedLifts
public import TiltedIsing.Impl.Reference.GMT17NativeSineLocalization
import Mathlib.Tactic

/-! # Twisted translations of finite native fields

The lattice field in (2.22) translates ordinarily on the integer lift.
A Majorana component translates with its Fermi character as well as
the sign of the antiperiodic representative. -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock

private theorem fieldIndex_val (n : ℕ) (x : Site n) (γ : Fin 4) :
    (fieldIndex x γ).val = 4 * (x.1.val * side n + x.2.val) + γ.val := by
  have hγ := γ.isLt
  by_cases h : γ.val % 2 = 1 <;>
    simp [fieldIndex, phiIdx, fieldPairIndex, siteIndex, h] <;> omega

private def decodeSite (n : ℕ) (i : ℕ) : Site n :=
  (((i / 4 / side n : ℕ) : ZMod (side n)), (((i / 4 % side n : ℕ) : ZMod (side n))))

private theorem decodeSite_fieldIndex (n : ℕ) (x : Site n) (γ : Fin 4) :
    decodeSite n (fieldIndex x γ).val = x := by
  have hγ := γ.isLt
  have hd : (4 * (x.1.val * side n + x.2.val) + γ.val) / 4 =
      x.1.val * side n + x.2.val := by omega
  have hL := NeZero.pos (side n)
  have hx := ZMod.val_lt x.2
  simp only [decodeSite, fieldIndex_val, hd]
  rw [Nat.mul_comm x.1.val (side n), Nat.add_comm (side n * x.1.val) x.2.val,
    Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt hx, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  exact Prod.ext (ZMod.natCast_zmod_val x.1) (ZMod.natCast_zmod_val x.2)

private theorem fieldIndex_inPhi (n : ℕ) (x : Site n) (γ : Fin 4) :
    InPhiBlock (fieldIndex x γ) := by
  unfold fieldIndex
  have hp := (fieldPairIndex x γ).isLt
  change (phiIdx (fieldPairIndex x γ) (γ.val % 2 == 1)).val < 2 * pairCount n
  unfold phiIdx
  split_ifs <;> simp only at * <;> omega

/-- The translation on generators of the slow field algebra. This map
acts on the external block; the integrated block will use the same map
in its own coordinates. -/
noncomputable def translateSlowGen (n : ℕ) (t : Position) :
    Gen (pairCount n) →ₗ[ℂ] Gen (pairCount n) :=
  (Pi.basisFun ℂ (Fin (4 * pairCount n))).constr ℂ fun i =>
    if InPhiBlock i then
      fermiPhase (indexColor i) t •
        majoranaVector n (liftSite (decodeSite n i.val) + t) (indexColor i)
    else Pi.single i 1

/-- The slow translation fixes generators of the integrated block. -/
theorem translateSlowGen_single_internal (n : ℕ) (t : Position)
    {i : Fin (4 * pairCount n)} (hi : ¬ InPhiBlock i) :
    translateSlowGen n t (Pi.single i 1) = Pi.single i 1 := by
  rw [← Pi.basisFun_apply ℂ _ i, translateSlowGen, Module.Basis.constr_basis,
    ite_eq_right hi, Pi.basisFun_apply]

/-- Translate the lifted Majorana field with the Fermi character
dictated by (2.22), across either antiperiodic seam. -/
theorem translateSlowGen_majoranaVector (n : ℕ) (t x : Position) (γ : Fin 4) :
    translateSlowGen n t (majoranaVector n x γ) =
      fermiPhase γ t • majoranaVector n (x + t) γ := by
  let y := reduceSite n x
  let q : Position := (x.1 / (side n : ℤ), x.2 / (side n : ℤ))
  have hx : liftSite y + periodDisplacement n q = x := liftSite_reduce_add_period n x
  have hs : seamSign n x = windingSign q := by
    rw [← hx, seamSign_add_period, seamSign_lift, mul_one]
  have ht : majoranaVector n (x + t) γ =
      windingSign q • majoranaVector n (liftSite y + t) γ := by
    rw [← hx, add_right_comm, majoranaVector_add_period]
  have hb : translateSlowGen n t (Pi.single (fieldIndex y γ) 1) =
      fermiPhase γ t • majoranaVector n (liftSite y + t) γ := by
    rw [translateSlowGen, ← Pi.basisFun_apply ℂ (Fin (4 * pairCount n)),
      Module.Basis.constr_basis, ite_eq_left (fieldIndex_inPhi n y γ),
      decodeSite_fieldIndex, indexColor_fieldIndex]
  change translateSlowGen n t (seamSign n x • Pi.single (fieldIndex y γ) 1) =
    fermiPhase γ t • majoranaVector n (x + t) γ
  rw [map_smul, hb, hs, ht, smul_comm (windingSign q)]

theorem translateSlowGen_siteVector (n : ℕ) (t x : Position) :
    translateSlowGen n t (siteVector n x) = siteVector n (x + t) := by
  unfold siteVector
  simp only [map_sum, map_smul, translateSlowGen_majoranaVector, fermiPhase_add, mul_smul]

/-- The algebra map for twisted translations of external variables. -/
@[expose] noncomputable def translateSlow (n : ℕ) (t : Position) :
    Alg (pairCount n) →ₐ[ℂ] Alg (pairCount n) :=
  ExteriorAlgebra.map (translateSlowGen n t)

theorem translateSlow_plaquetteVertex (n : ℕ) (t x : Position) :
    translateSlow n t (plaquetteVertex n x) = plaquetteVertex n (x + t) := by
  unfold translateSlow plaquetteVertex
  rw [ExteriorAlgebra.map_apply_ιMulti]
  congr 1
  funext i
  rw [Function.comp_apply, translateSlowGen_siteVector, add_right_comm]

theorem translateSlow_contourVertex (n : ℕ) (v : ℝ) (dir : Bool) (k : ℕ)
    (t x : Position) :
    translateSlow n t (contourVertex n v dir k x) = contourVertex n v dir k (x + t) := by
  unfold translateSlow contourVertex
  rw [map_smul, ExteriorAlgebra.map_apply_ιMulti]
  congr 2
  funext i
  rw [Function.comp_apply, translateSlowGen_siteVector, add_right_comm]

/-- Before seam reduction, a simultaneous translation cancels in the
difference of the two sites in (6.43). -/
theorem finiteCovariance_translate (n j : ℕ) (z : ℂ) (a b : Leg) (t : Position) :
    finiteCovariance n j z (a.1 + t, a.2) (b.1 + t, b.2) = finiteCovariance n j z a b := by
  simp only [finiteCovariance, add_sub_add_right_eq_sub]

end TiltedIsing.Impl.Reference.GMT17Native
