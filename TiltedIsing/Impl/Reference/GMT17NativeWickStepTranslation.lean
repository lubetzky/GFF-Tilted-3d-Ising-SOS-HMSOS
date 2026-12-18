-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePartialWickExterior
public import TiltedIsing.Impl.Reference.GMT17NativeCovariancePeriods
public import TiltedIsing.Impl.Reference.GMT17NativeTwoBlockSites
import Mathlib.Tactic

/-! # Twisted translation through the actual native Wick integration

Both blocks translate with the same Fermi character and the same seam
sign. Exterior Wick naturality handles the sign of the resulting
permutation of the internal generators. -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock

/-- Lift of an integrated Majorana generator across the two seams. -/
@[expose] noncomputable def internalVector (n : ℕ) (x : Position) (γ : Fin 4) :
    Gen (pairCount n) :=
  seamSign n x • Pi.single (internalIndex n (reduceSite n x) γ) 1

theorem internalVector_lift (n : ℕ) (x : Site n) (γ : Fin 4) :
    internalVector n (liftSite x) γ = Pi.single (internalIndex n x γ) 1 := by
  rw [internalVector, seamSign_lift, reduceSite_lift, one_smul]

theorem majoranaVector_lift (n : ℕ) (x : Site n) (γ : Fin 4) :
    majoranaVector n (liftSite x) γ = Pi.single (fieldIndex x γ) 1 := by
  rw [majoranaVector, seamSign_lift, reduceSite_lift, one_smul]

private theorem internalVector_add_period (n : ℕ) (x q : Position) (γ : Fin 4) :
    internalVector n (x + periodDisplacement n q) γ = windingSign q • internalVector n x γ := by
  simp only [internalVector, reduceSite_add_period, seamSign_add_period, mul_smul]

/-- Translation on the combined external and integrated generator space. -/
noncomputable def translateBothGen (n : ℕ) (t : Position) :
    Gen (pairCount n) →ₗ[ℂ] Gen (pairCount n) :=
  (Pi.basisFun ℂ (Fin (4 * pairCount n))).constr ℂ fun i =>
    if InPhiBlock i then translateSlowGen n t (Pi.single i 1)
    else fermiPhase (internalLeg n i).2 t •
      internalVector n ((internalLeg n i).1 + t) (internalLeg n i).2

private theorem translateBothGen_single (n : ℕ) (t : Position)
    (i : Fin (4 * pairCount n)) :
    translateBothGen n t (Pi.single i 1) =
      if InPhiBlock i then translateSlowGen n t (Pi.single i 1)
      else fermiPhase (internalLeg n i).2 t •
        internalVector n ((internalLeg n i).1 + t) (internalLeg n i).2 := by
  rw [← Pi.basisFun_apply ℂ _ i, translateBothGen, Module.Basis.constr_basis,
    Pi.basisFun_apply]

theorem translateBothGen_majoranaVector (n : ℕ) (t x : Position) (γ : Fin 4) :
    translateBothGen n t (majoranaVector n x γ) =
      fermiPhase γ t • majoranaVector n (x + t) γ := by
  have h : translateBothGen n t (majoranaVector n x γ) =
      translateSlowGen n t (majoranaVector n x γ) := by
    simp only [majoranaVector, map_smul, translateBothGen_single,
      ite_eq_left (inPhi_fieldIndex n _ γ)]
  rw [h, translateSlowGen_majoranaVector]

theorem translateBothGen_internalVector (n : ℕ) (t x : Position) (γ : Fin 4) :
    translateBothGen n t (internalVector n x γ) =
      fermiPhase γ t • internalVector n (x + t) γ := by
  let y := reduceSite n x
  let q : Position := (x.1 / (side n : ℤ), x.2 / (side n : ℤ))
  have hx : liftSite y + periodDisplacement n q = x := liftSite_reduce_add_period n x
  have hs : seamSign n x = windingSign q := by
    rw [← hx, seamSign_add_period, seamSign_lift, mul_one]
  have ht : internalVector n (x + t) γ =
      windingSign q • internalVector n (liftSite y + t) γ := by
    rw [← hx, add_right_comm, internalVector_add_period]
  change translateBothGen n t (seamSign n x • Pi.single (internalIndex n y γ) 1) =
    fermiPhase γ t • internalVector n (x + t) γ
  rw [map_smul, translateBothGen_single, ite_eq_right (not_inPhi_internalIndex n y γ),
    internalLeg_internalIndex, hs, ht, smul_comm (windingSign q)]

theorem internalPairing_external_arg (n : ℕ) (C : Leg → Leg → ℂ)
    (x : Position) (γ : Fin 4) :
    internalPairing n C (majoranaVector n x γ) = 0 := by
  refine (Pi.basisFun ℂ (Fin (4 * pairCount n))).ext fun j => ?_
  simp only [Pi.basisFun_apply, LinearMap.zero_apply, majoranaVector, map_smul, LinearMap.smul_apply,
    internalPairing_single, ite_eq_left (Or.inl (inPhi_fieldIndex n _ γ)), smul_zero]

theorem internalPairing_external_arg_right (n : ℕ) (C : Leg → Leg → ℂ)
    (x : Position) (γ : Fin 4) (V : Gen (pairCount n)) :
    internalPairing n C V (majoranaVector n x γ) = 0 := by
  let L : Gen (pairCount n) →ₗ[ℂ] ℂ := (LinearMap.flip (internalPairing n C)) (majoranaVector n x γ)
  have h : L = 0 := by
    refine (Pi.basisFun ℂ (Fin (4 * pairCount n))).ext fun j => ?_
    change internalPairing n C ((Pi.basisFun ℂ _) j) (majoranaVector n x γ) = 0
    simp only [Pi.basisFun_apply, majoranaVector, map_smul, internalPairing_single,
      ite_eq_left (Or.inr (inPhi_fieldIndex n _ γ)), smul_zero]
  exact LinearMap.congr_fun h V

theorem internalPairing_internalVectors (n j : ℕ) (z : ℂ) (a b : Leg) :
    internalPairing n (finiteCovariance n j z) (internalVector n a.1 a.2)
        (internalVector n b.1 b.2) = finiteCovariance n j z a b := by
  let a₀ : Leg := (liftSite (reduceSite n a.1), a.2)
  let b₀ : Leg := (liftSite (reduceSite n b.1), b.2)
  let qa : Position := (a.1.1 / (side n : ℤ), a.1.2 / (side n : ℤ))
  let qb : Position := (b.1.1 / (side n : ℤ), b.1.2 / (side n : ℤ))
  have ha : a₀.1 + periodDisplacement n qa = a.1 := liftSite_reduce_add_period n a.1
  have hb : b₀.1 + periodDisplacement n qb = b.1 := liftSite_reduce_add_period n b.1
  have hsa : seamSign n a.1 = windingSign qa := by
    rw [← ha, seamSign_add_period, show seamSign n a₀.1 = 1 from seamSign_lift .., mul_one]
  have hsb : seamSign n b.1 = windingSign qb := by
    rw [← hb, seamSign_add_period, show seamSign n b₀.1 = 1 from seamSign_lift .., mul_one]
  have hC : finiteCovariance n j z a b =
      windingSign qa * (windingSign qb * finiteCovariance n j z a₀ b₀) := by
    calc
      _ = finiteCovariance n j z (a₀.1 + periodDisplacement n qa, a₀.2)
          (b₀.1 + periodDisplacement n qb, b₀.2) := by rw [ha, hb]
      _ = _ := by rw [finiteCovariance_add_period_left, finiteCovariance_add_period_right]
  rw [hC]
  simp only [internalVector, map_smul, LinearMap.smul_apply, internalPairing_single,
    not_inPhi_internalIndex, or_self, ite_false, internalLeg_internalIndex, hsa, hsb, smul_eq_mul]
  ring

/-- The actual pairing extended by zero to external legs is preserved by
translation of both blocks. -/
theorem internalPairing_translateBothGen (n j : ℕ) (z : ℂ) (t : Position)
    (U V : Gen (pairCount n)) :
    internalPairing n (finiteCovariance n j z) (translateBothGen n t U) (translateBothGen n t V) =
      internalPairing n (finiteCovariance n j z) U V := by
  let B := internalPairing n (finiteCovariance n j z)
  let T := translateBothGen n t
  have he : B.compl₁₂ T T = B := by
    refine (Pi.basisFun ℂ _).ext fun i => (Pi.basisFun ℂ _).ext fun k => ?_
    simp only [LinearMap.compl₁₂_apply, Pi.basisFun_apply, B, T]
    by_cases hi : InPhiBlock i
    · obtain ⟨x, γ, rfl⟩ := exists_fieldIndex_of_inPhi n i hi
      rw [← majoranaVector_lift, translateBothGen_majoranaVector]
      simp only [map_smul, internalPairing_external_arg, smul_zero, LinearMap.zero_apply]
    · by_cases hk : InPhiBlock k
      · obtain ⟨x, γ, rfl⟩ := exists_fieldIndex_of_inPhi n k hk
        rw [← majoranaVector_lift, translateBothGen_majoranaVector]
        simp only [map_smul, internalPairing_external_arg_right, smul_zero]
      · obtain ⟨x, γ, rfl⟩ := exists_internalIndex_of_not_inPhi n i hi
        obtain ⟨y, δ, rfl⟩ := exists_internalIndex_of_not_inPhi n k hk
        rw [← internalVector_lift, ← internalVector_lift, translateBothGen_internalVector,
          translateBothGen_internalVector]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [internalPairing_internalVectors n j z (liftSite x + t, γ) (liftSite y + t, δ),
          internalPairing_internalVectors n j z (liftSite x, γ) (liftSite y, δ)]
        rw [← mul_assoc, mul_comm (fermiPhase δ t) (fermiPhase γ t)]
        exact finiteCovariance_translate_twisted n j z (liftSite x, γ) (liftSite y, δ) t
  simpa only [LinearMap.compl₁₂_apply, B, T] using LinearMap.congr_fun (LinearMap.congr_fun he U) V

end TiltedIsing.Impl.Reference.GMT17Native
