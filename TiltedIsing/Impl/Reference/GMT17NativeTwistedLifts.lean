-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeBareReadout
import Mathlib.Tactic

/-! # Lift identities for the antiperiodic square

The unphased fields pick up the spin-structure sign across a period.
The Fermi phases are periodic since the side is even. These identities
allow lattice transformations to be evaluated at any representative. -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open scoped BigOperators

/-- Shift by an integer number of periods in each axis. -/
def periodDisplacement (n : ℕ) (q : Position) : Position :=
  ((side n : ℤ) * q.1, (side n : ℤ) * q.2)

/-- Spin-structure character for winding on the two antiperiodic seams. -/
def windingSign (q : Position) : ℂ :=
  if (q.1 + q.2) % 2 = 0 then 1 else -1

theorem reduceSite_lift (n : ℕ) (x : Site n) :
    reduceSite n (liftSite x) = x :=
  Prod.ext (ZMod.intCast_zmod_cast x.1) (ZMod.intCast_zmod_cast x.2)

theorem reduceSite_add_period (n : ℕ) (x q : Position) :
    reduceSite n (x + periodDisplacement n q) = reduceSite n x := by
  apply Prod.ext <;> simp [reduceSite, periodDisplacement, Int.cast_add, Int.cast_mul]

theorem seamSign_add_period (n : ℕ) (x q : Position) :
    seamSign n (x + periodDisplacement n q) = windingSign q * seamSign n x := by
  have hL : (side n : ℤ) ≠ 0 := by exact_mod_cast (NeZero.ne (side n))
  simp only [seamSign, windingSign, Prod.fst_add, Prod.snd_add, periodDisplacement,
    Int.add_mul_ediv_left _ _ hL]
  by_cases hx : (x.1 / (side n : ℤ) + x.2 / (side n : ℤ)) % 2 = 0 <;>
    by_cases hq : (q.1 + q.2) % 2 = 0
  · have h : (x.1 / (side n : ℤ) + q.1 + (x.2 / (side n : ℤ) + q.2)) % 2 = 0 := by omega
    simp [hx, hq, h]
  · have h : (x.1 / (side n : ℤ) + q.1 + (x.2 / (side n : ℤ) + q.2)) % 2 ≠ 0 := by omega
    simp [hx, hq, h]
  · have h : (x.1 / (side n : ℤ) + q.1 + (x.2 / (side n : ℤ) + q.2)) % 2 ≠ 0 := by omega
    simp [hx, hq, h]
  · have h : (x.1 / (side n : ℤ) + q.1 + (x.2 / (side n : ℤ) + q.2)) % 2 = 0 := by omega
    simp [hx, hq, h]

theorem seamSign_lift (n : ℕ) (x : Site n) : seamSign n (liftSite x) = 1 := by
  have h₁ : (x.1.val : ℤ) < side n := by exact_mod_cast ZMod.val_lt x.1
  have h₂ : (x.2.val : ℤ) < side n := by exact_mod_cast ZMod.val_lt x.2
  have h₁' := Int.ediv_eq_zero_of_lt (by positivity : (0 : ℤ) ≤ x.1.val) h₁
  have h₂' := Int.ediv_eq_zero_of_lt (by positivity : (0 : ℤ) ≤ x.2.val) h₂
  simp only [seamSign, liftSite, h₁', h₂', zero_add, Int.zero_emod, ite_true]

/-- The lift of the reduced position and the original position differ
by the periods counted by the two floor quotients. -/
theorem liftSite_reduce_add_period (n : ℕ) (x : Position) :
    liftSite (reduceSite n x) +
      periodDisplacement n (x.1 / (side n : ℤ), x.2 / (side n : ℤ)) = x := by
  have hmod (a : ℤ) : (((a : ZMod (side n)).val : ℕ) : ℤ) = a % (side n : ℤ) :=
    ZMod.val_intCast a
  exact Prod.ext
    (by simpa only [liftSite, reduceSite, Prod.fst_add, periodDisplacement, hmod] using
      Int.emod_add_mul_ediv x.1 (side n : ℤ))
    (by simpa only [liftSite, reduceSite, Prod.snd_add, periodDisplacement, hmod] using
      Int.emod_add_mul_ediv x.2 (side n : ℤ))

/-- The Fermi characters are unchanged by either full period. -/
theorem fermiPhase_add_period (n : ℕ) (γ : Fin 4) (x q : Position) :
    fermiPhase γ (x + periodDisplacement n q) = fermiPhase γ x := by
  rw [fermiPhase_add]
  have h : fermiPhase γ (periodDisplacement n q) = 1 := by
    have hperiod (m : ℤ) :
        Complex.exp (((Real.pi * (side n : ℝ) * (m : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
      let k : ℤ := ((n : ℤ) + 2) * m
      rw [← Complex.exp_int_mul_two_pi_mul_I k]
      congr 1
      push_cast [k, side]
      ring
    fin_cases γ
    · simp [fermiPhase, fermiPoint, positionCharacter]
    · simpa [fermiPhase, fermiPoint, positionCharacter, periodDisplacement, mul_assoc] using
        hperiod q.1
    · simpa [fermiPhase, fermiPoint, positionCharacter, periodDisplacement, Int.cast_add,
        mul_add, mul_assoc] using hperiod (q.1 + q.2)
    · simpa [fermiPhase, fermiPoint, positionCharacter, periodDisplacement, mul_assoc] using
        hperiod q.2
  rw [h, mul_one]

theorem majoranaVector_add_period (n : ℕ) (x q : Position) (γ : Fin 4) :
    majoranaVector n (x + periodDisplacement n q) γ =
      windingSign q • majoranaVector n x γ := by
  simp only [majoranaVector, reduceSite_add_period, seamSign_add_period, mul_smul]

theorem siteVector_add_period (n : ℕ) (x q : Position) :
    siteVector n (x + periodDisplacement n q) = windingSign q • siteVector n x := by
  unfold siteVector
  simp only [majoranaVector_add_period, fermiPhase_add_period, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro γ _
  rw [smul_comm]

private theorem windingSign_sq (q : Position) : windingSign q ^ 2 = 1 := by
  unfold windingSign
  split_ifs <;> norm_num

/-- The two seam signs cancel on each parallel bond. In particular the
plaquette word can be evaluated at any lift of its starting point. -/
theorem plaquetteVertex_add_period (n : ℕ) (x q : Position) :
    plaquetteVertex n (x + periodDisplacement n q) = plaquetteVertex n x := by
  unfold plaquetteVertex
  have hw : (fun i : Fin 4 => siteVector n ((x + periodDisplacement n q) +
      plaquetteOffset i)) = fun i => windingSign q • siteVector n (x + plaquetteOffset i) := by
    funext i
    rw [add_right_comm, siteVector_add_period]
  have hprod : (∏ _ : Fin 4, windingSign q) = 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc
      windingSign q ^ 4 = (windingSign q ^ 2) ^ 2 := by rw [← pow_mul]
      _ = 1 := by rw [windingSign_sq, one_pow]
  rw [hw, AlternatingMap.map_smul_univ, hprod, one_smul]

/-- The same cancellation applies to the full exterior word of a contour,
including the corrected winding contour. -/
theorem contourVertex_add_period (n : ℕ) (v : ℝ) (dir : Bool) (k : ℕ) (x q : Position) :
    contourVertex n v dir k (x + periodDisplacement n q) = contourVertex n v dir k x := by
  unfold contourVertex
  have hw : (fun i : Fin (2 * k) => siteVector n ((x + periodDisplacement n q) +
      contourOffset dir k i)) =
      fun i => windingSign q • siteVector n (x + contourOffset dir k i) := by
    funext i
    rw [add_right_comm, siteVector_add_period]
  rw [hw, AlternatingMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, pow_mul, windingSign_sq, one_pow, one_smul]

end TiltedIsing.Impl.Reference.GMT17Native
