-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneWordSign
import Mathlib.Tactic

/-! # The sign of a retained Wick matching under transport -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

private theorem sign_mul_self_complex {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (p.sign : ℂ) * (p.sign : ℂ) = 1 := by
  rcases Int.units_eq_one_or p.sign with h | h <;> simp [h]

/-- The local input permutation signs, the fast matching sign and the
exterior permutation sign combine to the sign of the original plane
matching. The factor from reversing the fast covariances is included. -/
theorem routeB_retainedMatching_sign
    {r : ℕ} {d : Fin (r+1) → ℕ} {β : ∀ i, Fin (d i+2) → Bool × Bool}
    (K : NativePositionRetainedSubset (fun i => d i+2) β)
    (π : ∀ i, Equiv.Perm (Fin (d i+2))) (he : ∀ i, Even (d i+2)) :
    ∃ b w : Equiv.Perm (Fin K.pairs), ∃ t : Equiv.Perm (Fin K.degree),
      HEq (permuteWords (planeLatticeDatum K π he).family (planeWordPerm K π he))
        (exchangedFamily (relabelledFamily K.occurrences b w t)) ∧
      ∀ (σ : Equiv.Perm (Fin K.pairs)) (p : Equiv.Perm (Fin K.degree)),
        let ext := (finCongr (planeLatticeDatum_external K π he).symm).permCongr (p⁻¹ * t)
        ((planeLatticeDatum K π he).family.wickSign *
          (((∏ i, Equiv.Perm.sign (π i) : ℤˣ) : ℤ) : ℂ)) *
          (((wickRelabel b w σ)⁻¹).sign : ℂ) * (ext.sign : ℂ) * (-1) ^ K.pairs =
          K.occurrences.wickSign * (σ.sign : ℂ) * (p.sign : ℂ) := by
  obtain ⟨b,w,t,hFamily,hWick⟩ := planeLatticeDatum_wickSign K π he
  refine ⟨b,w,t,hFamily,?_⟩
  intro σ p ext
  have hMatching : (((wickRelabel b w σ)⁻¹).sign : ℂ) =
      (b.sign : ℂ) * (σ.sign : ℂ) * (w.sign : ℂ) := by
    simp [wickRelabel, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, mul_comm, mul_left_comm, mul_assoc]
  have hExt : (ext.sign : ℂ) = (p.sign : ℂ) * (t.sign : ℂ) := by
    simp [ext, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv]
  have hExchange : (-1 : ℂ) ^ K.pairs * (-1) ^ K.pairs = 1 := by
    rw [← mul_pow]
    norm_num
  rw [hWick, hMatching, hExt, exchangedFamily_wickSign, relabelledFamily_wickSign]
  calc
    _ = (((-1 : ℂ) ^ K.pairs * (-1) ^ K.pairs) *
      ((b.sign : ℂ) * (b.sign : ℂ)) * ((w.sign : ℂ) * (w.sign : ℂ)) *
      ((t.sign : ℂ) * (t.sign : ℂ))) *
      (K.occurrences.wickSign * (σ.sign : ℂ) * (p.sign : ℂ)) := by ring
    _ = _ := by rw [hExchange, sign_mul_self_complex, sign_mul_self_complex,
      sign_mul_self_complex]; simp

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
