-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCanonicalReciprocalParallelograms
import Mathlib.Tactic

/-! # Periodic lifts of shifted momenta and centered reciprocal cells -/

public section

namespace TiltedIsing.Impl.RG

open Set MeasureTheory
open scoped Function

/-- A momentum shifted through either Brillouin seam still labels the
same lattice character. These shifts index all periodic copies of a cell. -/
@[expose] noncomputable def coefficientRgBrillouinShift (m : ℤ × ℤ) : ℝ × ℝ :=
  (2 * Real.pi * m.1, 2 * Real.pi * m.2)

private noncomputable def reciprocalPlaneWave (p : ℝ × ℝ) : AddChar (ℤ × ℤ) ℂ where
  toFun x := Complex.exp (-Complex.I * (momentumPairing p (x.1, x.2) : ℂ))
  map_zero_eq_one' := by simp [momentumPairing]
  map_add_eq_mul' x y := by
    rw [← Complex.exp_add]
    congr 1
    simp [momentumPairing]
    ring

private theorem exists_shift_of_planeWave_eq {p q : ℝ × ℝ}
    (h : reciprocalPlaneWave p = reciprocalPlaneWave q) :
    ∃ m, p = q + coefficientRgBrillouinShift m := by
  have component (x : ℤ × ℤ) : ∃ n : ℤ,
      momentumPairing p (x.1, x.2) = momentumPairing q (x.1, x.2) + 2 * Real.pi * n := by
    have hx := congrArg (fun α : AddChar (ℤ × ℤ) ℂ => α x) h
    change Complex.exp (-Complex.I * (momentumPairing p (x.1, x.2) : ℂ)) =
      Complex.exp (-Complex.I * (momentumPairing q (x.1, x.2) : ℂ)) at hx
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hx
    refine ⟨-n, ?_⟩
    have hi := congrArg Complex.im hn
    simp [Complex.mul_im, mul_comm, mul_left_comm] at hi
    push_cast
    linarith
  obtain ⟨m, hm⟩ := component (1, 0)
  obtain ⟨n, hn⟩ := component (0, 1)
  exact ⟨(m, n), Prod.ext (by simpa [momentumPairing, coefficientRgBrillouinShift] using hm)
    (by simpa [momentumPairing, coefficientRgBrillouinShift] using hn)⟩

/-- Every point of the affine lattice in dual period coordinates is an
actual shifted quotient momentum up to a Brillouin shift. This gives the
converse to character resonance for oblique periods (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem exists_coefficientRgShiftedMomentum_of_dual_label
    (B : RGPeriodBasis) (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
    (m : ℤ × ℤ) :
    ∃ (χ : AddChar ((ℤ × ℤ) ⧸ rgPeriodLattice B) ℂ) (k : ℤ × ℤ),
      (coefficientRgPeriodPairing B).symm
          (coefficientRgPeriodPairing B (infraredCharacterMomentum τ) +
            coefficientRgBrillouinShift m) =
        infraredCharacterMomentum (infraredShiftedCharacter (rgPeriodLattice B) τ χ) +
          coefficientRgBrillouinShift k := by
  let Γ := rgPeriodLattice B
  let U := coefficientRgPeriodPairing B
  let q := U.symm (U (infraredCharacterMomentum τ) + coefficientRgBrillouinShift m)
  let a := reciprocalPlaneWave q
  let b := τ / a
  have hq : U q = U (infraredCharacterMomentum τ) + coefficientRgBrillouinShift m :=
    U.apply_symm_apply _
  have hperiod (x : ℤ × ℤ) (z : ℤ)
      (hx : momentumPairing q (x.1, x.2) = momentumPairing (infraredCharacterMomentum τ) (x.1, x.2) +
        2 * Real.pi * z) : b x = 1 := by
    have hax : a x = τ x := by
      rw [infraredCharacterMomentum_apply τ hτ x]
      change Complex.exp (-Complex.I * (momentumPairing q (x.1, x.2) : ℂ)) = _
      apply Complex.exp_eq_exp_iff_exists_int.mpr
      use -z
      rw [hx]
      push_cast
      ring
    simp only [b, AddChar.div_apply']
    rw [hax, div_self (τ.val_isUnit x).ne_zero]
  have hb : Γ ≤ b.toAddMonoidHom.ker := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change b (B.a, B.c) = 1
      exact hperiod _ m.1 (congrArg Prod.fst hq)
    · change b (B.b, B.d) = 1
      exact hperiod _ m.2 (congrArg Prod.snd hq)
  let χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ :=
    AddChar.toAddMonoidHomEquiv.symm (QuotientAddGroup.lift Γ b.toAddMonoidHom hb)
  let α := infraredShiftedCharacter Γ τ χ
  have ha : α = a := by
    ext x
    simp only [α, infraredShiftedCharacter, AddChar.div_apply',
      AddChar.compAddMonoidHom_apply]
    change τ x / χ (x : (ℤ × ℤ) ⧸ Γ) = a x
    have hχ : χ (x : (ℤ × ℤ) ⧸ Γ) = b x := rfl
    rw [hχ]
    simp only [b, AddChar.div_apply']
    exact div_div_cancel₀ (τ.val_isUnit x).ne_zero
  have hα (x : ℤ × ℤ) : ‖α x‖ = 1 := by
    rw [ha]
    change ‖Complex.exp (-Complex.I * (momentumPairing q (x.1, x.2) : ℂ))‖ = 1
    rw [neg_mul, ← mul_neg, ← Complex.ofReal_neg, Complex.norm_exp_I_mul_ofReal]
  have hw : reciprocalPlaneWave q = reciprocalPlaneWave (infraredCharacterMomentum α) := by
    ext x
    exact (DFunLike.congr_fun ha x).symm.trans (infraredCharacterMomentum_apply α hα x)
  obtain ⟨k, hk⟩ := exists_shift_of_planeWave_eq hw
  exact ⟨χ, k, hk⟩

private theorem exists_centered_reciprocal_coordinate (x c : ℝ) :
    ∃ n : ℤ, c + 2 * Real.pi * n - Real.pi ≤ x ∧ x ≤ c + 2 * Real.pi * n + Real.pi := by
  let d := 2 * Real.pi
  have hd : 0 < d := by dsimp [d]; positivity
  let u := (x - c) / d + 1 / 2
  let n := ⌊u⌋
  have hlo := (le_div_iff₀ hd).mp (show (n : ℝ) - 1 / 2 ≤ (x - c) / d by
    have hn : (n : ℝ) ≤ u := Int.floor_le u
    dsimp only [u] at hn
    linarith)
  have hhi := (div_le_iff₀ hd).mp (show (x - c) / d ≤ (n : ℝ) + 1 / 2 by
    have hn : u < (n : ℝ) + 1 := Int.lt_floor_add_one u
    dsimp only [u] at hn
    linarith)
  dsimp only [d] at hlo hhi
  exact ⟨n, by linarith, by linarith⟩

/-- The affine dual lattice center, translated to coordinates relative
to a Fermi origin. Every such center is a lift of an actual shifted
quotient momentum by `exists_coefficientRgShiftedMomentum_of_dual_label`. -/
@[expose] noncomputable def coefficientRgDualCellCenter
    (B : RGPeriodBasis) (τ : AddChar (ℤ × ℤ) ℂ) (origin : ℝ × ℝ) (m : ℤ × ℤ) :
    ℝ × ℝ :=
  (coefficientRgPeriodPairing B).symm
    (coefficientRgPeriodPairing B (infraredCharacterMomentum τ) +
      coefficientRgBrillouinShift m) - origin

/-- Every point lies in a centered cell of the affine dual lattice. -/
theorem exists_mem_coefficientRgReciprocalCell_dual
    (B : RGPeriodBasis) (τ : AddChar (ℤ × ℤ) ℂ) (origin x : ℝ × ℝ) :
    ∃ m, x ∈ coefficientRgReciprocalCell B (coefficientRgDualCellCenter B τ origin m) := by
  let U := coefficientRgPeriodPairing B
  let c := U (infraredCharacterMomentum τ)
  obtain ⟨m, hm⟩ := exists_centered_reciprocal_coordinate (U (x + origin)).1 c.1
  obtain ⟨n, hn⟩ := exists_centered_reciprocal_coordinate (U (x + origin)).2 c.2
  refine ⟨(m, n), ?_⟩
  change U x ∈ coefficientRgReciprocalRectangle (2 * Real.pi) (2 * Real.pi)
    (U (U.symm (c + coefficientRgBrillouinShift (m, n)) - origin))
  rw [map_sub, U.apply_symm_apply]
  simp only [coefficientRgReciprocalRectangle, mem_prod, mem_Icc, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_add, Prod.snd_add, coefficientRgBrillouinShift]
  rw [map_add, Prod.fst_add] at hm
  rw [map_add, Prod.snd_add] at hn
  exact ⟨⟨by linarith [hm.1], by linarith [hm.2]⟩, ⟨by linarith [hn.1], by linarith [hn.2]⟩⟩

/-- With periodic copies included, the actual shifted character cells
cover the whole plane in every translated Fermi chart, including at the
Brillouin seams (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem exists_mem_coefficientRgReciprocalCell_periodic
    (B : RGPeriodBasis) (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
    (origin x : ℝ × ℝ) :
    ∃ (χ : AddChar ((ℤ × ℤ) ⧸ rgPeriodLattice B) ℂ) (k : ℤ × ℤ),
      x ∈ coefficientRgReciprocalCell B
        (infraredCharacterMomentum (infraredShiftedCharacter (rgPeriodLattice B) τ χ) +
          coefficientRgBrillouinShift k - origin) := by
  obtain ⟨m, hm⟩ := exists_mem_coefficientRgReciprocalCell_dual B τ origin x
  obtain ⟨χ, k, hk⟩ := exists_coefficientRgShiftedMomentum_of_dual_label B τ hτ m
  exact ⟨χ, k, by simpa only [coefficientRgDualCellCenter, hk] using hm⟩

end TiltedIsing.Impl.RG
