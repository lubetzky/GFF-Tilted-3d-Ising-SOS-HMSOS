-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeMajoranaDoubling
public import TiltedIsing.Impl.Reference.GMT17NativeTwoBlockSites
import all TiltedIsing.Impl.Reference.GMT17NativeMajoranaDoubling
import all TiltedIsing.Impl.Reference.GMT17NativeBareRooted
import all TiltedIsing.Impl.Reference.GMT17NativeBareContourMoment
import Mathlib.Tactic

/-! # Pinning an occurrence of a charged bare word

A phased bare leg consists of eight signed unit coordinate vectors
after doubling. For a fixed output generator and fixed offset, each of
the eight choices contributes for at most one torus start. This removes
the volume factor before the connected estimate is applied.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock TiltedIsing.Impl.Grassmann

private def externalSlot (n : ℕ) (x : Site n) (γ : Fin 4) : Fin (2 * pairCount n) :=
  ⟨(fieldIndex x γ).val, inPhi_fieldIndex n x γ⟩

private theorem externalSlot_injective (n : ℕ) (γ : Fin 4) :
    Function.Injective (fun x => externalSlot n x γ) := by
  intro x y h
  have hv := congrArg (fun i : Fin (2 * pairCount n) => i.val) h
  have he : fieldIndex x γ = fieldIndex y γ := Fin.ext hv
  exact (fieldIndex_injective he).1

/-- Charged vector for the full phased field at a lifted lattice site. -/
noncomputable def chargedBareLeg (n : ℕ) (x : Position) : GeneratorSpace (2 * pairCount n) :=
  duplicateMajorana (2 * pairCount n) (slowCoordinates (pairCount n) (siteVector n x))

private theorem chargedBareLeg_eq (n : ℕ) (x : Position) :
    chargedBareLeg n x =
      ∑ γ, ((fermiPrefactor γ * fermiPhase γ x) * seamSign n x) •
        (blackVector (externalSlot n (reduceSite n x) γ) +
          whiteVector (externalSlot n (reduceSite n x) γ)) := by
  classical
  unfold chargedBareLeg siteVector majoranaVector
  simp only [map_sum, map_smul, smul_smul]
  apply Finset.sum_congr rfl
  intro γ _
  let i := externalSlot n (reduceSite n x) γ
  have hi : slowIndex (pairCount n) i = fieldIndex (reduceSite n x) γ := Fin.ext rfl
  rw [← hi, slowCoordinates_slow, duplicateMajorana_single]

private theorem norm_phase_factor (n : ℕ) (x : Position) (γ : Fin 4) :
    ‖(fermiPrefactor γ * fermiPhase γ x) * seamSign n x‖ = 1 := by
  have ha : ‖fermiPrefactor γ‖ = 1 := by
    fin_cases γ <;> simp [fermiPrefactor]
  have hb : ‖fermiPhase γ x‖ = 1 := by
    rw [fermiPhase, positionCharacter, Complex.norm_exp]
    simp [Complex.mul_re]
  have hc : ‖seamSign n x‖ = 1 := by
    unfold seamSign
    split_ifs <;> simp
  simp only [norm_mul, ha, hb, hc, mul_one]

private def chargedIndex {d : ℕ} (white : Bool) (i : Fin d) : Fin (2 * d) :=
  if white then ⟨d + i.val, by have := i.isLt; omega⟩ else i.castLE (by omega)

private theorem chargedIndex_injective {d : ℕ} (white : Bool) :
    Function.Injective (chargedIndex (d := d) white) := by
  intro x y h
  have hh := congrArg Fin.val h
  cases white <;> simp [chargedIndex] at hh <;> exact Fin.ext hh

private theorem chargedBareLeg_eval_bound (n : ℕ) (x : Position)
    (g : Fin (2 * (2 * pairCount n))) :
    ‖chargedBareLeg n x g‖ ≤
      ∑ γ : Fin 4, ∑ white : Bool,
        if chargedIndex white (externalSlot n (reduceSite n x) γ) = g then (1 : ℝ) else 0 := by
  classical
  rw [chargedBareLeg_eq, Finset.sum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_phase_factor, one_mul, Pi.add_apply,
    Fintype.sum_bool]
  refine (norm_add_le _ _).trans ?_
  simp only [blackVector, whiteVector, chargedIndex, Bool.false_eq_true, ite_false, ite_true,
    Pi.single_apply, apply_ite Norm.norm, norm_one, norm_zero, eq_comm]
  exact le_of_eq (add_comm _ _)

/-- The absolute mass of a charged bare field, including the phases of (2.22). -/
theorem chargedBareLeg_sum_norm_le (n : ℕ) (x : Position) :
    (∑ g, ‖chargedBareLeg n x g‖) ≤ 8 := by
  classical
  refine (Finset.sum_le_sum fun g _ => chargedBareLeg_eval_bound n x g).trans ?_
  rw [Finset.sum_comm]
  have hsum (γ : Fin 4) : (∑ g : Fin (2 * (2 * pairCount n)), ∑ white : Bool,
      if chargedIndex white (externalSlot n (reduceSite n x) γ) = g then (1 : ℝ) else 0) = 2 := by
    rw [Finset.sum_comm]
    simp
  simp_rw [hsum]
  norm_num

/-- For each fixed directed offset and fixed root generator, the
sum over all torus starts costs only the charged field multiplicity. -/
theorem chargedBareLeg_pinned_sum_norm_le (n : ℕ) (d : Position)
    (g : Fin (2 * (2 * pairCount n))) :
    (∑ x : Site n, ‖chargedBareLeg n (liftSite x + d) g‖) ≤ 8 := by
  classical
  refine (Finset.sum_le_sum fun x _ => chargedBareLeg_eval_bound n (liftSite x + d) g).trans ?_
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Site n)))]
  calc
    _ ≤ ∑ _γ : Fin 4, ∑ _white : Bool, (1 : ℝ) := by
      refine Finset.sum_le_sum fun γ _ => Finset.sum_le_sum fun white _ => ?_
      let f (x : Site n) := chargedIndex white (externalSlot n (reduceSite n (liftSite x + d)) γ)
      have hf : Function.Injective f := by
        intro x y h
        apply add_right_cancel (b := reduceSite n d)
        simpa only [reduceSite_lift_add] using
          externalSlot_injective n γ (chargedIndex_injective white h)
      change (∑ x, if f x = g then (1 : ℝ) else 0) ≤ 1
      by_cases he : ∃ x, f x = g
      · obtain ⟨y, hy⟩ := he
        have hxy (x : Site n) : f x = g ↔ x = y := hy ▸ hf.eq_iff
        simp [hxy]
      · simp [not_exists.mp he]
    _ = 8 := by norm_num

end TiltedIsing.Impl.Reference.GMT17Native
