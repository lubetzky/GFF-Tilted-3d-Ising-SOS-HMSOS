-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceInitialEnvelope
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusTranslation
import Mathlib.Tactic

/-! # Change of fixed source origin for the absolute disc mass -/

public section

namespace TiltedIsing.Impl.RG

private theorem anchoredPositionWeight_moveOrigin_le
    {n : ℕ} (x : Fin n → (ℤ × ℤ)) (t : (ℤ × ℤ)) {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    jetPositionWeight κ s (Fin.cons t x) ≤
      Real.exp (κ * Real.sqrt (s * ‖rgIntegerDisplacement t‖)) *
        jetPositionWeight κ s (Fin.cons (0 : ℤ × ℤ) x) := by
  let y : Fin (n + 1) → ℤ × ℤ := Fin.cons 0 x
  let z : Fin (n + 1) → ℤ × ℤ := Fin.cons t x
  let D := jetPositionDiameter y
  let L := ‖rgIntegerDisplacement t‖₊
  let d (ij : Fin (n + 1) × Fin (n + 1)) := ‖rgIntegerDisplacement (y ij.1 - y ij.2)‖₊
  have hD (i j : Fin (n + 1)) : d (i,j) ≤ D := by
    change d (i,j) ≤ Finset.univ.sup d
    exact Finset.le_sup (f := d) (Finset.mem_univ (i,j))
  have hZ : jetPositionDiameter z ≤ D + L := by
    apply Finset.sup_le
    rintro ⟨i,j⟩ _
    change ‖rgIntegerDisplacement (z i - z j)‖₊ ≤ D + L
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simp [z, rgIntegerDisplacement]
    · have hj : ‖rgIntegerDisplacement (x j')‖₊ ≤ D := by
        simpa only [d, y, Fin.cons_succ, Fin.cons_zero, sub_zero] using hD j'.succ 0
      simpa only [z, Fin.cons_zero, Fin.cons_succ, rgIntegerDisplacement_sub'] using
        (nnnorm_sub_le (rgIntegerDisplacement t) (rgIntegerDisplacement (x j'))).trans
          ((add_le_add (le_refl L) hj).trans_eq (add_comm L D))
    · have hi : ‖rgIntegerDisplacement (x i')‖₊ ≤ D := by
        simpa only [d, y, Fin.cons_succ, Fin.cons_zero, sub_zero] using hD i'.succ 0
      simpa only [z, Fin.cons_zero, Fin.cons_succ, rgIntegerDisplacement_sub'] using
        (nnnorm_sub_le (rgIntegerDisplacement (x i')) (rgIntegerDisplacement t)).trans (add_le_add hi (le_refl L))
    · exact (hD i'.succ j'.succ).trans (le_add_of_nonneg_right (by positivity : 0 ≤ L))
  have hR : (jetPositionDiameter z : ℝ) ≤ D + L := by exact_mod_cast hZ
  have hq : Real.sqrt (s * (jetPositionDiameter z : ℝ)) ≤
      Real.sqrt (s * ‖rgIntegerDisplacement t‖) + Real.sqrt (s * (D : ℝ)) := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    have hm := mul_le_mul_of_nonneg_left hR hs
    have h₁ := Real.sq_sqrt (show 0 ≤ s * ‖rgIntegerDisplacement t‖ by positivity)
    have h₂ := Real.sq_sqrt (show 0 ≤ s * (D : ℝ) by positivity)
    have h₃ : 0 ≤ Real.sqrt (s * ‖rgIntegerDisplacement t‖) * Real.sqrt (s * (D : ℝ)) := by positivity
    change s * (jetPositionDiameter z : ℝ) ≤ _
    change s * (jetPositionDiameter z : ℝ) ≤ s * ((D : ℝ) + ‖rgIntegerDisplacement t‖) at hm
    nlinarith
  unfold jetPositionWeight
  rw [← Real.exp_add, ← mul_add]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hq hκ)

/-- Changing the position coordinates to one fixed marked anchor changes
the disc weight by at most one finite factor, uniform in the field degree. -/
theorem hmsosSampledSourceDiscMass_center_of_discMass
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (U : SourceRGRawKernel) (t : (ℤ × ℤ))
    (h : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖) :
    Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 (fun i => z.2.2 i + t)‖ := by
  let T (z : HmsosSampledSourceCoefficient) : HmsosSampledSourceCoefficient :=
    ⟨z.1, z.2.1, fun i => z.2.2 i + t⟩
  have hT : Function.Injective T := by
    rintro ⟨n, α, x⟩ ⟨m, β, y⟩ he
    obtain rfl : n = m := congrArg Sigma.fst he
    have e := (Sigma.mk.inj he).2.eq
    have ha : α = β := congrArg Prod.fst e
    have hx : x = y := funext fun i => add_right_cancel (congrFun (congrArg Prod.snd e) i)
    simp only [ha, hx]
  let C := Real.exp (κ * Real.sqrt (s * ‖rgIntegerDisplacement t‖))
  refine ((h.comp_injective hT).mul_left C).of_nonneg_of_le (fun z => by
    unfold hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
    positivity) ?_
  intro z
  have ht : Fin.cons t (fun i => z.2.2 i + t) = fun j => (Fin.cons (0 : ℤ × ℤ) z.2.2 : Fin (z.1 + 1) → ℤ × ℤ) j + t := by
    funext j
    exact Fin.cases (by simp) (fun _ => rfl) j
  have hw := anchoredPositionWeight_moveOrigin_le (fun i => z.2.2 i + t) t hκ hs.le
  rw [ht, jetPositionWeight, jetPositionDiameter_translate, ← jetPositionWeight] at hw
  change _ ≤ C * _ at hw
  simp only [T, Function.comp_apply, hmsosSampledSourceDiscWeight, sourceAnchoredAreaWeight, ← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by positivity)) (norm_nonneg _)).trans_eq
  ac_rfl

end TiltedIsing.Impl.RG
