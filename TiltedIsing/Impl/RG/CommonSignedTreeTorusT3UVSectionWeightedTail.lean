-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionWeightedMember
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionOwnerBall
import Mathlib.Tactic

/-! # Weighted tails of plane receivers and their nonzero torus images

A weighted `ℓ¹` bound gives an exponential tail on any set of points whose displacement is large.
For a pinned receiver, every nonzero period image of an emitter in the quarter-systole ball has
displacement at least three quarters of the systole. -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge

/-- The weighted mass controls the unweighted tail outside a displacement radius. -/
theorem uvKernelWeighted_distanceTail_le (κ s R M : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s)
    (f : Pt → ℂ) (hweighted : Summable (fun z : Pt =>
      jetKernelOneStepLineWeight κ (s / 2) z * ‖f z‖))
    (hmass : ∑' z : Pt, jetKernelOneStepLineWeight κ (s / 2) z * ‖f z‖ ≤ M)
    (A : Set Pt) (hA : ∀ z ∈ A, R ≤ ‖rgIntegerDisplacement z‖) :
    Summable (fun z : A => ‖f z.val‖) ∧
      ∑' z : A, ‖f z.val‖ ≤ M * Real.exp (-κ * Real.sqrt ((s / 2) * R)) := by
  let weight (z : Pt) := jetKernelOneStepLineWeight κ (s / 2) z
  let major (z : Pt) := weight z * ‖f z‖
  let α := κ * Real.sqrt ((s / 2) * R)
  have hmajor : Summable major := by simpa only [major, weight] using hweighted
  have hnonneg (z : Pt) : 0 ≤ major z := by
    dsimp [major, weight, jetKernelOneStepLineWeight]
    positivity
  have hExp (z : A) : Real.exp α ≤ weight z.val := by
    unfold α weight jetKernelOneStepLineWeight
    apply Real.exp_le_exp.mpr
    refine mul_le_mul_of_nonneg_left ?_ hκ
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left (hA z.val z.property) (by positivity)
  have hpoint (z : A) : ‖f z.val‖ ≤ Real.exp (-α) * major z.val := by
    have hle : Real.exp α * ‖f z.val‖ ≤ major z.val := by
      dsimp [major, weight]
      exact (mul_le_mul_of_nonneg_right (hExp z) (norm_nonneg _)).trans_eq (by ring)
    rw [Real.exp_neg]
    exact (le_inv_mul_iff₀ (Real.exp_pos α)).mpr hle
  have hmajorA : Summable (fun z : A => major z.val) := hmajor.subtype A
  have htail : Summable (fun z : A => ‖f z.val‖) :=
    hmajorA.mul_left (Real.exp (-α)) |>.of_nonneg_of_le
      (fun _ => norm_nonneg _) hpoint
  have hsub : (∑' z : A, major z.val) ≤ ∑' z : Pt, major z :=
    Summable.tsum_subtype_le major A hnonneg hmajor
  refine ⟨htail, ?_⟩
  calc
    ∑' z : A, ‖f z.val‖ ≤ ∑' z : A, Real.exp (-α) * major z.val :=
      htail.tsum_le_tsum hpoint (hmajorA.mul_left _)
    _ = Real.exp (-α) * ∑' z : A, major z.val := tsum_mul_left
    _ ≤ Real.exp (-α) * ∑' z : Pt, major z :=
      mul_le_mul_of_nonneg_left hsub (Real.exp_nonneg _)
    _ ≤ Real.exp (-α) * M := mul_le_mul_of_nonneg_left hmass (Real.exp_nonneg _)
    _ = M * Real.exp (-κ * Real.sqrt ((s / 2) * R)) := by
      rw [mul_comm (Real.exp (-α)) M]
      congr 1
      dsimp [α]
      ring_nf

end TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Lozenge

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

private theorem momentumNorm_le_sqrt_two_mul_norm (x : ℝ × ℝ) :
    momentumNorm x ≤ Real.sqrt 2 * ‖x‖ := by
  rw [momentumNorm, Prod.norm_def]
  have ha : ‖x.1‖ ≤ max ‖x.1‖ ‖x.2‖ := le_max_left _ _
  have hb : ‖x.2‖ ≤ max ‖x.1‖ ‖x.2‖ := le_max_right _ _
  have hmax : 0 ≤ max ‖x.1‖ ‖x.2‖ := le_trans (norm_nonneg _) ha
  have hn1 : ‖x.1‖ ^ 2 = x.1 ^ 2 := by simp [Real.norm_eq_abs]
  have hn2 : ‖x.2‖ ^ 2 = x.2 ^ 2 := by simp [Real.norm_eq_abs]
  have hsq1 : x.1 ^ 2 ≤ (max ‖x.1‖ ‖x.2‖) ^ 2 := by
    nlinarith [mul_nonneg (norm_nonneg x.1) (sub_nonneg.mpr ha), hn1]
  have hsq2 : x.2 ^ 2 ≤ (max ‖x.1‖ ‖x.2‖) ^ 2 := by
    nlinarith [mul_nonneg (norm_nonneg x.2) (sub_nonneg.mpr hb), hn2]
  have hsum : x.1 ^ 2 + x.2 ^ 2 ≤ 2 * (max ‖x.1‖ ‖x.2‖) ^ 2 := by
    linarith
  calc
    Real.sqrt (x.1 ^ 2 + x.2 ^ 2) ≤ Real.sqrt (2 * (max ‖x.1‖ ‖x.2‖) ^ 2) :=
      Real.sqrt_le_sqrt hsum
    _ = Real.sqrt 2 * max ‖x.1‖ ‖x.2‖ := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq_eq_abs,
        abs_of_nonneg hmax]

/-- Every nonzero period image of a pinned receiver and a quarter-systole emitter is in the
weighted tail at radius `3 λ / 4`. The period lower bound is the defining systole of the torus. -/
theorem uvSection_periodNonzero_tail_le (T : RGTorusShape) (κ s M : ℝ) (hκ : 0 ≤ κ)
    (hs : 0 ≤ s) (f : Pt → ℂ)
    (hweighted : Summable (fun z : Pt => jetKernelOneStepLineWeight κ (s / 2) z * ‖f z‖))
    (hmass : ∑' z : Pt, jetKernelOneStepLineWeight κ (s / 2) z * ‖f z‖ ≤ M)
    (q : Pt) (hq : momentumNorm (rgIntegerDisplacement q) ≤ vacuumTreeSystole T / 4) :
    Summable (fun γ : {γ : Γ[T] // γ ≠ 0} => ‖f (q + γ.val)‖) ∧
      ∑' γ : {γ : Γ[T] // γ ≠ 0}, ‖f (q + γ.val)‖ ≤
        M * Real.exp (-κ * Real.sqrt ((s / 2) *
          (3 * vacuumTreeSystole T / (4 * Real.sqrt 2)))) := by
  let E := {γ : Γ[T] // γ ≠ 0}
  let S : Set Pt := Set.range (fun γ : E => q + γ.val)
  let φ (γ : E) : S := ⟨q + γ.val, ⟨γ, rfl⟩⟩
  have hφinj : Function.Injective φ := by
    intro γ₁ γ₂ h
    have hv : q + (γ₁.val : Pt) = q + (γ₂.val : Pt) := congrArg Subtype.val h
    have hp : (γ₁.val : Pt) = (γ₂.val : Pt) := add_left_cancel hv
    apply Subtype.ext
    apply Subtype.ext
    exact hp
  have hφsurj : Function.Surjective φ := by
    intro z
    rcases z.property with ⟨γ, hγ⟩
    refine ⟨γ, ?_⟩
    apply Subtype.ext
    exact hγ
  let e : E ≃ S := Equiv.ofBijective φ ⟨hφinj, hφsurj⟩
  have hperiod (γ : E) : vacuumTreeSystole T ≤
      momentumNorm (rgIntegerDisplacement γ.val.val) := by
    let p := (torusFirstStep_periodModeEquiv T).symm γ.val
    have hp : p ≠ 0 := by
      intro hp
      apply γ.property
      rw [← (torusFirstStep_periodModeEquiv T).apply_symm_apply γ.val,
        ← show p = (torusFirstStep_periodModeEquiv T).symm γ.val from rfl, hp, map_zero]
    have hlen := (vacuumTreeSystole_spec T).2 p hp
    have hcoord : γ.val.val = torusFirstStepModeCoordinates p.val :=
      (congrArg Subtype.val ((torusFirstStep_periodModeEquiv T).apply_symm_apply γ.val)).symm
    rw [hcoord]
    simpa [torusFirstStepModeCoordinates, momentumNorm, rgIntegerDisplacement] using hlen
  have hlarge (z : S) : 3 * vacuumTreeSystole T / 4 ≤
      momentumNorm (rgIntegerDisplacement z.val) := by
    rcases z.property with ⟨γ, hγ⟩
    have hγ' : q + γ.val.val = z.val := hγ
    have hsum : rgIntegerDisplacement γ.val.val =
        rgIntegerDisplacement (q + γ.val.val) + -rgIntegerDisplacement q := by
      simp only [rgIntegerDisplacement_add']
      abel
    have htri := uvMomentumNorm_add_le
      (rgIntegerDisplacement (q + γ.val.val)) (-rgIntegerDisplacement q)
    rw [uvMomentumNorm_neg] at htri
    rw [← hsum] at htri
    have := hperiod ⟨γ.val, γ.property⟩
    rw [← hγ']
    linarith
  have hlarge' (z : S) :
      3 * vacuumTreeSystole T / (4 * Real.sqrt 2) ≤ ‖rgIntegerDisplacement z.val‖ := by
    have hnorm := momentumNorm_le_sqrt_two_mul_norm (rgIntegerDisplacement z.val)
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    rw [show 3 * vacuumTreeSystole T / (4 * Real.sqrt 2) =
      (3 * vacuumTreeSystole T / 4) / Real.sqrt 2 by ring]
    have hcomp := (hlarge z).trans hnorm
    exact (div_le_iff₀ hs2).2 (by simpa [mul_comm] using hcomp)
  have hsystole : 0 < vacuumTreeSystole T := uvVacuumTreeSystole_pos T
  have htail := uvKernelWeighted_distanceTail_le κ s
    (3 * vacuumTreeSystole T / (4 * Real.sqrt 2)) M
    hκ hs f hweighted hmass S (fun z hz => hlarge' ⟨z, hz⟩)
  have heval (γ : E) : (e γ).val = q + γ.val := rfl
  refine ⟨?_, ?_⟩
  · have hsummable := e.summable_iff.mpr htail.1
    exact hsummable.congr (fun γ => by
      change ‖f (e γ).val‖ = ‖f (q + γ.val)‖
      rw [heval])
  · have he := e.tsum_eq (fun z : S => ‖f z.val‖)
    calc
      ∑' γ : E, ‖f (q + γ.val)‖ = ∑' γ : E, ‖f (e γ).val‖ :=
        tsum_congr (fun γ => by
          rw [heval])
      _ = ∑' z : S, ‖f z.val‖ := he
      _ ≤ M * Real.exp (-κ * Real.sqrt ((s / 2) *
        (3 * vacuumTreeSystole T / (4 * Real.sqrt 2)))) := htail.2

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

