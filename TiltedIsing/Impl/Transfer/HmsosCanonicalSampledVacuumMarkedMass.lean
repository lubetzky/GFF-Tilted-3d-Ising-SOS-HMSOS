-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedPlanarWord
public import TiltedIsing.Impl.RG.JetKernelOneStepColorInputMass
import Mathlib.Tactic

/-! # The absolute marked input mass in the complete vacuum orders -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- The sum over marked input colours, origins and relative positions is
exactly the incoming finite engineering norm. The choice of pivot gives
one coordinate presentation of each absolute word, including repeated
positions (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_vacuumMarkedMass_sum_colours
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    {d : ℕ} (k : Fin d) (κ ρ s : ℝ) (hρ : 0 ≤ ρ) (hs : 0 ≤ s)
    (K : HmsosSampledShellAbsoluteWord Γ d → ℂ)
    (pivot : Fin (2 * (k.val + 1))) :
    let m := 2 * (k.val + 1)
    let Word := Fin m → JetLeg × Q[Γ]
    let Relative := {y : Word // (y pivot).2 = 0}
    let translate (y : Word) (t : Q[Γ]) : Word := fun j => ((y j).1, (y j).2 + t)
    let profile (b : Fin m → Bool) (y : Relative) (t : Q[Γ]) :=
      let x := translate y.val t
      finiteVolumeJetBBFPositionWeight Γ κ s (fun i => (y.val i).2) *
        ‖if jetKernelOneStepWordColorMask b (fun i => (x i).1) then
            (hmsosSampledFiniteMixedWeight Γ s ρ ⟨k, x⟩ : ℂ) * K ⟨k, x⟩ else 0‖
    (∑ b, ∑ y, ∑ t, profile b y t) =
      ∑ x : Word, hmsosSampledFiniteMixed_spatialWeight Γ κ ρ s ⟨k, x⟩ * ‖K ⟨k, x⟩‖ := by
  classical
  intro m Word Relative translate profile
  let e : Relative × Q[Γ] ≃ Word :=
    { toFun := fun p => translate p.1.val p.2
      invFun := fun x => (⟨fun j => ((x j).1, (x j).2 - (x pivot).2), sub_self _⟩, (x pivot).2)
      left_inv := by
        rintro ⟨y,t⟩
        have hy := y.property
        change (⟨fun j => ((y.val j).1, ((y.val j).2 + t) - ((y.val pivot).2 + t)), _⟩,
          (y.val pivot).2 + t) = (y,t)
        apply Prod.ext
        · apply Subtype.ext
          funext j
          change ((y.val j).1, (y.val j).2 + t - ((y.val pivot).2 + t)) = y.val j
          exact Prod.ext rfl (by rw [add_sub_add_right_eq_sub, hy, sub_zero])
        · change (y.val pivot).2 + t = t
          rw [hy, zero_add]
      right_inv := fun x => funext fun j => Prod.ext rfl (sub_add_cancel _ _) }
  let full (x : Word) :=
    hmsosSampledFiniteMixed_spatialWeight Γ κ ρ s ⟨k, x⟩ * ‖K ⟨k, x⟩‖
  have hsum (y : Relative) (t : Q[Γ]) : (∑ b, profile b y t) = full (e (y,t)) := by
    let x := translate y.val t
    let b : Fin m → Bool := fun i => decide ((x i).1.1.val % 2 = 0)
    have hb : jetKernelOneStepWordColorMask b (fun i => (x i).1) := by
      intro i
      simp [b]
    have hneq (c : Fin m → Bool) (hc : c ≠ b) :
        ¬ jetKernelOneStepWordColorMask c (fun i => (x i).1) :=
      fun h => hc ((jetKernelOneStepWordColorMask_iff c (fun i => (x i).1)).mp h).symm
    rw [Finset.sum_eq_single b]
    · change profile b y t = full x
      dsimp only [profile]
      rw [ite_eq_left hb, norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (hmsosSampledFiniteMixedWeight_nonneg Γ hs hρ _)]
      unfold full hmsosSampledFiniteMixed_spatialWeight
      rw [finiteVolumeJetBBFPositionWeight_translate, mul_assoc]
    · intro c _ hc
      have hn : ¬ jetKernelOneStepWordColorMask c (fun i => (translate y.val t i).1) := hneq c hc
      dsimp only [profile]
      rw [ite_eq_right hn, norm_zero, mul_zero]
    · simp
  change (∑ b, ∑ y, ∑ t, profile b y t) = ∑ x, full x
  calc
    _ = ∑ y, ∑ t, ∑ b, profile b y t := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_comm]
    _ = ∑ y, ∑ t, full (e (y,t)) := by simp only [hsum]
    _ = ∑ p : Relative × Q[Γ], full (e p) :=
      (Fintype.sum_prod_type (fun p : Relative × Q[Γ] => full (e p))).symm
    _ = _ := e.sum_comp full

end TiltedIsing.Impl.Transfer
