-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFInputMass
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFDatum
import Mathlib.Tactic

/-! # Complete quotient inputs in unit BBF coordinates -/

@[expose] public section
open Classical
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Reconstruct a translation invariant site input in unit BBF
coordinates. These coordinates absorb the engineering and derivative
powers on the input slots. The spatial weight is removed for the
contraction and restored exactly in its anchored input budget. -/
noncomputable def finiteVolumeBBFRescaledInput
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (κ s : ℝ) (u : FiniteVolumeJetChart Γ) (n : ℕ) (b : Fin (n + 2) → Bool)
    (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Q[Γ]) : ℂ :=
  let y := fun j => x j.succ - x 0
  if jetKernelOneStepWordColorMask b α then
    ((s ^ 2 * (n + 2).factorial / finiteVolumeJetBBFPositionWeight Γ κ s
      (Fin.cons 0 y) : ℝ) : ℂ) * u ⟨n, α, y⟩ *
      ∏ j, finiteVolumeBBFLegGauge Γ τ (α j.succ).1 (y j)
  else 0

theorem finiteVolumeBBFRescaledInput_translate
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (κ s : ℝ) (u : FiniteVolumeJetChart Γ) (n : ℕ) (b : Fin (n + 2) → Bool)
    (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Q[Γ]) (t : Q[Γ]) :
    finiteVolumeBBFRescaledInput Γ τ κ s u n b α (fun i => x i + t) =
      finiteVolumeBBFRescaledInput Γ τ κ s u n b α x := by
  simp only [finiteVolumeBBFRescaledInput, add_sub_add_right_eq_sub]

/-- Re-anchoring at any original slot gives the same input mass.
The twisted phase has modulus one, and every coordinate appears once. -/
theorem finiteVolumeBBFRescaledInput_pinned_mass
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (hτ : ∀ w z, ‖τ w z‖ = 1) (κ s : ℝ) (hs : 0 < s)
    (u : FiniteVolumeJetChart Γ) (n : ℕ) (b : Fin (n + 2) → Bool)
    (pivot : Fin (n + 2)) :
    (∑' y : {y : Fin (n + 2) → JetLeg × Q[Γ] // (y pivot).2 = 0},
      ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (y.val j).2)) *
        ‖finiteVolumeBBFRescaledInput Γ τ κ s u n b
          (fun j => (y.val j).1) (fun j => (y.val j).2)‖) =
      (n + 2).factorial * finiteVolumeJetChartColorMass Γ u n b := by
  let A := Fin (n + 2) → JetLeg
  let X := Fin (n + 1) → Q[Γ]
  let Y := {y : Fin (n + 2) → JetLeg × Q[Γ] // (y pivot).2 = 0}
  let x₀ (x : X) : Fin (n + 2) → Q[Γ] := Fin.cons 0 x
  let equiv : A × X ≃ Y :=
    { toFun := fun p => ⟨fun j => (p.1 j, x₀ p.2 j - x₀ p.2 pivot), by simp⟩
      invFun := fun y => (fun j => (y.val j).1, fun j => (y.val j.succ).2 - (y.val 0).2)
      left_inv := by
        intro p
        apply Prod.ext
        · rfl
        · change (fun j => (x₀ p.2 j.succ - x₀ p.2 pivot) -
              (x₀ p.2 0 - x₀ p.2 pivot)) = p.2
          funext j
          simp [x₀]
      right_inv := by
        intro y
        apply Subtype.ext
        funext j
        apply Prod.ext
        · rfl
        · have he : x₀ (fun k => (y.val k.succ).2 - (y.val 0).2) =
              fun k => (y.val k).2 - (y.val 0).2 := by
            funext k
            refine Fin.cases ?_ (fun _ => rfl) k
            simp [x₀]
          change x₀ _ j - x₀ _ pivot = _
          rw [he, sub_sub_sub_cancel_right, y.property, sub_zero] }
  rw [← equiv.tsum_eq, tsum_fintype, Fintype.sum_prod_type, finiteVolumeJetChartColorMass,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  change ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s
    (fun j => x₀ x j - x₀ x pivot)) * ‖finiteVolumeBBFRescaledInput Γ τ κ s u n b α
      (fun j => x₀ x j - x₀ x pivot)‖ = _
  rw [show (fun j => x₀ x j - x₀ x pivot) = (fun j => x₀ x j + -x₀ x pivot) by
    simp only [sub_eq_add_neg],
    finiteVolumeJetBBFPositionWeight_translate, finiteVolumeBBFRescaledInput_translate]
  have hy : (fun j => x₀ x j.succ - x₀ x 0) = x := by simp [x₀]
  simp only [finiteVolumeBBFRescaledInput, hy]
  split_ifs
  · let W := finiteVolumeJetBBFPositionWeight Γ κ s (x₀ x)
    have hW : 0 < W := Real.exp_pos _
    simp only [norm_mul, norm_prod, finiteVolumeBBFLegGauge_norm Γ τ hτ,
      Finset.prod_const_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
    change (s ^ 2)⁻¹ * W * (|s ^ 2 * (n + 2).factorial / W| * ‖u ⟨n, α, x⟩‖) = _
    rw [abs_of_nonneg (by positivity)]
    field_simp
  · simp

end TiltedIsing.Impl.RG
