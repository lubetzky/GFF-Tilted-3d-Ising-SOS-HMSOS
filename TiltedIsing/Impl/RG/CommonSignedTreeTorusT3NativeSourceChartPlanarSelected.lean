-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarLift
import Mathlib.Tactic

/-! # The phased planar colour contraction at a receiving word -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped BigOperators

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Once the unit factors are removed from the selected lifted contraction,
taking the alternating projection recovers the phased raw colour contraction
on the complete retained-image fibre. -/
theorem JetKernelOneStepColorDatum.periodizedSourcedSelected_alternating_eq_raw_of_summable
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (D : AdaptedInfraredCutoffData) (Γ : AddSubgroup (ℤ × ℤ))
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (ρ s cg : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hcg : 0 < cg)
    (V : Fin (r + 1) → SourceRGRawKernel)
    (a : Fin d.external → JetLeg) (x : Fin d.external → Q[Γ]) :
    let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let G := finiteVolumeBBFLiftedUnitPairing D τ g s cg
    let K i := d.liftedSourcedInput (fun n => V i (n + 2)) χ ρ s i
    let C (b : Fin d.external → JetLeg) :=
      ((ρ ^ (d.pairs + d.pairs + d.external) *
        (Real.sqrt s) ^ (d.pairs + d.pairs + d.external) : ℝ) : ℂ) *
        (((cg * s : ℝ) : ℂ)⁻¹) ^ d.pairs * (s : ℂ) ^ jetWordOrder b
    let R := jetKernelOneStepNormalizedContraction (q := d.pairs) (n := d.external) d.family (sourceRGShellPairing D g).value
      (sourceRGRawMaskedInput d.family d.mask V)
    (∀ π : Equiv.Perm (Fin d.external), Summable
      (fun y : Transfer.HmsosSampledShellPositionLifts Γ (x ∘ π) =>
        (∏ j, χ ((a ∘ π) j) (y.val j)) * R (a ∘ π) y.val)) →
    jetKernelOneStepAlternating (fun b z => (C b)⁻¹ *
      ∑' y : Transfer.HmsosSampledShellPositionLifts Γ z,
        jetKernelOneStepNormalizedContraction (q := d.pairs) (n := d.external) d.family G K b y.val) a x =
      ∑' y : Transfer.HmsosSampledShellPositionLifts Γ x,
        (∏ j, χ (a j) (y.val j)) *
          sourceRGRawColorContraction (sourceRGShellPairing D g) (r + 1) d V
            d.external a y.val := by
  intro χ G K C R h
  have hC (b : Fin d.external → JetLeg) : C b ≠ 0 := by
    have h₁ : 0 < ρ ^ (d.pairs + d.pairs + d.external) *
        (Real.sqrt s) ^ (d.pairs + d.pairs + d.external) := by positivity
    have h₂ := mul_pos hcg hs
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr h₁.ne')
      (pow_ne_zero _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr h₂.ne'))))
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs.ne'))
  have ht (b : Fin d.external → JetLeg) (z : Fin d.external → Q[Γ]) :
      (C b)⁻¹ * (∑' y : Transfer.HmsosSampledShellPositionLifts Γ z,
        jetKernelOneStepNormalizedContraction (q := d.pairs) (n := d.external) d.family G K b y.val) =
      ∑' y : Transfer.HmsosSampledShellPositionLifts Γ z,
        (∏ j, χ (b j) (y.val j)) * R b y.val := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro y
    have he : jetKernelOneStepNormalizedContraction (q := d.pairs) (n := d.external) d.family G K b y.val =
        C b * ((∏ j, χ (b j) (y.val j)) * R b y.val) := by
      calc
        _ = (C b * (∏ j, χ (b j) (y.val j))) * R b y.val :=
          d.liftedSourcedContraction_eq_raw (p := D.shell.p) V D τ g ρ s cg hs b y.val
        _ = _ := mul_assoc _ _ _
    rw [he, ← mul_assoc, inv_mul_cancel₀ (hC b), one_mul]
  have hRow : sourceRGRawColorContraction (sourceRGShellPairing D g) (r + 1) d V
      d.external a = jetKernelOneStepAlternating R a := by
    funext y
    change (if h : d.external = d.external then _ else 0) = _
    rw [dite_eq_left rfl]
    rfl
  simp only [ht, hRow]
  refine (sourcedLift_tsum_alternating_of_summable Γ
    (fun b z => (∏ j, χ (b j) (z j)) * R b z) a x h).trans ?_
  exact tsum_congr fun y => sourcedLift_alternating_phase (fun l z => χ l z) R a y.val

end TiltedIsing.Impl.RG
