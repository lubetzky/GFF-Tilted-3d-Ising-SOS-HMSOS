-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarConvergence
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPhysicalColorChart
import Mathlib.Tactic

/-! # Decoding a single selected planar contraction -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped BigOperators

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Read the selected row at its own degree and remove its normalizing unit
factors. The only connected-order prefactors are the arity factorial and
the prescribed outgoing field division. -/
theorem sourcedBBFRescaledRowChart_decode_at_degree
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m r q k n : ℕ}
    (e : Fin m → Q[Γ]) (κ ρ s cg : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    (hn : k = n + 2) (R : (Fin k → JetLeg) → (Fin k → Q[Γ]) → ℂ)
    (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Q[Γ]) :
    let C := ((ρ ^ (2 * q + (n + 2)) * (Real.sqrt s) ^ (2 * q + (n + 2)) : ℝ) : ℂ) *
      (((cg * s : ℝ) : ℂ)⁻¹) ^ q * (s : ℂ) ^ jetWordOrder α
    sourcedJetChartDecode Γ e 2 κ ρ (s / 2)
      (sourcedBBFRescaledRowChart Γ e κ ρ s cg hρ hs ζ (r := r) (q := q) (by omega) R)
      n α x = (((r + 1).factorial : ℂ)⁻¹ * ζ⁻¹ ^ ((n + 2) / 2)) *
        (C⁻¹ * R (α ∘ Fin.cast hn) (x ∘ Fin.cast hn)) := by
  subst k
  intro C
  let row (a : Fin (n + 2) → JetLeg) (y : Fin (n + 2) → Q[Γ]) :=
    (((r + 1).factorial : ℂ)⁻¹ * ζ⁻¹ ^ ((n + 2) / 2)) *
      (((ρ ^ (2 * q + (n + 2)) * (Real.sqrt s) ^ (2 * q + (n + 2)) : ℝ) : ℂ) *
        (((cg * s : ℝ) : ℂ)⁻¹) ^ q * (s : ℂ) ^ jetWordOrder a)⁻¹ * R a y
  change sourcedJetChartDecode Γ e 2 κ ρ (s / 2)
    (sourcedJetChartOfDegree Γ e 2 κ ρ (s / 2) hρ (by positivity) n row) n α x = _
  simp only [sourcedJetChartOfDegree_decode, sourcedJetRowsOfDegree, dite_true,
    Fin.cast_refl, Function.comp_id, row, C, mul_assoc]

/-- A mixed allocation in the planar chart uses the same lifted rows as
the allocated raw kernel, with the bulk slots read from their full kernels. -/
theorem JetKernelOneStepColorDatum.mixedInput_eq_rawLift
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    {p : Fin 2 → ℝ × ℝ} (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (ρ s : ℝ)
    (V : Fin (r + 1) → JetKernel p) (S : Fin (r + 1) → SourceRGRawKernel)
    (m : Fin (r + 1) → ℕ) :
    let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let K i := if m i = 0 then (V i).value else S i
    (fun i => if m i = 0 then d.liftedInput V τ ρ s i else
      d.liftedSourcedInput (fun n => S i (n + 2)) χ ρ s i) =
      (fun i => d.liftedSourcedInput (fun n => K i (n + 2)) χ ρ s i) := by
  intro χ K
  funext i α x
  by_cases h : m i = 0
  · simpa only [K, ite_eq_left h] using d.liftedInput_eq_liftedSourcedInput V τ ρ s i α x
  · simp only [K, ite_eq_right h]

/-- The exterior projection is natural under transport of the arity. -/
theorem sourcedAlternating_cast {L X : Type*} {k n : ℕ} (h : k = n)
    (F : (Fin k → L) → (Fin k → X) → ℂ)
    (a : Fin n → L) (x : Fin n → X) :
    jetKernelOneStepAlternating (fun b y => F (b ∘ Fin.cast h) (y ∘ Fin.cast h)) a x =
      jetKernelOneStepAlternating F (a ∘ Fin.cast h) (x ∘ Fin.cast h) := by
  subst k
  rfl

/-- A field divisor or arity factorial is constant through the exterior
projection of the selected row. -/
theorem sourcedAlternating_mul {L X : Type*} {n : ℕ} (z : ℂ)
    (F : (Fin n → L) → (Fin n → X) → ℂ) (a : Fin n → L) (x : Fin n → X) :
    jetKernelOneStepAlternating (fun b y => z * F b y) a x =
      z * jetKernelOneStepAlternating F a x := by
  let c : ℂ := (n.factorial : ℂ)⁻¹
  let f (π : Equiv.Perm (Fin n)) := (π.sign : ℂ) * F (a ∘ π) (x ∘ π)
  change c * (∑ π : Equiv.Perm (Fin n), (π.sign : ℂ) * (z * F (a ∘ π) (x ∘ π))) =
    z * (c * ∑ π, f π)
  have h : (∑ π : Equiv.Perm (Fin n), (π.sign : ℂ) * (z * F (a ∘ π) (x ∘ π))) =
      ∑ π, z * f π :=
    Finset.sum_congr rfl (fun π _ => mul_left_comm (π.sign : ℂ) z (F (a ∘ π) (x ∘ π)))
  rw [h, ← Finset.mul_sum, mul_left_comm c]

end TiltedIsing.Impl.RG
