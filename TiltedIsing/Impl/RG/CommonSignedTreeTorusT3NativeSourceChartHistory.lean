-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceSourcedColorSum
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeWindingPropagation
import Mathlib.Tactic

/-! # Sourced chart integration and carry

The connected chart terms retain the absolute field positions of each
source word. The linear term is included in the order-one chart. A bulk
localization correction, when present, is transported at the same
half-scale weight and subtracted once.
-/

public section

open Classical
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The connected chart at one positive insertion order and finite
incoming degree cutoff. Each slot can be bulk or sourced. -/
@[expose] noncomputable def sourcedBBFGridOrderChart
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (degreeCap : ℕ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) {m : ℕ} (e : Fin m → Q[Γ])
    (κ ρ s cg : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    {r : ℕ} (c : Fin (r + 1) → SourcedBBFChild Γ) : SourcedJetChart Γ :=
  ∑ f : Fin (r + 1) → Fin degreeCap,
    sourcedBBFColorChartSum Γ τ e κ ρ s cg hρ hs ζ g (fun i => (f i).val) c

/-- One chart step with a finite connected expansion and a common
localization correction in incoming chart units. -/
@[expose] noncomputable def sourcedBBFGridChartStep
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (degreeCap arityCap : ℕ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) {m : ℕ} (e : Fin m → Q[Γ])
    (κ ρ s cg : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (c : (r : Fin arityCap) → Fin (r.val + 1) → SourcedBBFChild Γ)
    (localization : SourcedJetChart Γ) : SourcedJetChart Γ :=
  (∑ r : Fin arityCap, sourcedBBFGridOrderChart Γ degreeCap τ e κ ρ s cg hρ hs ζ g (c r)) -
    sourcedJetHalfCarry Γ e 2 κ ρ s hκ hρ hs localization

/-- With common bulk jets the two carry terms cancel exactly. -/
theorem sourcedBBFGridChartStep_sub
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (degreeCap arityCap : ℕ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) {m : ℕ} (e : Fin m → Q[Γ])
    (κ ρ s cg : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    (g J : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (c d : (r : Fin arityCap) → Fin (r.val + 1) → SourcedBBFChild Γ)
    (localization : SourcedJetChart Γ) :
    sourcedBBFGridChartStep Γ degreeCap arityCap τ e κ ρ s cg hκ hρ hs ζ g c localization -
      sourcedBBFGridChartStep Γ degreeCap arityCap τ e κ ρ s cg hκ hρ hs ζ J d localization =
      ∑ r : Fin arityCap,
        (sourcedBBFGridOrderChart Γ degreeCap τ e κ ρ s cg hρ hs ζ g (c r) -
          sourcedBBFGridOrderChart Γ degreeCap τ e κ ρ s cg hρ hs ζ J (d r)) := by
  unfold sourcedBBFGridChartStep
  rw [sub_sub_sub_cancel_right, Finset.sum_sub_distrib]

/-- Transport of an incoming difference at dimension two has cost at
most two, with the same coordinates and source positions. -/
theorem sourcedJetHalfCarry_sub_norm_le
    (Γ : AddSubgroup (ℤ × ℤ)) {m : ℕ} (e : Fin m → Q[Γ])
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (u v : SourcedJetChart Γ) :
    let C := sourcedJetHalfCarry Γ e 2 κ ρ s hκ hρ hs
    ‖C u - C v‖ ≤ 2 * ‖u - v‖ := by
  intro C
  rw [← C.map_sub]
  refine (C.le_opNorm (u - v)).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have he : (2 : ℝ) - 1 = 1 := by norm_num
  simpa only [C, he, Real.rpow_one] using sourcedJetHalfCarry_norm_le Γ e 2 κ ρ s hκ hρ hs

/-- Sum the first-change chart estimates across a dyadic prefix. The
rate and constant are independent of the stopping scale and of the two
incoming chart histories. -/
theorem sourcedChartHistory_finiteSize_le_of_step (lo b c c' : ℝ)
    (hlo : 0 < lo) (hc' : 0 < c') (hcc' : c' < c) :
    ∃ C : ℝ, ∀ (Γ : AddSubgroup (ℤ × ℤ)) (D : InfraredShellData)
      (N B : ℝ), 0 ≤ B → ∀ (u v : ℕ → SourcedJetChart Γ),
      ‖u 0 - v 0‖ ≤ B * Real.exp (-c * Real.sqrt (N * infraredScale D 0)) →
      (∀ j, ‖u (j + 1) - v (j + 1)‖ ≤ Real.exp (b * Real.log 2) * ‖u j - v j‖ +
        B * Real.exp (-c * Real.sqrt (N * infraredScale D (j + 1)))) →
      ∀ j, lo ≤ N * infraredScale D j →
      ‖u j - v j‖ ≤ B * C * Real.exp (-c' * Real.sqrt (N * infraredScale D j)) := by
  obtain ⟨C, hC⟩ := finiteVolumeWinding_history_le_of_step lo b c c' hlo hc' hcc'
  refine ⟨C, ?_⟩
  intro Γ D N B hB u v hzero hstep
  refine hC (fun j => N * infraredScale D j) (fun j => ‖u j - v j‖)
    B hB (fun j => ?_) hzero hstep
  rw [infraredScale_succ, Real.exp_log (by norm_num : 0 < (2 : ℝ))]
  ring

end TiltedIsing.Impl.RG
