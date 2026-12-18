-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondTopResponse
import all TiltedIsing.Impl.Reference.GMT17PrintedTopProbeDensity
import all TiltedIsing.Impl.Reference.GMT17PrintedTopNativeReadouts
import all TiltedIsing.Impl.Reference.GMT17PrintedTopPlacedGerms
import Mathlib.Tactic

/-! # Summing rooted responses of the top fast children -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- Combine the printed top tree and placement sums into one ordered
retained-word sum. A first-moment bound on the response suffices. -/
theorem topFastChild_response_hasSum_canonical {a : ℝ} {d : ℕ}
    (h : Summable (fun i : Σ s, RootedTopWord d × PlaneWickDatum (s + 1) d =>
      ‖planeTopWeightedWickDatum a Subtype.val rootedTopWeight i.1 i.2‖))
    (F : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ)
    (hF : ∀ W (σ : Equiv.Perm (Fin (2 * (d + 1)))), F (W ∘ σ) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * F W)
    (hTranslate : ∀ (w : Fin (2 * (d + 1)) → Leg) (x : Position),
      (∏ i, fermiPhase (w i).2 x) *
        F (fun i => planeFieldAt ((w i).1 + x, (w i).2)) =
          F (fun i => planeFieldAt (w i)))
    (M : ℝ) (hM : 0 ≤ M)
    (hBound : ∀ w : RootedTopWord d,
      ‖F (fun i => planeFieldAt (w.val i))‖ ≤ M * ‖rootedTopWeight w‖) :
    HasSum (fun τ : ShellTree 0 => ∑' p : τ.Positions 0,
      (topFastChildWords a τ.2 p).response d F)
      (∑' u : TopCanonicalPlacement d, F (fun i =>
        planeFieldAt ((topContourPlacementDatum u.1.2 u.2).1.val i)) * topPlacedCoefficient a u) := by
  classical
  let endpointCount : Countable BareEndpoint := bareEndpoint_countable
  let treeCount : Countable (ShellTree 0) :=
    show Countable (Σ s : ℕ, Fin (s + 1) → BareEndpoint) from inferInstance
  let G (w : RootedTopWord d) := F (fun i => planeFieldAt (w.val i))
  let V (u : TopCanonicalPlacement d) := (topContourPlacementDatum u.1.2 u.2).1
  let f (u : TopCanonicalPlacement d) := G (V u) * topPlacedCoefficient a u
  have hf : Summable f := by
    refine ((topPlacedCoefficient_weighted_norm_summable h).mul_left M).of_norm_bounded ?_
    intro u
    rw [show ‖f u‖ = ‖G (V u)‖ * ‖topPlacedCoefficient a u‖ from norm_mul _ _, norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hBound (V u)) (norm_nonneg _)
  let E := topCanonicalPlacementEquiv d
  let g := f ∘ E.symm
  have hg : Summable g := hf.comp_injective E.symm.injective
  have hs := ((E.symm.hasSum_iff.mpr hf.hasSum).sigma fun i => (hg.sigma_factor i).hasSum)
  have hterm (τ : ShellTree 0) (p : τ.Positions 0) :
      (topFastChildWords a τ.2 p).response d F =
        ∑' c : topPlacementChoices (d := d) ⟨τ, topPlacementEquiv τ.2 p⟩,
          g ⟨⟨τ, topPlacementEquiv τ.2 p⟩, c⟩ := by
    rcases τ with ⟨k, endpoints⟩
    rw [tsum_fintype, Fintype.sum_prod_type, topFastChild_response_eq_rooted a endpoints p F hF hTranslate]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => mul_comm _ _
  exact (hs.sigma fun τ => (hs.summable.sigma_factor τ).hasSum).congr_fun fun τ => by
    rcases τ with ⟨k, endpoints⟩
    let τ : ShellTree 0 := ⟨k, endpoints⟩
    calc
      _ = ∑' p : τ.Positions 0, ∑' c : topPlacementChoices (d := d)
          ⟨τ, topPlacementEquiv τ.2 p⟩, g ⟨⟨τ, topPlacementEquiv τ.2 p⟩, c⟩ :=
        tsum_congr (hterm τ)
      _ = _ := (topPlacementEquiv endpoints).tsum_eq
        (fun t => ∑' c : topPlacementChoices (d := d) ⟨τ, t⟩, g ⟨⟨τ, t⟩, c⟩)

/-- The full top fast series can be evaluated by an alternating response
with at most one spatial moment at its retained anchor. The left side is
grouped by printed trees and then by their endpoint placements. The right
side sums the point coefficients at the same anchor. -/
theorem topFastChild_response_hasSum_of_rootedMass {a : ℝ} {d : ℕ}
    (h : Summable (fun i : Σ s, RootedTopWord d × PlaneWickDatum (s + 1) d =>
      ‖planeTopWeightedWickDatum a Subtype.val rootedTopWeight i.1 i.2‖))
    (F : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ)
    (hF : ∀ W (σ : Equiv.Perm (Fin (2 * (d + 1)))), F (W ∘ σ) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * F W)
    (hTranslate : ∀ (w : Fin (2 * (d + 1)) → Leg) (x : Position),
      (∏ i, fermiPhase (w i).2 x) *
        F (fun i => planeFieldAt ((w i).1 + x, (w i).2)) =
          F (fun i => planeFieldAt (w i)))
    (M : ℝ) (hM : 0 ≤ M)
    (hBound : ∀ w : RootedTopWord d,
      ‖F (fun i => planeFieldAt (w.val i))‖ ≤ M * ‖rootedTopWeight w‖) :
    HasSum (fun τ : ShellTree 0 => ∑' p : τ.Positions 0,
      (topFastChildWords a τ.2 p).response d F)
      (∑' w : RootedTopWord d, F (fun i => planeFieldAt (w.val i)) *
        (∏ i, fermiPhase (w.val i).2 (w.val i).1) * planeFastContribution 0 (planeBare a) d w.val) := by
  classical
  let G (w : RootedTopWord d) := F (fun i => planeFieldAt (w.val i))
  let V (u : TopCanonicalPlacement d) := (topContourPlacementDatum u.1.2 u.2).1
  let f (u : TopCanonicalPlacement d) := G (V u) * topPlacedCoefficient a u
  have ht : (∑' u, f u) =
      ∑' w : RootedTopWord d, G w * (∏ i, fermiPhase (w.val i).2 (w.val i).1) *
        planeFastContribution 0 (planeBare a) d w.val := by
    rcases eq_or_lt_of_le hM with hzero | hpos
    · have hz (w : RootedTopWord d) : G w = 0 := by
        have hb := hBound w
        rw [← hzero, zero_mul, norm_le_zero_iff] at hb
        exact hb
      simp only [f, hz, zero_mul, tsum_zero]
    · let W (w : RootedTopWord d) := (M : ℂ)⁻¹ * G w
      have hW (w : RootedTopWord d) : ‖W w‖ ≤ ‖rootedTopWeight w‖ := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM, inv_mul_le_iff₀ hpos]
        exact hBound w
      have H := congrArg ((M : ℂ) * ·) (topPlacedCoefficient_tsum_eq_native h W hW)
      have hw (w : RootedTopWord d) : (M : ℂ) * W w = G w := by
        unfold W
        rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne'), one_mul]
      simpa only [← tsum_mul_left, ← mul_assoc, mul_right_comm (M : ℂ), mul_assoc (M : ℂ), hw, f, V]
        using H
  rw [← ht]
  exact topFastChild_response_hasSum_canonical h F hF hTranslate M hM hBound

end TiltedIsing.Impl.Reference.GMT17Printed
