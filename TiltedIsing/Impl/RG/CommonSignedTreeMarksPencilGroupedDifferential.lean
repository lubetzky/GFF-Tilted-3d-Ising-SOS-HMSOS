-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksFrechetEnvelope

import Mathlib.Tactic

/-! # Regrouping a normal series of primitive differentials -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped BigOperators

/-- Grouping signed occurrences by their canonical datum commutes with the
Fréchet differential. The ordinary bound on finite sums on the ball also
bounds every fibre, including the original multiplicities of each child
tuple. Thus summability of a separate differentiated series is derived
from the same ball bound. -/
theorem hasFDerivAt_grouped_tsum_of_finset_ball_mass
    {A : Type*} {I : A → Type*} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f : (a : A) → I a → E → F) (R M : ℝ) (hR : 0 < R)
    (hf : ∀ a i, DifferentiableOn ℂ (f a i) (ball 0 R))
    (hM : ∀ (s : Finset (Sigma I)) x, x ∈ ball 0 R →
      ∑ i ∈ s, ‖f i.1 i.2 x‖ ≤ M) :
    ∃ (D : E →L[ℂ] F) (L : A → E →L[ℂ] F),
      HasFDerivAt (fun x => ∑' i : Sigma I, f i.1 i.2 x) D 0 ∧
      (∀ a, HasFDerivAt (fun x => ∑' i, f a i x) (L a) 0) ∧
      (∀ v, HasSum (fun a => L a v) (D v) ∧ Summable (fun a => ‖L a v‖)) := by
  obtain ⟨D, hD, hDa, _⟩ := hasFDerivAt_tsum_of_finset_ball_mass
    (fun i : Sigma I => f i.1 i.2) R M hR (fun i => hf i.1 i.2) hM
  have hL (a : A) :
      ∃ L : E →L[ℂ] F, HasFDerivAt (fun x => ∑' i, f a i x) L 0 ∧
        ∀ v, HasSum (fun i => fderiv ℂ (f a i) 0 v) (L v) := by
    let e : I a ↪ Sigma I := ⟨Sigma.mk a, fun _ _ h =>
      eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
    obtain ⟨L, hD, hDa, _⟩ := hasFDerivAt_tsum_of_finset_ball_mass
      (f a) R M hR (hf a) (fun s x hx => by
        have h := hM (s.map e) x hx
        rw [Finset.sum_map] at h
        exact h)
    exact ⟨L, hD, fun v => (hDa v).2⟩
  choose L hL hLa using hL
  refine ⟨D, L, hD, hL, ?_⟩
  intro v
  let G (i : Sigma I) := fderiv ℂ (f i.1 i.2) 0 v
  have hG : Summable (fun i => ‖G i‖) := (hDa v).1
  have hv (a : A) : (∑' i, G ⟨a, i⟩) = L a v := (hLa a v).tsum_eq
  have hsum : HasSum (fun a => ∑' i, G ⟨a, i⟩) (D v) := by
    have h := hG.of_norm.sigma.hasSum
    rw [← hG.of_norm.tsum_sigma, (hDa v).2.tsum_eq] at h
    exact h
  refine ⟨by simpa only [hv] using hsum, ?_⟩
  apply hG.sigma.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro a
  rw [← hv a]
  exact norm_tsum_le_tsum_norm (hG.sigma_factor a)

end TiltedIsing.Impl.RG.Packet3
