-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondReadout
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

/-! # Conserving jets of the second-shell nontrivial tree sum -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Set Metric MeasureTheory
open scoped BigOperators

private theorem integrable_conservingTest_of_continuousOn {j n : ℕ}
    (q : Probe j (n + 1)) {F : FreeMomenta n → ℂ} {r : ℝ} (hr : 0 < r)
    (hF : ContinuousOn F (ball 0 r)) (hq : ∀ i, tsupport (q.packet i).density ⊆ ball 0 r) :
    Integrable (fun p => F p * conservingWeight q p) := by
  let K : Set (FreeMomenta n) := univ.pi fun i => tsupport (q.packet i.succ).density
  have hK : IsCompact K := isCompact_univ_pi fun i => (q.packet i.succ).hasCompactSupport
  have hk : K ⊆ ball 0 r := by
    intro p hp
    have hcoord (i : Fin n) := hq i.succ (hp i (mem_univ i))
    rw [mem_ball, dist_zero_right]
    exact (pi_norm_lt_iff hr).mpr (fun i => by simpa [mem_ball, dist_zero_right] using hcoord i)
  have hweight : Continuous (conservingWeight q) :=
    continuous_finsetProd _ fun i _ => (q.packet i).smooth.continuous.comp
      (continuous_conservingMomenta i)
  apply IntegrableOn.integrable_of_forall_notMem_eq_zero
    (ContinuousOn.integrableOn_compact hK ((hF.mono hk).mul hweight.continuousOn))
  intro p hp
  obtain ⟨i, hi⟩ : ∃ i : Fin n, p i ∉ tsupport (q.packet i.succ).density := by
    by_contra! he
    exact hp (fun i _ => he i)
  have hz : (q.packet i.succ).density (p i) = 0 := by
    by_contra h
    exact hi (subset_tsupport _ h)
  simp only [Pi.mul_apply, conservingWeight]
  rw [Finset.prod_eq_zero (Finset.mem_univ i.succ) (by simpa [conservingMomenta] using hz), mul_zero]

/-- The difference of two tested actions has the difference of their
conserving germs, with a ball common to the two actions. -/
theorem HasConservingGerm.sub {j n : ℕ} {U V : Probe j (n + 1) → ℂ} {c}
    {F G : FreeMomenta n → ℂ} (hu : HasConservingGerm U c F) (hv : HasConservingGerm V c G) :
    HasConservingGerm (fun q => U q - V q) c (fun p => F p - G p) := by
  obtain ⟨r, hr, hF, hU⟩ := hu
  obtain ⟨s, hs, hG, hV⟩ := hv
  have hFr := hF.mono (ball_subset_ball (min_le_left r s))
  have hGs := hG.mono (ball_subset_ball (min_le_right r s))
  refine ⟨min r s, lt_min hr hs, hFr.sub hGs, fun q hq hp => ?_⟩
  change U q - V q = _
  rw [hU q hq (fun i => (hp i).trans (ball_subset_ball (min_le_left r s))),
    hV q hq (fun i => (hp i).trans (ball_subset_ball (min_le_right r s)))]
  simp only [conservingPairing, sub_mul]
  rw [integral_sub (integrable_conservingTest_of_continuousOn q (lt_min hr hs) hFr hp)
    (integrable_conservingTest_of_continuousOn q (lt_min hr hs) hGs hp), mul_sub]

/-- Ordered quartic and diagonal kinetic jets both subtract on the
conserving slow fields of (6.17) and (6.33), pp. 49–51. -/
theorem Jets.sub {j : ℕ} {U V : Action j} {ell z ell' z' : ℝ}
    (hu : Jets j U ell z) (hv : Jets j V ell' z') :
    Jets j (fun d q => U d q - V d q) (ell - ell') (z - z') := by
  obtain ⟨F, G, hF, hG, hval, hz⟩ := hu
  obtain ⟨F', G', hF', hG', hval', hz'⟩ := hv
  refine ⟨fun p => F p - F' p, fun p => G p - G' p,
    hF.sub hF', hG.sub hG', ?_, ?_⟩
  · change F 0 - F' 0 = _
    rw [hval, hval', Complex.ofReal_sub]
  · have hf : (fun t => (2 : ℂ)⁻¹ * (G (horizontal t) - G' (horizontal t))) =
        (fun t => (2 : ℂ)⁻¹ * G (horizontal t)) - (fun t => (2 : ℂ)⁻¹ * G' (horizontal t)) := by
      funext t
      exact mul_sub _ _ _
    rw [hf, Complex.ofReal_sub, mul_sub]
    exact hz.sub hz'

/-- The nontrivial second-shell trees carry the quartic jet with the
incoming local quartic subtracted. The kinetic jet is the complete
kinetic readout, since the local carry in (6.47), p. 53, has four legs. -/
theorem Jets.sub_localQuartic {j : ℕ} {U : Action j} {ell z : ℝ}
    (h : Jets j U ell z) (w : ℝ) :
    Jets j (fun d q => U d q - localQuartic j w d q) (ell - w) z := by
  simpa only [sub_zero] using h.sub (localQuartic_jets j w)

end TiltedIsing.Impl.Reference.GMT17Printed
