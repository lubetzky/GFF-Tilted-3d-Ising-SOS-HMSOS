-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneWickTerm
public import TiltedIsing.Impl.Reference.PlaneInputPhase
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! # The routed spectrum of a connected matching: continuity, boundedness, integrability

Step (b3) of the plane readout, piece 4.  Every plane line has the routed spectrum
`planeWickSpectrum`, a continuous compactly supported function of the Euclidean momentum.  The
product over the lines of the spectra evaluated at the routed momenta `G.routeMomenta a k` is an
integrable function of the independent loop momenta `k`: the loop spectra are integrable and
independent, the tree spectra are bounded. -/

public section

open Classical MeasureTheory
open scoped BigOperators ContDiff

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

section spectrum

variable (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)

theorem continuous_planeWickSpectrum (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2) (w : Bool) (dl el : List (Fin 2)) :
    Continuous (planeWickSpectrum D g j w dl el) := by
  unfold planeWickSpectrum
  exact continuous_const.mul
    ((contDiff_planeLineMult D g j hz w _ _).continuous.comp (planeSpectrumEquiv _).continuous)

theorem hasCompactSupport_planeWickSpectrum (w : Bool) (dl el : List (Fin 2)) :
    HasCompactSupport (planeWickSpectrum D g j w dl el) := by
  unfold planeWickSpectrum
  have h := (hasCompactSupport_planeLineMult D g j w
    (dl.count 0 + el.count 0) (dl.count 1 + el.count 1)).comp_homeomorph
    (planeSpectrumEquiv (packet7C3Parameters D)).toHomeomorph
  exact h.mul_left

theorem integrable_planeWickSpectrum (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2) (w : Bool) (dl el : List (Fin 2)) :
    Integrable (planeWickSpectrum D g j w dl el) (volume : Measure ReferenceSamplingPlane) :=
  (continuous_planeWickSpectrum D g j hz w dl el).integrable_of_hasCompactSupport
    (hasCompactSupport_planeWickSpectrum D g j w dl el)

theorem bounded_planeWickSpectrum (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2) (w : Bool) (dl el : List (Fin 2)) :
    ∃ C : ℝ, ∀ p, ‖planeWickSpectrum D g j w dl el p‖ ≤ C :=
  (continuous_planeWickSpectrum D g j hz w dl el).bounded_above_of_compact_support
    (hasCompactSupport_planeWickSpectrum D g j w dl el)

end spectrum

section routing

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

theorem continuous_routeMomenta (G : DiracConnectedIncidence V q) (a : V → ReferenceSamplingPlane)
    (e : Fin q) :
    Continuous (fun k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane =>
      G.routeMomenta a k e) := by
  unfold DiracConnectedIncidence.routeMomenta
  cases h : G.treeLoopEquiv.symm e with
  | inl v =>
    simp only [Function.comp_apply, h, Sum.elim_inl]
    fun_prop
  | inr l =>
    simp only [Function.comp_apply, h, Sum.elim_inr]
    fun_prop

/-- The product over the lines of a continuous bounded family of integrable-or-bounded functions of
the routed momenta is integrable in the loop momenta when every loop function is integrable and
every tree function is bounded. -/
theorem integrable_routed_prod (G : DiracConnectedIncidence V q)
    (a : V → ReferenceSamplingPlane) (F : Fin q → ReferenceSamplingPlane → ℂ)
    (hFc : ∀ e, Continuous (F e)) (hFb : ∀ e, ∃ C : ℝ, ∀ p, ‖F e p‖ ≤ C)
    (hFi : ∀ e, Integrable (F e) (volume : Measure ReferenceSamplingPlane)) :
    Integrable (fun k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane =>
        ∏ e : Fin q, F e (G.routeMomenta a k e))
      (Measure.pi fun _ => (volume : Measure ReferenceSamplingPlane)) := by
  classical
  let Lp := {e : Fin q // e ∉ Set.range G.parentLine}
  let T := {v : V // v ≠ G.root}
  have hsplit (k : Lp → ReferenceSamplingPlane) :
      ∏ e : Fin q, F e (G.routeMomenta a k e) =
        (∏ v : T, F (G.parentLine v) (G.routeMomenta a k (G.parentLine v))) *
          ∏ e : Lp, F e.val (k e) := by
    rw [← G.treeLoopEquiv.prod_comp, Fintype.prod_sum_type]
    simp only [G.treeLoopEquiv_inl, G.treeLoopEquiv_inr, DiracConnectedIncidence.routeMomenta_loop]
    rfl
  simp_rw [hsplit]
  have hloop : Integrable (fun k : Lp → ReferenceSamplingPlane => ∏ e : Lp, F e.val (k e))
      (Measure.pi fun _ => (volume : Measure ReferenceSamplingPlane)) :=
    Integrable.fintype_prod (f := fun e : Lp => fun t : ReferenceSamplingPlane => F e.val t)
      (μ := fun _ => (volume : Measure ReferenceSamplingPlane)) fun e => hFi e
  choose C hC using hFb
  have hmeas : Measurable (fun k : Lp → ReferenceSamplingPlane =>
      ∏ v : T, F (G.parentLine v) (G.routeMomenta a k (G.parentLine v))) :=
    Finset.measurable_prod _ fun v _ =>
      ((hFc _).measurable).comp (continuous_routeMomenta G a _).measurable
  refine hloop.bdd_mul (c := ∏ v : T, |C (G.parentLine v)|) hmeas.aestronglyMeasurable
    (ae_of_all _ fun k => ?_)
  rw [norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => ?_
  exact (hC _ _).trans (le_abs_self _)

end routing

end TiltedIsing.Impl.Reference.Packet7R1
