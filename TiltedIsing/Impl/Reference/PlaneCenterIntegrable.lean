-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneWickRouted
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! # Integrability of the center integrand of a connected Wick term

Step (b3) of the plane readout, piece 3.  The integrand over the vertex translations of a product of
integrable bounded lines is integrable: along the oriented line coordinates the tree lines become a
product of integrable functions of independent coordinates, and the loop lines are bounded. -/

public section

open Classical MeasureTheory
open scoped BigOperators SchwartzMap FourierTransform ContDiff

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

/-- The center integrand of a connected incidence with measurable bounded lines, the tree lines
being integrable, is integrable over the vertex translations. -/
theorem planeCenterIntegrand_integrable {n q : ℕ} {X : Type*}
    [AddCommGroup X] [MeasurableSpace X] (G : DiracConnectedIncidence (Fin (n + 1)) q)
    (B : X →+ (ℝ × ℝ) →+ ℂ)
    (hB : Measurable (fun p : X × (ℝ × ℝ) => Complex.exp (B p.1 p.2)))
    (hunit : ∀ k y, ‖Complex.exp (B k y)‖ = 1)
    (a : Fin (n + 1) → X) (b : Fin q → ℝ × ℝ) (g : Fin q → ℝ × ℝ → ℂ)
    (hgm : ∀ e, Measurable (g e)) (hgb : ∀ e, ∃ C : ℝ, ∀ y, ‖g e y‖ ≤ C)
    (hg : ∀ v : {v : Fin (n + 1) // v ≠ G.root}, Integrable (g (G.parentLine v))) :
    Integrable (fun Z : {v : Fin (n + 1) // v ≠ G.root} → ℝ × ℝ =>
        Complex.exp (∑ u, B (a u) (extendTranslation G.root Z u)) *
          ∏ e, g e (extendTranslation G.root Z (G.source e) -
            extendTranslation G.root Z (G.target e) + b e))
      (Measure.pi (fun _ => (volume : Measure (ℝ × ℝ)))) := by
  classical
  let T := {v : Fin (n + 1) // v ≠ G.root}
  let Lp := {e : Fin q // e ∉ Set.range G.parentLine}
  let pp : T → Fin (n + 1) := renormalizedAnchorParent G.graph G.graph_connected G.root
  let rank : Fin (n + 1) → ℕ := fun i => G.graph.dist i G.root
  have hp : ∀ i : T, rank (pp i) < rank i.val := fun i =>
    renormalizedAnchorParent_decreases G.graph G.graph_connected G.root i
  have hr : ∀ i, i ≠ G.root → rank G.root < rank i := by
    intro i hi
    show G.graph.dist G.root G.root < G.graph.dist i G.root
    rw [SimpleGraph.dist_self]
    exact Nat.pos_of_ne_zero fun h0 =>
      (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).elim hi
        (fun hn => hn (G.graph_connected.preconnected i G.root))
  let fwd : T → Bool := fun v => decide (G.source (G.parentLine v) = v.val)
  let Ψ := orientedLineCoordinates G.root pp fwd (fun _ => (0 : ℝ × ℝ))
  have hΨ (Z : T → ℝ × ℝ) (v : T) :
      Ψ Z v = extendTranslation G.root Z (G.source (G.parentLine v)) -
        extendTranslation G.root Z (G.target (G.parentLine v)) :=
    orientedLineCoordinates_eq_incidence G Z v
  let πZ : Measure (T → ℝ × ℝ) := Measure.pi (fun _ : T => (volume : Measure (ℝ × ℝ)))
  let ext := extendTranslation G.root
  let u (Z : T → ℝ × ℝ) (e : Fin q) : ℝ × ℝ := ext Z (G.source e) - ext Z (G.target e) + b e
  let P (Z : T → ℝ × ℝ) : ℂ := Complex.exp (∑ w, B (a w) (ext Z w))
  let W (d : T → ℝ × ℝ) : ℂ := ∏ v : T, g (G.parentLine v) (d v + b (G.parentLine v))
  have hu (e : Fin q) : Measurable (fun Z : T → ℝ × ℝ => u Z e) :=
    ((extendTranslation_measurable G.root _).sub (extendTranslation_measurable G.root _)).add
      measurable_const
  have hΨm : Measurable Ψ := orientedLineCoordinates_measurable G.root pp fwd _
  have hPm : Measurable P := by
    have : P = fun Z => ∏ w, Complex.exp (B (a w) (ext Z w)) := by
      funext Z; exact Complex.exp_sum _ _
    rw [this]
    exact Finset.measurable_prod _ fun w _ =>
      hB.comp (measurable_const.prodMk (extendTranslation_measurable G.root w))
  have hPn (Z : T → ℝ × ℝ) : ‖P Z‖ = 1 := by
    rw [show P Z = ∏ w, Complex.exp (B (a w) (ext Z w)) from Complex.exp_sum _ _]
    simp only [norm_prod, hunit, Finset.prod_const_one]
  have hmeas : Measurable (fun Z : T → ℝ × ℝ => P Z * ∏ e : Fin q, g e (u Z e)) :=
    hPm.mul (Finset.measurable_prod _ fun e _ => (hgm e).comp (hu e))
  have hWint : Integrable (fun Z => W (Ψ Z)) πZ := by
    have hd : Integrable W πZ := by
      refine Integrable.fintype_prod
        (f := fun v : T => fun y : ℝ × ℝ => g (G.parentLine v) (y + b (G.parentLine v)))
        (μ := fun _ => (volume : Measure (ℝ × ℝ))) ?_
      intro v
      exact (hg v).comp_add_right (b (G.parentLine v))
    exact (integrable_orientedLineCoordinates G.root rank hr pp hp fwd (fun _ => 0) W).mpr hd
  choose C hC using hgb
  have hsplit (Z : T → ℝ × ℝ) :
      ∏ e : Fin q, g e (u Z e) = W (Ψ Z) * ∏ e : Lp, g e.val (u Z e.val) := by
    rw [← G.treeLoopEquiv.prod_comp, Fintype.prod_sum_type]
    simp only [G.treeLoopEquiv_inl, G.treeLoopEquiv_inr]
    congr 1
    apply Finset.prod_congr rfl
    intro v _
    have : u Z (G.parentLine v) = Ψ Z v + b (G.parentLine v) := by
      simp only [u, ext, hΨ]
    rw [this]
  refine (hWint.norm.mul_const (∏ e : Lp, |C e.val|)).mono' hmeas.aestronglyMeasurable
    (ae_of_all _ fun Z => ?_)
  rw [norm_mul, hPn, one_mul, hsplit, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun e _ => ?_
  exact (hC e.val _).trans (le_abs_self _)

end TiltedIsing.Impl.Reference.Packet7R1
