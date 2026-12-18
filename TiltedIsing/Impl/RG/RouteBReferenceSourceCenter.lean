-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickCenterIntegral
import Mathlib.Tactic

/-! # Joint source and field phases in the pinned Wick center sum -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- Moving the allocated sources with their vertices separates their
translation charges from the fixed within-vertex displacements. -/
theorem routeB_allocatedSource_phase
    {V X Y : Type*} [Fintype V] [DecidableEq V] [AddCommGroup X] [AddCommGroup Y]
    {m : ℕ} (B : X →+ Y →+ ℂ) (a : V → X)
    (alloc : Fin m → V) (η : Fin m → X) (d : Fin m → Y) (x : V → Y) :
    let A (v : V) := a v + ∑ i, if alloc i = v then η i else 0
    Complex.exp (∑ v, B (a v) (x v)) *
      (∏ i, Complex.exp (B (η i) (x (alloc i) + d i))) =
    (∏ i, Complex.exp (B (η i) (d i))) * Complex.exp (∑ v, B (A v) (x v)) := by
  intro A
  have hAlloc : (∑ i, B (η i) (x (alloc i))) =
      ∑ u, B (∑ i, if alloc i = u then η i else 0) (x u) := by
    symm
    have hterm (u : V) (i : Fin m) :
        B (if alloc i = u then η i else 0) (x u) =
          if alloc i = u then B (η i) (x u) else 0 := by
      split <;> simp_all
    have hmap (u : V) :
        B (∑ i, if alloc i = u then η i else 0) (x u) =
          ∑ i, B (if alloc i = u then η i else 0) (x u) := by
      let ev : (Y →+ ℂ) →+ ℂ :=
        { toFun := fun F => F (x u)
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      exact map_sum (ev.comp B) _ _
    simp only [hmap, hterm]
    rw [Finset.sum_comm]
    simp
  have hCenter : (∑ u, B (a u) (x u)) + (∑ i, B (η i) (x (alloc i))) =
      ∑ u, B (A u) (x u) := by
    rw [hAlloc, ← Finset.sum_add_distrib]
    simp only [A, map_add, AddMonoidHom.add_apply]
  have hP : (∏ i, Complex.exp (B (η i) (x (alloc i) + d i))) =
      Complex.exp (∑ i, B (η i) (x (alloc i))) * ∏ i, Complex.exp (B (η i) (d i)) := by
    simp only [map_add, Complex.exp_add, Finset.prod_mul_distrib, Complex.exp_sum]
  rw [hP, ← mul_assoc (Complex.exp (∑ u, B (a u) (x u))),
    ← Complex.exp_add, hCenter]
  ac_rfl

/-- At fixed relative offsets, each source occurrence contributes its
momentum to the center of its allocated vertex and its own offset
character. The anchored center sum uses the original line spectra;
the source momenta enter the constraints through the vertex charges. -/
theorem DiracConnectedIncidence.routeB_source_centerSum_eq_loopIntegral
    {V X Y : Type*} [Fintype V] [AddCommGroup X] [AddCommGroup Y] [Countable Y]
    [MeasurableSpace X] {q m : ℕ} (G : DiracConnectedIncidence V q)
    (μ : Measure X) [SigmaFinite μ] (B : X →+ Y →+ ℂ)
    (hB : ∀ y, Measurable (fun k => Complex.exp (B k y)))
    (hunit : ∀ k y, ‖Complex.exp (B k y)‖ = 1)
    (a : V → X) (alloc : Fin m → V) (η : Fin m → X) (d : Fin m → Y)
    (b : Fin q → Y) (g : Fin q → Y → ℂ) (F : Fin q → X → ℂ)
    (hg : ∀ v : {v : V // v ≠ G.root}, Summable (fun y => ‖g (G.parentLine v) y‖))
    (hF : ∀ e : {e : Fin q // e ∉ Set.range G.parentLine}, Integrable (F e.val) μ)
    (hloop : ∀ (e : {e : Fin q // e ∉ Set.range G.parentLine}) y,
      g e.val y = ∫ k, Complex.exp (B k y) * F e.val k ∂μ)
    (htree : ∀ (v : {v : V // v ≠ G.root}) k,
      (∑' y, g (G.parentLine v) y * Complex.exp (-B k y)) = F (G.parentLine v) k) :
    let A (v : V) := a v + ∑ i, if alloc i = v then η i else 0
    (∑' x : {x : V → Y // x G.root = 0},
        Complex.exp (∑ u, B (a u) (x.val u)) *
          (∏ i, Complex.exp (B (η i) (x.val (alloc i) + d i))) *
          ∏ e, g e (x.val (G.source e) - x.val (G.target e) + b e)) =
      (∏ i, Complex.exp (B (η i) (d i))) *
        ∫ k : {e : Fin q // e ∉ Set.range G.parentLine} → X,
          (∏ e : {e : Fin q // e ∉ Set.range G.parentLine},
            Complex.exp (B (k e) (b e.val)) * F e.val (k e)) *
          ∏ v : {v : V // v ≠ G.root},
            let e := G.parentLine v
            let p := G.routeMomenta A k e
            Complex.exp (B p (b e)) * F e p ∂(Measure.pi fun _ => μ) := by
  intro A
  have h := G.centerSum_eq_loopIntegral_of_fourierRows μ B hB hunit A b g F hg hF hloop htree
  refine Eq.trans ?_ (congrArg (fun z : ℂ => (∏ i, Complex.exp (B (η i) (d i))) * z) h)
  rw [← tsum_mul_left]
  apply tsum_congr
  intro x
  rw [routeB_allocatedSource_phase B a alloc η d x.val, mul_assoc]

end TiltedIsing.Impl.RG
