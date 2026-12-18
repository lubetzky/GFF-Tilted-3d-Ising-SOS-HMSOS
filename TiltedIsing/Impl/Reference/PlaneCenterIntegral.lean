-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneVertexCoordinates
public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickCenterIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! # The plane center integral of a connected Wick graph is its routed loop integral

Step (b1) of the plane readout, piece 5.  This is the continuum counterpart of
`DiracConnectedIncidence.centerSum_eq_loopIntegral_of_fourierRows`: an integral over the translations
of the non-root vertices of a product of line functions and an external character equals the
routed loop integral, with every tree line evaluated at its constrained momentum.  Line functions of
loop lines are Fourier integrals of their spectra, and tree lines are integrable with the spectrum
as their Fourier transform. -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The oriented line coordinate of the tree-line displacements of a connected incidence is the
position difference of the endpoints of the selected parent line. -/
theorem orientedLineCoordinates_eq_incidence {n q : ℕ}
    (G : DiracConnectedIncidence (Fin (n + 1)) q)
    (Z : {v : Fin (n + 1) // v ≠ G.root} → ℝ × ℝ) (v : {v : Fin (n + 1) // v ≠ G.root}) :
    orientedLineCoordinates G.root (renormalizedAnchorParent G.graph G.graph_connected G.root)
        (fun v => decide (G.source (G.parentLine v) = v.val)) (fun _ => 0) Z v =
      extendTranslation G.root Z (G.source (G.parentLine v)) -
        extendTranslation G.root Z (G.target (G.parentLine v)) := by
  have h := G.parentOrientation_apply v (extendTranslation G.root Z)
  have hv : extendTranslation G.root Z v.val = Z v := by simp [extendTranslation, v.property]
  rw [hv] at h
  rw [← h]
  unfold orientedLineCoordinates DiracConnectedIncidence.parentOrientation
  by_cases hs : G.source (G.parentLine v) = v.val
  · simp [hs]
    abel
  · simp [hs]
    abel

theorem extendTranslation_measurable {n : ℕ} (root : Fin (n + 1)) (j : Fin (n + 1)) :
    Measurable (fun Z : {i : Fin (n + 1) // i ≠ root} → ℝ × ℝ => extendTranslation root Z j) := by
  unfold extendTranslation
  by_cases hj : j = root
  · simp [hj]
  · have hj' : j ≠ root := hj
    have : (fun Z : {i : Fin (n + 1) // i ≠ root} → ℝ × ℝ =>
        dite (j ≠ root) (fun hj => Z ⟨j, hj⟩) (fun _ => (0 : ℝ × ℝ))) = fun Z => Z ⟨j, hj'⟩ := by
      funext Z; rw [dite_eq_left hj']
    rw [this]
    exact measurable_pi_apply _

/-- The vertex translations of a connected incidence graph, with the oriented line coordinates of
the selected tree. -/
theorem planeCenterIntegral_eq_loopIntegral {n q : ℕ} {X : Type*}
    [AddCommGroup X] [MeasurableSpace X] (G : DiracConnectedIncidence (Fin (n + 1)) q)
    (μ : Measure X) [SigmaFinite μ] (B : X →+ (ℝ × ℝ) →+ ℂ)
    (hB : Measurable (fun p : X × (ℝ × ℝ) => Complex.exp (B p.1 p.2)))
    (hunit : ∀ k y, ‖Complex.exp (B k y)‖ = 1)
    (a : Fin (n + 1) → X) (b : Fin q → ℝ × ℝ) (g : Fin q → ℝ × ℝ → ℂ) (F : Fin q → X → ℂ)
    (hgm : ∀ e, Measurable (g e)) (hFm : ∀ e, Measurable (F e))
    (hg : ∀ v : {v : Fin (n + 1) // v ≠ G.root}, Integrable (g (G.parentLine v)))
    (hF : ∀ e : {e : Fin q // e ∉ Set.range G.parentLine}, Integrable (F e.val) μ)
    (hloop : ∀ (e : {e : Fin q // e ∉ Set.range G.parentLine}) y,
      g e.val y = ∫ k, Complex.exp (B k y) * F e.val k ∂μ)
    (htree : ∀ (v : {v : Fin (n + 1) // v ≠ G.root}) k,
      (∫ y, g (G.parentLine v) y * Complex.exp (-B k y)) = F (G.parentLine v) k) :
    (∫ Z : {v : Fin (n + 1) // v ≠ G.root} → ℝ × ℝ,
        Complex.exp (∑ u, B (a u) (extendTranslation G.root Z u)) *
          ∏ e, g e (extendTranslation G.root Z (G.source e) -
            extendTranslation G.root Z (G.target e) + b e)
        ∂Measure.pi (fun _ => (volume : Measure (ℝ × ℝ)))) =
      ∫ k : {e : Fin q // e ∉ Set.range G.parentLine} → X,
        (∏ e : {e : Fin q // e ∉ Set.range G.parentLine},
          Complex.exp (B (k e) (b e.val)) * F e.val (k e)) *
        ∏ v : {v : Fin (n + 1) // v ≠ G.root},
          let e := G.parentLine v
          let p := G.routeMomenta a k e
          Complex.exp (B p (b e)) * F e p ∂(Measure.pi fun _ => μ) := by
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
  let ν : Measure (Lp → X) := Measure.pi (fun _ : Lp => μ)
  let πZ : Measure (T → ℝ × ℝ) := Measure.pi (fun _ : T => (volume : Measure (ℝ × ℝ)))
  let ext := extendTranslation G.root
  let u (Z : T → ℝ × ℝ) (e : Fin q) : ℝ × ℝ := ext Z (G.source e) - ext Z (G.target e) + b e
  let P (Z : T → ℝ × ℝ) : ℂ := Complex.exp (∑ w, B (a w) (ext Z w))
  let W (d : T → ℝ × ℝ) : ℂ := ∏ v : T, g (G.parentLine v) (d v + b (G.parentLine v))
  let Φ (Z : T → ℝ × ℝ) (k : Lp → X) : ℂ :=
    (P Z * W (Ψ Z)) * ∏ e : Lp, Complex.exp (B (k e) (u Z e)) * F e.val (k e)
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
  have hWm : Measurable (fun Z => W (Ψ Z)) :=
    Finset.measurable_prod _ fun v _ =>
      (hgm _).comp (((measurable_pi_apply v).comp hΨm).add measurable_const)
  have hΦm : Measurable (fun p : (T → ℝ × ℝ) × (Lp → X) => Φ p.1 p.2) := by
    refine ((hPm.comp measurable_fst).mul (hWm.comp measurable_fst)).mul ?_
    refine Finset.measurable_prod _ fun e _ => ?_
    have h1 : Measurable (fun p : (T → ℝ × ℝ) × (Lp → X) =>
        Complex.exp (B (p.2 e) (u p.1 e.val))) :=
      by
        have hpair : Measurable (fun p : (T → ℝ × ℝ) × (Lp → X) => (p.2 e, u p.1 e.val)) :=
          ((measurable_pi_apply e).comp measurable_snd).prodMk ((hu e.val).comp measurable_fst)
        exact hB.comp hpair
    have h2 : Measurable (fun p : (T → ℝ × ℝ) × (Lp → X) => F e.val (p.2 e)) :=
      (hFm _).comp ((measurable_pi_apply e).comp measurable_snd)
    exact h1.mul h2
  -- Claim 1: integrating the loop momenta recovers the line functions of the loop lines.
  have hclaim1 (Z : T → ℝ × ℝ) : ∫ k, Φ Z k ∂ν = P Z * ∏ e : Fin q, g e (u Z e) := by
    have hsplit : ∏ e : Fin q, g e (u Z e) = W (Ψ Z) * ∏ e : Lp, g e.val (u Z e.val) := by
      rw [← G.treeLoopEquiv.prod_comp, Fintype.prod_sum_type]
      simp only [G.treeLoopEquiv_inl, G.treeLoopEquiv_inr]
      congr 1
      apply Finset.prod_congr rfl
      intro v _
      have : u Z (G.parentLine v) = Ψ Z v + b (G.parentLine v) := by
        simp only [u, ext, hΨ]
      rw [this]
    have hloopint : ∫ k, ∏ e : Lp, (Complex.exp (B (k e) (u Z e.val)) * F e.val (k e)) ∂ν =
        ∏ e : Lp, g e.val (u Z e.val) := by
      rw [integral_fintype_prod_eq_prod
        (fun e : Lp => fun t : X => Complex.exp (B t (u Z e.val)) * F e.val t) (μ := fun _ => μ)]
      exact Finset.prod_congr rfl fun e _ => (hloop e _).symm
    change ∫ k, (P Z * W (Ψ Z)) * ∏ e : Lp, (Complex.exp (B (k e) (u Z e.val)) * F e.val (k e)) ∂ν = _
    rw [integral_const_mul, hloopint, hsplit]
    ring
  -- Claim 2: integrability on the product space.
  have hWint : Integrable (fun Z => W (Ψ Z)) πZ := by
    have hd : Integrable W πZ := by
      refine Integrable.fintype_prod
        (f := fun v : T => fun y : ℝ × ℝ => g (G.parentLine v) (y + b (G.parentLine v)))
        (μ := fun _ => (volume : Measure (ℝ × ℝ))) ?_
      intro v
      exact (hg v).comp_add_right (b (G.parentLine v))
    exact (integrable_orientedLineCoordinates G.root rank hr pp hp fwd (fun _ => 0) W).mpr hd
  have hVint : Integrable (fun k : Lp → X => ∏ e : Lp, F e.val (k e)) ν :=
    Integrable.fintype_prod (f := fun e : Lp => fun t : X => F e.val t) (μ := fun _ => μ)
      (fun e => hF e)
  have hΦint : Integrable (fun p : (T → ℝ × ℝ) × (Lp → X) => Φ p.1 p.2) (πZ.prod ν) := by
    have hprod := hWint.mul_prod hVint
    refine hprod.norm.mono' hΦm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    have hP : ‖P p.1‖ = 1 := by
      rw [show P p.1 = ∏ w, Complex.exp (B (a w) (ext p.1 w)) from Complex.exp_sum _ _]
      simp only [norm_prod, hunit, Finset.prod_const_one]
    simp only [Φ, norm_mul, norm_prod, hP, hunit, one_mul]
    exact le_rfl
  -- Claim 3: integrating the vertex translations at fixed loop momenta.
  have hclaim3 (k : Lp → X) :
      ∫ Z, Φ Z k ∂πZ = (∏ e : Lp, (Complex.exp (B (k e) (b e.val)) * F e.val (k e))) *
        ∏ v : T, (Complex.exp (B (G.routeMomenta a k (G.parentLine v)) (b (G.parentLine v))) *
          F (G.parentLine v) (G.routeMomenta a k (G.parentLine v))) := by
    let C (v : T) : X := G.routeMomenta a k (G.parentLine v)
    let M (e : Lp) : ℂ := Complex.exp (B (k e) (b e.val)) * F e.val (k e)
    let J (v : T) (y : ℝ × ℝ) : ℂ :=
      g (G.parentLine v) (y + b (G.parentLine v)) * Complex.exp (-B (C v) y)
    have hphase (Z : T → ℝ × ℝ) : P Z * ∏ e : Lp,
        Complex.exp (B (k e) (ext Z (G.source e.val) - ext Z (G.target e.val))) =
        ∏ v : T, Complex.exp (-B (C v) (Ψ Z v)) := by
      simp only [P, ← Complex.exp_sum, ← Complex.exp_add]
      congr 1
      have hx : ext Z G.root = 0 := by simp [ext, extendTranslation]
      have h := G.routedPhase_eq B a k ⟨ext Z, hx⟩
      simp only [DiracConnectedIncidence.orientedAnchorEquiv_symm_apply] at h
      have hΨ' (v : T) : ext Z (G.source (G.parentLine v)) - ext Z (G.target (G.parentLine v)) =
          Ψ Z v := (hΨ Z v).symm
      simp only [hΨ'] at h
      rw [Finset.sum_neg_distrib]
      convert h using 3 <;> exact Finset.ext (by simp)
    have hterm (Z : T → ℝ × ℝ) : Φ Z k = (∏ e : Lp, M e) * ∏ v : T, J v (Ψ Z v) := by
      have hloopprod : (∏ e : Lp, (Complex.exp (B (k e) (u Z e.val)) * F e.val (k e))) =
          (∏ e : Lp, Complex.exp (B (k e) (ext Z (G.source e.val) - ext Z (G.target e.val)))) *
            ∏ e : Lp, M e := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro e _
        simp only [u, map_add, Complex.exp_add, M, mul_assoc]
      change (P Z * W (Ψ Z)) * (∏ e : Lp, (Complex.exp (B (k e) (u Z e.val)) * F e.val (k e))) = _
      rw [hloopprod]
      simp only [J, Finset.prod_mul_distrib]
      calc
        _ = (∏ e : Lp, M e) * W (Ψ Z) *
            (P Z * ∏ e : Lp, Complex.exp (B (k e) (ext Z (G.source e.val) - ext Z (G.target e.val)))) := by
              unfold W
              ring
        _ = _ := by rw [hphase, mul_assoc]
    have hJ (v : T) : ∫ y, J v y = Complex.exp (B (C v) (b (G.parentLine v))) *
        F (G.parentLine v) (C v) := by
      have hshift : ∫ y, J v y = ∫ y, (fun y' => g (G.parentLine v) y' *
          Complex.exp (-B (C v) (y' - b (G.parentLine v)))) (y + b (G.parentLine v)) := by
        apply integral_congr_ae
        filter_upwards with y
        simp only [J, add_sub_cancel_right]
      rw [hshift, integral_add_right_eq_self (fun y' => g (G.parentLine v) y' *
        Complex.exp (-B (C v) (y' - b (G.parentLine v)))) (b (G.parentLine v))]
      have : (fun y' => g (G.parentLine v) y' * Complex.exp (-B (C v) (y' - b (G.parentLine v)))) =
          fun y' => Complex.exp (B (C v) (b (G.parentLine v))) *
            (g (G.parentLine v) y' * Complex.exp (-B (C v) y')) := by
        funext y'
        rw [map_sub, neg_sub, sub_eq_add_neg, Complex.exp_add]
        ring
      rw [this, integral_const_mul, htree v (C v)]
    change ∫ Z, Φ Z k ∂πZ = (∏ e : Lp, M e) * ∏ v : T, (Complex.exp (B (C v) (b (G.parentLine v))) *
      F (G.parentLine v) (C v))
    simp_rw [hterm]
    rw [integral_const_mul]
    congr 1
    have h1 := integral_orientedLineCoordinates G.root rank hr pp hp fwd (fun _ => (0 : ℝ × ℝ))
      (fun d : T → ℝ × ℝ => ∏ v : T, J v (d v))
    refine h1.symm.trans ?_
    rw [integral_fintype_prod_eq_prod (fun v : T => fun y : ℝ × ℝ => J v y)
      (μ := fun _ => (volume : Measure (ℝ × ℝ)))]
    exact Finset.prod_congr rfl fun v _ => hJ v
  -- assembly: Fubini
  calc _ = ∫ Z, P Z * ∏ e : Fin q, g e (u Z e) ∂πZ := rfl
    _ = ∫ Z, ∫ k, Φ Z k ∂ν ∂πZ := by
        congr 1; funext Z; exact (hclaim1 Z).symm
    _ = ∫ k, ∫ Z, Φ Z k ∂πZ ∂ν := integral_integral_swap hΦint
    _ = _ := by
        congr 1; funext k; exact hclaim3 k

end TiltedIsing.Impl.Reference.Packet7R1
