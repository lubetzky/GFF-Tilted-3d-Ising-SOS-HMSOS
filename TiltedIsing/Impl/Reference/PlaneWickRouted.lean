-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneLineSpectrum
public import TiltedIsing.Impl.Reference.PlaneCenterIntegral
import Mathlib.Tactic

/-! # The plane center integral of a product of covariance lines is a routed loop integral

Step (b2) of the plane readout, piece 2.  Instantiating `planeCenterIntegral_eq_loopIntegral`
(piece 5 of step (b1)) with the Fourier datum of the plane lines
(`PlaneLineSpectrum`): the integral over the vertex translations of a product of plane
covariance lines is `s^(2n)` times the routed loop integral of the lattice side
(`DiracConnectedIncidence.centerSum_eq_loopIntegral_of_fourierRows`), every line carrying the
routed spectrum `c e * M e (chartInv (referenceWickAngularMomentum p))`.  The factor `s^2` per tree
line is the Jacobian of the displacement plane relative to the lattice coordinates. -/

public section

open Classical MeasureTheory
open scoped BigOperators FourierTransform SchwartzMap ContDiff

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

/-- The plane line is continuous. -/
theorem continuous_planeLine (P : GMT20Parameters) {s : ℝ} (hs : 0 < s) {M : ℝ × ℝ → ℂ}
    (hM : ContDiff ℝ ∞ M) (hc : HasCompactSupport M) :
    Continuous (fun y : ℝ × ℝ => shellInverseFourierInterpolation M (s⁻¹ • y)) := by
  have h : (fun y : ℝ × ℝ => shellInverseFourierInterpolation M (s⁻¹ • y)) =
      fun y => 𝓕 (planeLineSchwartz P hM hc) (planeLatticeEquiv P hs y) :=
    funext (planeLine_eq_fourier P hs hM hc)
  rw [h]
  exact (𝓕 (planeLineSchwartz P hM hc)).continuous.comp (planeLatticeEquiv P hs).continuous

/-- The center integral of a product of plane covariance lines is `s^(2n)` times the routed loop
integral, with the routed spectrum of each line.  Here `n` is the number of non-root vertices, which
is the number of tree lines. -/
theorem planeLineCenterIntegral_eq_routed {n q : ℕ} (P : GMT20Parameters) {s : ℝ} (hs : 0 < s)
    (G : DiracConnectedIncidence (Fin (n + 1)) q)
    (a : Fin (n + 1) → ReferenceSamplingPlane) (b : Fin q → ℝ × ℝ) (c : Fin q → ℂ)
    (M : Fin q → ℝ × ℝ → ℂ) (hM : ∀ e, ContDiff ℝ ∞ (M e))
    (hc : ∀ e, HasCompactSupport (M e)) :
    (∫ Z : {v : Fin (n + 1) // v ≠ G.root} → ℝ × ℝ,
        Complex.exp (∑ u, planeLinePairing P hs (a u) (extendTranslation G.root Z u)) *
          ∏ e, (c e * shellInverseFourierInterpolation (M e) (s⁻¹ •
            (extendTranslation G.root Z (G.source e) - extendTranslation G.root Z (G.target e) +
              b e)))
        ∂Measure.pi (fun _ => (volume : Measure (ℝ × ℝ)))) =
      ((s ^ 2 : ℝ) : ℂ) ^ (Fintype.card {v : Fin (n + 1) // v ≠ G.root}) *
      ∫ k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
        (∏ e : {e : Fin q // e ∉ Set.range G.parentLine},
          Complex.exp (planeLinePairing P hs (k e) (b e.val)) *
            (c e.val * M e.val (planeSpectrumEquiv P (k e)))) *
        ∏ v : {v : Fin (n + 1) // v ≠ G.root},
          let e := G.parentLine v
          let p := G.routeMomenta a k e
          Complex.exp (planeLinePairing P hs p (b e)) * (c e * M e (planeSpectrumEquiv P p))
        ∂(Measure.pi fun _ => (volume : Measure ReferenceSamplingPlane)) := by
  classical
  let B := planeLinePairing P hs
  let E := planeSpectrumEquiv P
  let g : Fin q → ℝ × ℝ → ℂ := fun e y =>
    c e * shellInverseFourierInterpolation (M e) (s⁻¹ • y)
  let F : Fin q → ReferenceSamplingPlane → ℂ := fun e p =>
    (if e ∈ Set.range G.parentLine then ((s ^ 2 : ℝ) : ℂ) else 1) * (c e * M e (E p))
  have hgm : ∀ e, Measurable (g e) := fun e =>
    (measurable_const.mul (continuous_planeLine P hs (hM e) (hc e)).measurable)
  have hFm : ∀ e, Measurable (F e) := by
    intro e
    refine measurable_const.mul (measurable_const.mul ?_)
    exact ((hM e).continuous.comp E.continuous).measurable
  have hg : ∀ v : {v : Fin (n + 1) // v ≠ G.root}, Integrable (g (G.parentLine v)) := fun v =>
    (integrable_planeLine P hs (hM _) (hc _)).const_mul _
  have hF : ∀ e : {e : Fin q // e ∉ Set.range G.parentLine},
      Integrable (F e.val) (volume : Measure ReferenceSamplingPlane) := by
    intro e
    have h := ((planeLineSchwartz P (hM e.val) (hc e.val)).integrable
      (μ := (volume : Measure ReferenceSamplingPlane))).const_mul (c e.val)
    refine (h.congr (ae_of_all _ fun p => ?_))
    simp only [F, ite_eq_right e.property, one_mul, planeLineSchwartz_apply]
    rfl
  have hloop : ∀ (e : {e : Fin q // e ∉ Set.range G.parentLine}) y,
      g e.val y = ∫ k, Complex.exp (B k y) * F e.val k := by
    intro e y
    simp only [g, F, ite_eq_right e.property, one_mul]
    have h1 := planeLine_loop P hs (hM e.val) (hc e.val) y
    rw [h1, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with k
    ring
  have htree : ∀ (v : {v : Fin (n + 1) // v ≠ G.root}) k,
      (∫ y, g (G.parentLine v) y * Complex.exp (-B k y)) = F (G.parentLine v) k := by
    intro v k
    simp only [g, F, ite_eq_left (Set.mem_range_self v)]
    have h1 := planeLine_tree P hs (hM (G.parentLine v)) (hc (G.parentLine v)) k
    have : (∫ y, c (G.parentLine v) * shellInverseFourierInterpolation (M (G.parentLine v))
        (s⁻¹ • y) * Complex.exp (-B k y)) = c (G.parentLine v) *
        ∫ y, shellInverseFourierInterpolation (M (G.parentLine v)) (s⁻¹ • y) *
          Complex.exp (-B k y) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      ring
    rw [this]
    change c (G.parentLine v) * (∫ y, shellInverseFourierInterpolation (M (G.parentLine v))
        (s⁻¹ • y) * Complex.exp (-planeLinePairing P hs k y)) = _
    rw [h1]
    ring
  have h := planeCenterIntegral_eq_loopIntegral G (volume : Measure ReferenceSamplingPlane) B
    (measurable_planeLinePairing' P hs) (norm_exp_planeLinePairing P hs) a b g F hgm hFm hg hF
    hloop htree
  rw [h, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with k
  have hl : (∏ e : {e : Fin q // e ∉ Set.range G.parentLine},
      Complex.exp (B (k e) (b e.val)) * F e.val (k e)) =
      ∏ e : {e : Fin q // e ∉ Set.range G.parentLine},
        Complex.exp (planeLinePairing P hs (k e) (b e.val)) *
          (c e.val * M e.val (planeSpectrumEquiv P (k e))) := by
    apply Finset.prod_congr rfl
    intro e _
    simp only [F, ite_eq_right e.property, one_mul]
    rfl
  have ht : (∏ v : {v : Fin (n + 1) // v ≠ G.root},
      let e := G.parentLine v
      let p := G.routeMomenta a k e
      Complex.exp (B p (b e)) * F e p) =
      ((s ^ 2 : ℝ) : ℂ) ^ (Fintype.card {v : Fin (n + 1) // v ≠ G.root}) *
        ∏ v : {v : Fin (n + 1) // v ≠ G.root},
          let e := G.parentLine v
          let p := G.routeMomenta a k e
          Complex.exp (planeLinePairing P hs p (b e)) * (c e * M e (planeSpectrumEquiv P p)) := by
    have : ∀ v : {v : Fin (n + 1) // v ≠ G.root},
        (let e := G.parentLine v
         let p := G.routeMomenta a k e
         Complex.exp (B p (b e)) * F e p) =
        ((s ^ 2 : ℝ) : ℂ) *
          (let e := G.parentLine v
           let p := G.routeMomenta a k e
           Complex.exp (planeLinePairing P hs p (b e)) * (c e * M e (planeSpectrumEquiv P p))) := by
      intro v
      simp only [F, ite_eq_left (Set.mem_range_self v)]
      ring
    rw [Finset.prod_congr rfl (fun v _ => this v), Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ]
  rw [hl, ht]
  ring

end TiltedIsing.Impl.Reference.Packet7R1
