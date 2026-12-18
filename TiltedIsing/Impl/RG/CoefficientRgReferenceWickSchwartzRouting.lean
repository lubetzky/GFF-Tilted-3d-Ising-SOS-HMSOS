-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickCenterIntegral
public import TiltedIsing.Impl.RG.AllOrderReferencePoissonSummation
import Mathlib.Tactic

/-! # Routed loop integrals of the actual Schwartz reference lines -/

public section

open Classical MeasureTheory
open scoped BigOperators FourierTransform RealInnerProductSpace SchwartzMap

namespace TiltedIsing.Impl.RG

private theorem referenceLatticePoint_add (x y : Fin 2 → ℤ) :
    referenceLatticePoint (x + y) = referenceLatticePoint x + referenceLatticePoint y := by
  apply WithLp.ofLp_injective
  funext i
  change ((x i + y i : ℤ) : ℝ) = (x i : ℝ) + (y i : ℝ)
  exact Int.cast_add _ _

private theorem referenceLatticePoint_zero : referenceLatticePoint 0 = 0 := by
  apply WithLp.ofLp_injective
  funext i
  change ((0 : ℤ) : ℝ) = 0
  norm_num

/-- The exact Fourier exponent used in the reference shell and graph
sampling, in cycles per lattice unit. -/
@[expose] noncomputable def referenceLatticeFourierPairing :
    ReferenceSamplingPlane →+ (Fin 2 → ℤ) →+ ℂ where
  toFun k :=
    { toFun := fun y => ((-2 * Real.pi * ⟪k, referenceLatticePoint y⟫ : ℝ) : ℂ) * Complex.I
      map_zero' := by simp [referenceLatticePoint_zero]
      map_add' := by
        intro x y
        simp only [referenceLatticePoint_add, inner_add_right, mul_add, Complex.ofReal_add, add_mul] }
  map_zero' := by
    apply AddMonoidHom.ext
    intro y
    simp
  map_add' := by
    intro k l
    apply AddMonoidHom.ext
    intro y
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply, inner_add_left,
      mul_add, Complex.ofReal_add, add_mul]

private theorem referenceLatticeFourierPairing_fourier
    (k : ReferenceSamplingPlane) (y : Fin 2 → ℤ) :
    UnitAddTorus.mFourier y (fun i => (k i : UnitAddCircle)) =
      Complex.exp (-referenceLatticeFourierPairing k y) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, fourier_coe_apply,
    referenceLatticeFourierPairing, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    referenceLatticePoint]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Fourier reconstruction at an arbitrary routed momentum, with every
integer translate retained by the actual torus periodization. -/
theorem referenceSchwartz_fourierRow_eq_periodized
    (f : 𝓢(ReferenceSamplingPlane, ℂ))
    (hz : ∀ x : Fin 2 → ℝ, (∃ i, 1 ≤ |x i|) → f (WithLp.toLp 2 x) = 0)
    (k : ReferenceSamplingPlane) :
    (∑' y, 𝓕 f (referenceLatticePoint y) * Complex.exp (-referenceLatticeFourierPairing k y)) =
      referencePeriodizedTorus (fun x => f (WithLp.toLp 2 x)) (fun i => (k i : UnitAddCircle)) := by
  let H : C(UnitAddTorus (Fin 2), ℂ) :=
    ⟨_, referencePeriodizedTorus_continuous (by fun_prop) hz⟩
  have h (y : Fin 2 → ℤ) : UnitAddTorus.mFourierCoeff H y = 𝓕 f (referenceLatticePoint y) :=
    referencePeriodizedTorus_fourierCoeff_eq f hz y
  have hs : Summable (UnitAddTorus.mFourierCoeff H) :=
    (referenceSchwartz_lattice_summable (𝓕 f)).congr (fun y => (h y).symm)
  change _ = H (fun i => (k i : UnitAddCircle))
  simpa only [h, referenceLatticeFourierPairing_fourier, smul_eq_mul] using
    (UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := H) hs
      (fun i => (k i : UnitAddCircle))).tsum_eq

/-- With the actual Schwartz Fourier convention, the lattice sum of a
shifted connected graph is a routed loop integral. Tree spectra are
the reciprocal periodizations evaluated at the constrained momenta.
Loop spectra use their original Euclidean arguments. This retains
shifts and center characters before any no-alias step
(the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem DiracConnectedIncidence.centerSum_eq_SchwartzLoopIntegral
    {V : Type*} [Fintype V] {q : ℕ} (G : DiracConnectedIncidence V q)
    (a : V → ReferenceSamplingPlane) (b : Fin q → Fin 2 → ℤ)
    (f : Fin q → 𝓢(ReferenceSamplingPlane, ℂ))
    (hz : ∀ e (x : Fin 2 → ℝ), (∃ i, 1 ≤ |x i|) → f e (WithLp.toLp 2 x) = 0) :
    (∑' x : {x : V → (Fin 2 → ℤ) // x G.root = 0},
        Complex.exp (∑ u, referenceLatticeFourierPairing (a u) (x.val u)) *
          ∏ e, 𝓕 (f e) (referenceLatticePoint (x.val (G.source e) - x.val (G.target e) + b e))) =
      ∫ k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
        (∏ e : {e : Fin q // e ∉ Set.range G.parentLine},
          Complex.exp (referenceLatticeFourierPairing (k e) (b e.val)) * f e.val (k e)) *
        ∏ v : {v : V // v ≠ G.root},
          let e := G.parentLine v
          let p := G.routeMomenta a k e
          Complex.exp (referenceLatticeFourierPairing p (b e)) *
            referencePeriodizedTorus (fun x => f e (WithLp.toLp 2 x)) (fun i => (p i : UnitAddCircle)) := by
  let B := referenceLatticeFourierPairing
  let g (e : Fin q) (y : Fin 2 → ℤ) := 𝓕 (f e) (referenceLatticePoint y)
  let F (e : Fin q) (p : ReferenceSamplingPlane) := if e ∈ Set.range G.parentLine then
    referencePeriodizedTorus (fun x => f e (WithLp.toLp 2 x)) (fun i => (p i : UnitAddCircle))
    else f e p
  have hF_loop (e : {e : Fin q // e ∉ Set.range G.parentLine}) (p : ReferenceSamplingPlane) :
      F e.val p = f e.val p := by
    exact ite_eq_right e.property
  have hF_tree (v : {v : V // v ≠ G.root}) (p : ReferenceSamplingPlane) :
      F (G.parentLine v) p =
        referencePeriodizedTorus (fun x => f (G.parentLine v) (WithLp.toLp 2 x))
          (fun i => (p i : UnitAddCircle)) := by
    exact ite_eq_left (Set.mem_range_self v)
  have hB (y : Fin 2 → ℤ) : Measurable (fun k => Complex.exp (B k y)) := by
    apply Continuous.measurable
    change Continuous (fun k : ReferenceSamplingPlane =>
      Complex.exp (((-2 * Real.pi * ⟪k, referenceLatticePoint y⟫ : ℝ) : ℂ) * Complex.I))
    fun_prop
  have hunit (k : ReferenceSamplingPlane) (y : Fin 2 → ℤ) : ‖Complex.exp (B k y)‖ = 1 := by
    change ‖Complex.exp (((-2 * Real.pi * ⟪k, referenceLatticePoint y⟫ : ℝ) : ℂ) * Complex.I)‖ = 1
    simp [Complex.norm_exp]
  have hloop (e : {e : Fin q // e ∉ Set.range G.parentLine}) (y : Fin 2 → ℤ) :
      g e.val y = ∫ k, Complex.exp (B k y) * F e.val k := by
    simp only [hF_loop, g, SchwartzMap.fourier_coe, Real.fourier_eq', smul_eq_mul]
    rfl
  have htree (v : {v : V // v ≠ G.root}) (k : ReferenceSamplingPlane) :
      (∑' y, g (G.parentLine v) y * Complex.exp (-B k y)) = F (G.parentLine v) k := by
    simpa only [hF_tree] using referenceSchwartz_fourierRow_eq_periodized _ (hz _) k
  have h := G.centerSum_eq_loopIntegral_of_fourierRows (volume : Measure ReferenceSamplingPlane)
    B hB hunit a b g F (fun v => referenceSchwartz_lattice_norm_summable (𝓕 (f (G.parentLine v))))
    (fun e => by
      rw [funext (hF_loop e)]
      exact (f e.val).integrable (μ := volume)) hloop htree
  simp only [hF_loop, hF_tree] at h
  exact h

end TiltedIsing.Impl.RG
