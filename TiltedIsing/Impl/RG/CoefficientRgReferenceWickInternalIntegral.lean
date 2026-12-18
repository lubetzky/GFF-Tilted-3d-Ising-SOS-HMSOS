-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickSignedLoopIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Interchanging the inherited position sum with the reference loop integral -/

public section

open Classical MeasureTheory
open scoped BigOperators FourierTransform RealInnerProductSpace SchwartzMap

namespace TiltedIsing.Impl.RG

/-- The Fourier character for a lattice displacement has unit modulus. -/
@[simp] theorem referenceLatticeFourierPairing_exp_norm
    (p : ReferenceSamplingPlane) (x : Fin 2 → ℤ) :
    ‖Complex.exp (referenceLatticeFourierPairing p x)‖ = 1 := by
  change ‖Complex.exp (((-2 * Real.pi * ⟪p, referenceLatticePoint x⟫ : ℝ) : ℂ) * Complex.I)‖ = 1
  simp [Complex.norm_exp]

/-- At any momentum the periodized line spectrum is bounded by the
absolute lattice mass of its Fourier row. -/
theorem referenceSchwartz_periodized_norm_le
    (f : 𝓢(ReferenceSamplingPlane, ℂ))
    (hz : ∀ x : Fin 2 → ℝ, (∃ i, 1 ≤ |x i|) → f (WithLp.toLp 2 x) = 0)
    (p : ReferenceSamplingPlane) :
    ‖referencePeriodizedTorus (fun x => f (WithLp.toLp 2 x))
        (fun i => (p i : UnitAddCircle))‖ ≤ ∑' y, ‖𝓕 f (referenceLatticePoint y)‖ := by
  rw [← referenceSchwartz_fourierRow_eq_periodized f hz]
  have hnorm (y : Fin 2 → ℤ) :
      ‖𝓕 f (referenceLatticePoint y) * Complex.exp (-referenceLatticeFourierPairing p y)‖ =
        ‖𝓕 f (referenceLatticePoint y)‖ := by
    rw [← map_neg, norm_mul, referenceLatticeFourierPairing_exp_norm, mul_one]
  simpa only [hnorm] using norm_tsum_le_tsum_norm
    ((referenceSchwartz_lattice_norm_summable (𝓕 f)).congr fun y => (hnorm y).symm)

/-- The signed internal coefficients can be summed inside the routed
integral. The arbitrary-degree tree spectra keep their reciprocal
images. The majorant uses one lattice mass per tree line and one
integrable spectrum per independent loop. It is independent of all
internal offsets and center charges (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem DiracConnectedIncidence.tsum_shiftedLoopIntegral_eq_integral_tsum
    {V I : Type*} [Fintype V] [Countable I] {q : ℕ} (G : DiracConnectedIncidence V q)
    (a : V → ReferenceSamplingPlane) (b : I → Fin q → Fin 2 → ℤ)
    (f : Fin q → 𝓢(ReferenceSamplingPlane, ℂ))
    (hz : ∀ e (x : Fin 2 → ℝ), (∃ i, 1 ≤ |x i|) → f e (WithLp.toLp 2 x) = 0)
    (W : I → ℂ) (hW : Summable (fun i => ‖W i‖)) :
    let L := {e : Fin q // e ∉ Set.range G.parentLine}
    let T := {v : V // v ≠ G.root}
    let F (i : I) (k : L → ReferenceSamplingPlane) :=
      W i * ((∏ e : L, Complex.exp (referenceLatticeFourierPairing (k e) (b i e.val)) * f e.val (k e)) *
        ∏ v : T,
          let e := G.parentLine v
          let p := G.routeMomenta a k e
          Complex.exp (referenceLatticeFourierPairing p (b i e)) *
            referencePeriodizedTorus (fun x => f e (WithLp.toLp 2 x)) (fun j => (p j : UnitAddCircle)))
    (∑' i, ∫ k, F i k) = ∫ k, ∑' i, F i k := by
  intro L T F
  let M : ℝ := ∏ v : T, ∑' y, ‖𝓕 (f (G.parentLine v)) (referenceLatticePoint y)‖
  let P (k : L → ReferenceSamplingPlane) := ∏ e : L, ‖f e.val (k e)‖
  have hP : Integrable P := Integrable.fintype_prod (μ := fun _ => volume)
    (f := fun e : L => fun p => ‖f e.val p‖) (fun e => (f e.val).integrable.norm)
  have hnorm (i : I) (k : L → ReferenceSamplingPlane) : ‖F i k‖ ≤ (‖W i‖ * M) * P k := by
    simp only [F, norm_mul, norm_prod, referenceLatticeFourierPairing_exp_norm, one_mul]
    rw [mul_right_comm ‖W i‖ M, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (s := (Finset.univ : Finset T))
      (fun _ _ => norm_nonneg _)
      (fun v _ => referenceSchwartz_periodized_norm_le (f (G.parentLine v)) (hz _)
        (G.routeMomenta a k (G.parentLine v)))) (mul_nonneg (norm_nonneg (W i))
        (Finset.prod_nonneg fun (e : L) _ => norm_nonneg (f e.val (k e))))
  have hphase (x : Fin 2 → ℤ) :
      Continuous (fun p => Complex.exp (referenceLatticeFourierPairing p x)) := by
    change Continuous (fun p : ReferenceSamplingPlane =>
      Complex.exp (((-2 * Real.pi * ⟪p, referenceLatticePoint x⟫ : ℝ) : ℂ) * Complex.I))
    fun_prop
  have hroute (e : Fin q) : Continuous (fun k : L → ReferenceSamplingPlane => G.routeMomenta a k e) := by
    obtain ⟨s, rfl⟩ := G.treeLoopEquiv.surjective e
    cases s with
    | inl v =>
      simp only [G.treeLoopEquiv_inl, G.routeMomenta_parentLine]
      exact continuous_const.sub (continuous_finsetSum _ fun e _ =>
        (continuous_apply e).const_smul _)
    | inr e =>
      simpa only [G.treeLoopEquiv_inr, G.routeMomenta_loop] using
        (continuous_apply e : Continuous (fun k : L → ReferenceSamplingPlane => k e))
  have hspec (e : Fin q) : Continuous (fun p : ReferenceSamplingPlane =>
      referencePeriodizedTorus (fun x => f e (WithLp.toLp 2 x)) (fun j => (p j : UnitAddCircle))) :=
    (referencePeriodizedTorus_continuous (by fun_prop) (hz e)).comp
      (continuous_pi fun j => (AddCircle.continuous_mk' (1 : ℝ)).comp (PiLp.continuous_apply 2 _ j))
  have hF (i : I) : Integrable (F i) := by
    have hcont : Continuous (F i) := continuous_const.mul
      ((continuous_finsetProd _ fun e _ =>
        ((hphase (b i e.val)).comp (continuous_apply e)).mul
          ((f e.val).continuous.comp (continuous_apply e))).mul
        (continuous_finsetProd _ fun v _ =>
          ((hphase (b i (G.parentLine v))).comp (hroute (G.parentLine v))).mul
            ((hspec (G.parentLine v)).comp (hroute (G.parentLine v)))))
    exact (hP.const_mul _).mono' hcont.aestronglyMeasurable (ae_of_all _ (hnorm i))
  apply integral_tsum_of_summable_integral_norm hF
  refine ((hW.mul_right M).mul_right (∫ k, P k)).of_nonneg_of_le
    (fun i => integral_nonneg fun _ => norm_nonneg _) (fun i => ?_)
  rw [← integral_const_mul]
  exact integral_mono (hF i).norm (hP.const_mul _) (hnorm i)

end TiltedIsing.Impl.RG
