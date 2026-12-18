-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelSamplingKernel
import Mathlib.Tactic

/-! # Interchange of a tuple of countable sums with an integral

Step (b4-leaf, R2), piece 1.  If every factor of a finite product of leaves is a countable sum
that is summable in norm against a bound independent of the integration variable, then the
product of the sums integrated against an integrable weight is the sum over the tuples of the
integrals of the products.  This is the interchange of the label sums of the leaves with the loop
integral of a routed matching; the bound is only required where the weight does not vanish. -/

public section

open MeasureTheory
open scoped BigOperators

universe u

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The product of finitely many countable sums with dependent index types is the sum over the
product of the index types of the products of the terms. -/
theorem hasSum_pi_prod_of_hasSum_dep : ∀ {q : ℕ} (ι : Fin q → Type u) (f : ∀ i, ι i → ℂ)
    (a : Fin q → ℂ), (∀ i, HasSum (f i) (a i)) →
    HasSum (fun x : (∀ i, ι i) => ∏ i, f i (x i)) (∏ i, a i) := by
  intro q
  induction q with
  | zero =>
      intro ι f a h
      simp
  | succ q ih =>
      intro ι f a h
      let ιI : Fin q → Type u := fun i => ι i.castSucc
      let lhs : (∀ i, ιI i) → ℂ := fun x => ∏ i, f i.castSucc (x i)
      let rhs : ι (Fin.last q) → ℂ := f (Fin.last q)
      have hInit : HasSum lhs (∏ i : Fin q, a i.castSucc) :=
        ih ιI (fun i => f i.castSucc) (fun i => a i.castSucc) (fun i => h i.castSucc)
      have hLast : HasSum rhs (a (Fin.last q)) := h (Fin.last q)
      have hTensor : Summable (fun x : (∀ i, ιI i) × ι (Fin.last q) => lhs x.1 * rhs x.2) :=
        summable_mul_of_summable_norm (f := lhs) (g := rhs) hInit.summable.norm hLast.summable.norm
      have hPair : HasSum (fun x : (∀ i, ιI i) × ι (Fin.last q) => lhs x.1 * rhs x.2)
          ((∏ i : Fin q, a i.castSucc) * a (Fin.last q)) := hInit.mul hLast hTensor
      let e : ((∀ i, ιI i) × ι (Fin.last q)) ≃ (∀ i, ι i) :=
        (Equiv.prodComm (∀ i, ιI i) (ι (Fin.last q))).trans (Fin.snocEquiv ι)
      have hCast (x : (∀ i, ιI i) × ι (Fin.last q)) (i : Fin q) : e x i.castSucc = x.1 i := by
        simp [e]
      have hLastEval (x : (∀ i, ιI i) × ι (Fin.last q)) : e x (Fin.last q) = x.2 := by
        simp [e, Fin.snocEquiv]
      have hPoint (x : (∀ i, ιI i) × ι (Fin.last q)) :
          (∏ i : Fin (q + 1), f i ((e x) i)) = lhs x.1 * rhs x.2 := by
        rw [Fin.prod_univ_castSucc]
        simp only [hCast, hLastEval, lhs, rhs]
      have hTarget : (∏ i : Fin (q + 1), a i) =
          (∏ i : Fin q, a i.castSucc) * a (Fin.last q) := by
        rw [Fin.prod_univ_castSucc]
      have hReindexed : HasSum (fun x : (∀ i, ιI i) × ι (Fin.last q) => ∏ i : Fin (q + 1), f i ((e x) i))
          (∏ i : Fin (q + 1), a i) := by
        simpa only [hPoint, hTarget] using hPair
      exact (e.hasSum_iff (f := fun x : (∀ i, ι i) => ∏ i, f i (x i))).mp hReindexed

theorem summable_prod_pi_of_summable {r : ℕ} {ι : Fin r → Type u} (b : ∀ v, ι v → ℝ)
    (hb : ∀ v, Summable (b v)) :
    Summable (fun ℓ : (∀ v, ι v) => ∏ v, b v (ℓ v)) := by
  have h := hasSum_pi_prod_of_hasSum_dep ι (fun v ℓ => ((b v ℓ : ℝ) : ℂ))
    (fun v => (((∑' ℓ, b v ℓ : ℝ)) : ℂ))
    (fun v => Complex.hasSum_ofReal.mpr (hb v).hasSum)
  have h2 : Summable (fun ℓ : (∀ v, ι v) => ((∏ v, b v (ℓ v) : ℝ) : ℂ)) := by
    simpa only [Complex.ofReal_prod] using h.summable
  exact Complex.summable_ofReal.mp h2

/-- Generic interchange of a tuple of countable sums with an integral against an integrable
weight: if the factor `φ v` is a countable family with norm bound `b v`, summable and independent of
the integration variable where the weight does not vanish, and sums to `Φ v` there, then the
integral of the weight times the product of the sums is the sum over the tuples of the integrals
of the products. -/
theorem hasSum_integral_mul_prod_of_summable_bound
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {r : ℕ} {ι : Fin r → Type u}
    [∀ v, Countable (ι v)]
    (W : X → ℂ) (hW : Integrable W μ)
    (φ : ∀ v, ι v → X → ℂ) (Φ : Fin r → X → ℂ) (b : ∀ v, ι v → ℝ)
    (hb : ∀ v, Summable (b v))
    (hmeas : ∀ v ℓ, AEStronglyMeasurable (φ v ℓ) μ)
    (hbd : ∀ x, W x ≠ 0 → ∀ v ℓ, ‖φ v ℓ x‖ ≤ b v ℓ)
    (hsum : ∀ x, W x ≠ 0 → ∀ v, HasSum (fun ℓ => φ v ℓ x) (Φ v x)) :
    HasSum (fun ℓ : (∀ v, ι v) => ∫ x, W x * ∏ v, φ v (ℓ v) x ∂μ)
      (∫ x, W x * ∏ v, Φ v x ∂μ) := by
  have hB := summable_prod_pi_of_summable b hb
  have hbound (ℓ : ∀ v, ι v) (x : X) :
      ‖W x * ∏ v, φ v (ℓ v) x‖ ≤ ‖W x‖ * ∏ v, b v (ℓ v) := by
    by_cases hx : W x = 0
    · simp [hx]
    · rw [norm_mul, norm_prod]
      refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        fun v _ => hbd x hx v (ℓ v)) (norm_nonneg _)
  have hint (ℓ : ∀ v, ι v) : Integrable (fun x => W x * ∏ v, φ v (ℓ v) x) μ := by
    refine Integrable.mono' (hW.norm.mul_const (∏ v, b v (ℓ v)))
      (hW.aestronglyMeasurable.mul (Finset.aestronglyMeasurable_fun_prod _ fun v _ => hmeas v (ℓ v)))
      (Filter.Eventually.of_forall (hbound ℓ))
  have hnorm (ℓ : ∀ v, ι v) :
      ∫ x, ‖W x * ∏ v, φ v (ℓ v) x‖ ∂μ ≤ (∏ v, b v (ℓ v)) * ∫ x, ‖W x‖ ∂μ := by
    calc ∫ x, ‖W x * ∏ v, φ v (ℓ v) x‖ ∂μ ≤ ∫ x, ‖W x‖ * ∏ v, b v (ℓ v) ∂μ :=
          integral_mono (hint ℓ).norm (hW.norm.mul_const _) (hbound ℓ)
      _ = _ := by rw [integral_mul_const, mul_comm]
  have hsumm : Summable (fun ℓ : (∀ v, ι v) => ∫ x, ‖W x * ∏ v, φ v (ℓ v) x‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun ℓ => integral_nonneg fun x => norm_nonneg _) hnorm
      (hB.mul_right _)
  have h := hasSum_integral_of_summable_integral_norm hint hsumm
  have hpt (x : X) : ∑' ℓ : (∀ v, ι v), W x * ∏ v, φ v (ℓ v) x = W x * ∏ v, Φ v x := by
    by_cases hx : W x = 0
    · simp [hx]
    · exact ((hasSum_pi_prod_of_hasSum_dep ι (fun v ℓ => φ v ℓ x) (fun v => Φ v x)
        (hsum x hx)).mul_left (W x)).tsum_eq
  simpa only [hpt] using h

end TiltedIsing.Impl.Reference.Packet7R1
