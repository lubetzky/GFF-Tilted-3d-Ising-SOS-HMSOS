-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesInteractionAnalytic

public import TiltedIsing.Impl.RG.BulkFirstStepTaylorInputs
import Mathlib.Tactic

/-! # Taylor coefficients of the actual window cumulants

Theorem 5.13 [`thm:bulk-first-step`]; the proof of Theorem 5.13 [`thm:bulk-first-step`]. The bare Berezin cumulant retains
its original complex coefficient, word signs and logarithmic factorial.
Its source Taylor coefficients are expanded and absolutely summed
before any cancellation among input tuples.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Lozenge Grassmann Dimers

/-- A physical source Taylor coefficient of one actual normalized
window cumulant, including its original 1/n! logarithmic factor. -/
noncomputable def firstBulkWindowTaylorTerm
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (twist : Fin 3 → ℂ) (J : Finset FirstSourceEdge) (window : Finset HexVertex)
    (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J))
    (U : Finset (Fin (2*d))) (m : FirstBulkSourceMultiIndex) : ℂ :=
  (firstBulkTupleTaylorCoefficient (firstSourceFiniteInputMap J ∘ i.2) m : ℂ) *
    firstSourceInteractionWindowCoefficient L T D ζ radius c site J
      (firstSourceBareCoefficient Q D.weights twist J ∘ firstSourceFiniteInputMap J) window i U

/-- The expansion evaluates to the actual mixed source window cumulant
on the physical common-source specialization. Interaction and pure
source factors at the same edge use the same variable. -/
theorem firstBulkWindowTaylorTerm_evaluate_hasSum
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (twist : Fin 3 → ℂ) (J : Finset FirstSourceEdge) (window : Finset HexVertex)
    (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J))
    (U : Finset (Fin (2*d))) (A : FirstSourceEdge → ℂ) :
    HasSum (fun m => firstBulkWindowTaylorTerm Q L T D ζ radius c site twist J window i U m *
      firstBulkSourceMonomial A m)
      (firstSourceInteractionWindowCoefficient L T D ζ radius c site J
        (firstSourceCombinedCoefficient Q D.weights twist (A ∘ firstBulkPhysicalEdge) J A ∘
          firstSourceFiniteInputMap J) window i U) := by
  rw [firstSourceInteractionWindow_eq_bare_factors]
  have h := (firstBulkTupleTaylorCoefficient_evaluate_hasSum
    (firstSourceFiniteInputMap J ∘ i.2) A).mul_right
      (firstSourceInteractionWindowCoefficient L T D ζ radius c site J
        (firstSourceBareCoefficient Q D.weights twist J ∘ firstSourceFiniteInputMap J) window i U)
  convert h using 1
  · funext m
    simp only [firstBulkWindowTaylorTerm]
    ring
  · rfl

/-- Exact absolute Taylor envelope for one actual complex Gaussian
cumulant. It is its positive-source norm, with no loss of the pure
source gain and no appeal to cancellation between cumulants. -/
theorem firstBulkWindowTaylorTerm_absolute_hasSum
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (twist : Fin 3 → ℂ) (J : Finset FirstSourceEdge) (window : Finset HexVertex)
    (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J))
    (U : Finset (Fin (2*d))) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    HasSum (fun m => ‖firstBulkWindowTaylorTerm Q L T D ζ radius c site twist J window i U m‖ *
      ρ^firstBulkSourceDegree m)
      ‖firstSourceInteractionWindowCoefficient L T D ζ radius c site J
        (firstSourceCombinedCoefficient Q D.weights twist (fun _ => (ρ : ℂ)) J
          (fun _ => (ρ : ℂ)) ∘ firstSourceFiniteInputMap J) window i U‖ := by
  rw [firstSourceInteractionWindow_constant_norm Q L T D ζ radius c ρ hρ site twist J window i U]
  have h := (firstBulkTupleTaylorCoefficient_hasSum (firstSourceFiniteInputMap J ∘ i.2) ρ hρ).mul_left
      ‖firstSourceInteractionWindowCoefficient L T D ζ radius c site J
        (firstSourceBareCoefficient Q D.weights twist J ∘ firstSourceFiniteInputMap J) window i U‖
  convert h using 1
  · funext m
    simp only [firstBulkWindowTaylorTerm,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      firstBulkTupleTaylorCoefficient,abs_of_nonneg (firstBulkTaylorCoefficient_nonneg _ _ _)]
    ring
  · rfl

/-- A genuine double absolute sum over original tuples and physical
source multi-indices follows from the already-proved positive-source
cumulant convergence. This permits all later Taylor regroupings. -/
theorem firstBulkWindowTaylorTerm_double_summable
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (twist : Fin 3 → ℂ) (J : Finset FirstSourceEdge) (window : Finset HexVertex)
    (U : Finset (Fin (2*d))) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hs : Summable (fun i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J) =>
      ‖firstSourceInteractionWindowCoefficient L T D ζ radius c site J
        (firstSourceCombinedCoefficient Q D.weights twist (fun _ => (ρ : ℂ)) J
          (fun _ => (ρ : ℂ)) ∘ firstSourceFiniteInputMap J) window i U‖)) :
    Summable (fun im : FirstTreeInputTupleIndex (FirstSourceFiniteInput J) × FirstBulkSourceMultiIndex =>
      ‖firstBulkWindowTaylorTerm Q L T D ζ radius c site twist J window im.1 U im.2‖ *
        ρ^firstBulkSourceDegree im.2) := by
  apply (summable_prod_of_nonneg (fun im => mul_nonneg (norm_nonneg _) (pow_nonneg hρ _))).mpr
  refine ⟨fun i => (firstBulkWindowTaylorTerm_absolute_hasSum Q L T D ζ radius c site twist J window i U ρ hρ).summable,?_⟩
  simpa only [(firstBulkWindowTaylorTerm_absolute_hasSum Q L T D ζ radius c site twist J window _ U ρ hρ).tsum_eq]
    using hs

end TiltedIsing.Impl.RG
