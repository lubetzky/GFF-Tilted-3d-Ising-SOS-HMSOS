-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepWindowTails
public import TiltedIsing.Impl.RG.FirstSourcesNodeDefs
import Mathlib.Tactic

/-! # Physical input windows and the actual finite-window kernel

The window restriction of Theorem 5.13 [`thm:bulk-first-step`]; the proof of Theorem 5.13 [`thm:bulk-first-step`] restricts all
interaction pattern supports. Pure sources and external convolution legs may leave the window.
The coefficient identity below links the resulting global-support kernel
to the actual finite-window Gaussian connected coefficients.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers

/-- The finite union of the INTERACTION supports in a connected tuple
(Theorem 5.13 [`thm:bulk-first-step`]; the proof of Theorem 5.13 [`thm:bulk-first-step`]). -/
noncomputable def firstBulkInputFootprint {P : Type*}
    (input : P → FirstSourceCombinedInput) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (i : FirstTreeInputTupleIndex P) : Finset HexVertex :=
  Finset.univ.biUnion (fun v => match input (i.2 v) with
    | .inl p => firstTreePatchSupport (firstTreeCanonicalInputData L T p).2.2
    | .inr _ => ∅)

theorem firstBulkInputFootprint_subset_iff {P : Type*}
    (input : P → FirstSourceCombinedInput) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (i : FirstTreeInputTupleIndex P) (window : Finset HexVertex) :
    firstBulkInputFootprint input L T i ⊆ window ↔
      ∀ v, (match input (i.2 v) with
        | .inl p => firstTreePatchSupport (firstTreeCanonicalInputData L T p).2.2 ⊆ window
        | .inr _ => True) := by
  simp only [firstBulkInputFootprint,Finset.biUnion_subset,Finset.mem_univ,forall_const]
  apply forall_congr'
  intro v
  cases input (i.2 v) <;> simp

/-- The finite-window effective kernel, summed on global external
supports with the original complex connected coefficients. -/
noncomputable def firstBulkFiniteWindowEffectiveKernel {P : Type*}
    (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (sites : ℕ ≃ (ℤ × ℤ))
    (window : Finset HexVertex) : Finset FieldOccurrence → ℂ :=
  firstBulkRestrictedKernel (firstBulkInputFootprint input L T)
    (firstSourceGlobalCoefficient input coefficient L T D ζ radius 1 sites) window

/-- In every containing external-output window the kernel is exactly
the actual finite-input-window connected series, not an independently
defined candidate with the same bound. -/
theorem firstBulkFiniteWindowEffectiveKernel_eq_window
    (J : Finset FirstSourceEdge) (coefficient : FirstSourceFiniteInput J → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (sites : ℕ ≃ (ℤ × ℤ))
    (window : Finset HexVertex) (n : ℕ) (S : Finset FieldOccurrence)
    (hS : S ⊆ firstTreeWindowSupport sites n) :
    firstBulkFiniteWindowEffectiveKernel (firstSourceFiniteInputMap J) coefficient L T D ζ radius sites window S =
      ∑' i, firstSourceInteractionWindowCoefficient L T D ζ radius 1
        (firstTreeWindowSite sites n) J coefficient window i (firstTreeWindowLabels sites n S) := by
  apply tsum_congr
  intro i
  have hcond : firstBulkInputFootprint (firstSourceFiniteInputMap J) L T i ⊆ window ↔
      ∀ v, i.2 v ∈ firstSourceInteractionWindowInputSet L T J window := by
    rw [firstBulkInputFootprint_subset_iff]
    apply forall_congr'
    intro v
    cases i.2 v <;> rfl
  have hvalue := firstSourceGlobalCoefficient_eq_window (firstSourceFiniteInputMap J)
    coefficient L T D ζ radius 1 sites n i S hS
  simp only [firstSourceGlobalWindowCoefficient,firstSourceCombinedSeriesTerm_coordinate] at hvalue
  unfold firstBulkRestrictedSummand firstSourceInteractionWindowCoefficient
  simp only [hcond,hvalue]

/-- The complete zero-source kernel-summation conclusion at fixed data
(the proof of Theorem 5.13 [`thm:bulk-first-step`]). It includes actual finite-input-window anchored norms,
as well as the extensive scalar and Gaussian coordinate identities in
`FirstSourcesAt`. -/
def FirstBulkKernelSummationAt
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (c a : {x : ℝ // 0 < x})
    (δ : ℝ≥0∞) (twist : Fin 3 → ℂ) : Prop :=
  FirstSourcesAt Q L T D ζ radius c a 0 δ twist ∧
    ∀ (J : Finset FirstSourceEdge) (A : (HexVertex × HexVertex) → ℂ) (Afree : FirstSourceEdge → ℂ),
      (∀ e, ‖A e‖ ≤ 0) → (∀ e ∈ J, ‖Afree e‖ ≤ 0) →
      ∀ (sites : ℕ ≃ (ℤ × ℤ)) (window : Finset HexVertex),
        anchoredKernelNorm (firstBulkFiniteWindowEffectiveKernel (firstSourceFiniteInputMap J)
          (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J)
          L T D ζ radius sites window) a c ≤ δ

/-- The absolute global cumulant majorant controls every physical input
restriction uniformly, and the preceding coefficient identity supplies
its actual finite-window interpretation. -/
theorem firstBulkKernelSummationAt_of_firstSourcesAt
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (c a : {x : ℝ // 0 < x})
    (δ : ℝ≥0∞) (twist : Fin 3 → ℂ)
    (h : FirstSourcesAt Q L T D ζ radius c a 0 δ twist) :
    FirstBulkKernelSummationAt Q L T D ζ radius c a δ twist := by
  refine ⟨h,?_⟩
  intro J A Afree hA hfree sites window
  exact firstBulkRestrictedKernel_norm_le_of_absolute_bound _ _ a c δ
    ((h.1.1 J A Afree hA hfree).1 sites).1 window

/-- The actual finite-input-window effective kernels converge in the
weighted sum at each fixed output root. The finite absolute bound is
the one supplied by the proved first-step kernel/source estimates. -/
theorem firstBulkFiniteWindowEffectiveKernel_anchored_tendsto_of_firstSourcesAt
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius R : ℝ) (c a : {x : ℝ // 0 < x})
    (δ : ℝ≥0∞) (hδ : δ ≠ ∞) (twist : Fin 3 → ℂ)
    (h : FirstSourcesAt Q L T D ζ radius c a R δ twist)
    (J : Finset FirstSourceEdge) (A : (HexVertex × HexVertex) → ℂ) (Afree : FirstSourceEdge → ℂ)
    (hA : ∀ e, ‖A e‖ ≤ R) (hfree : ∀ e ∈ J, ‖Afree e‖ ≤ R)
    (sites : ℕ ≃ (ℤ × ℤ)) (root : FieldOccurrence) :
    let input := firstSourceFiniteInputMap J
    let coefficient := firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ input
    Filter.Tendsto (fun window : Finset HexVertex => ∑' S : Finset FieldOccurrence,
      if root ∈ S then
        ‖firstBulkFiniteWindowEffectiveKernel input coefficient L T D ζ radius sites window S -
          firstSourceEffectiveKernel input coefficient L T D ζ radius sites S‖ *
          c.val^S.card*Real.exp (a.val*anchoredTreeLength S) else 0)
      Filter.atTop (nhds 0) := by
  exact firstBulkRestrictedKernel_anchored_tendsto_of_absolute_bound _ _ a c root δ hδ
    (((h.1.1 J A Afree hA hfree).1 sites).1 root)

end TiltedIsing.Impl.RG
