-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepKernelTranslation
public import TiltedIsing.Impl.RG.FirstSourcesGlobalConvergence
public import TiltedIsing.Impl.RG.FirstSourcesSupportAggregation
import Mathlib.Tactic

/-! # Identifying the zero-source kernel with the canonical family

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. At zero source, with the empty finite source set, the
mixed-input carrier is bijective to the canonical thin/fat carrier.
This identifies the actual kernels, not just their absolute bounds.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Lozenge Grassmann

/-- Removing the empty free-source summand preserves all interaction
vertices, including their thin/fat labels. -/
def firstBulkZeroSourceInputEquiv : FirstTreeCanonicalInput ≃ FirstSourceFiniteInput ∅ where
  toFun := Sum.inl
  invFun := Sum.elim id (fun e => False.elim (Finset.notMem_empty _ e.property))
  left_inv _ := rfl
  right_inv p := by
    cases p with
    | inl p => rfl
    | inr e => exact False.elim (Finset.notMem_empty _ e.property)

def firstBulkZeroSourceTupleEquiv : FirstTreeInputTupleIndex FirstTreeCanonicalInput ≃
    FirstTreeInputTupleIndex (FirstSourceFiniteInput ∅) :=
  Equiv.sigmaCongrRight (fun _ => Equiv.piCongrRight (fun _ => firstBulkZeroSourceInputEquiv))

theorem firstBulkZeroSourceSeriesTerm_eq
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    {d : ℕ} (site : Fin d → HexCoord)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :
    firstSourceCombinedSeriesTerm (firstSourceFiniteInputMap ∅)
      (firstSourceCombinedCoefficient Q D.weights twist 0 ∅ 0 ∘ firstSourceFiniteInputMap ∅)
      L T D ζ radius c site (firstBulkZeroSourceTupleEquiv i) =
      firstTreeCanonicalSourceSeriesTerm Q L T D twist ζ radius c site i := by
  change (((i.1+1).factorial : ℂ)⁻¹) •
    firstSourceCombinedCumulant L T D ζ radius c site
      (fun v => Sum.inl (i.2 v))
      (fun v => firstSourceCombinedCoefficient Q D.weights twist 0 ∅ 0 (Sum.inl (i.2 v))) = _
  simp only [firstTreeCanonicalSourceSeriesTerm,firstSourceCombinedCumulant,
    firstTreeCanonicalSourceCumulant,firstSourceCombinedData,firstSourceCombinedWord,
    firstSourceCombinedCoefficient,rgPlanarPatternSourceMultiplier,Pi.zero_apply,
    Complex.exp_zero,Finset.prod_const_one,one_mul]
  rfl

theorem firstBulkZeroSourceGlobalCoefficient_eq
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    (sites : ℕ ≃ HexCoord) (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput)
    (S : Finset FieldOccurrence) :
    firstSourceGlobalCoefficient (firstSourceFiniteInputMap ∅)
      (firstSourceCombinedCoefficient Q D.weights twist 0 ∅ 0 ∘ firstSourceFiniteInputMap ∅)
      L T D ζ radius c sites (firstBulkZeroSourceTupleEquiv i) S =
      firstTreeSourceGlobalCoefficient Q L T D twist ζ radius c sites i S := by
  simp only [firstSourceGlobalCoefficient,firstTreeSourceGlobalCoefficient,
    firstSourceGlobalWindowCoefficient,firstTreeSourceWindowCoefficient,
    firstBulkZeroSourceSeriesTerm_eq]

/-- The zero-source mixed kernel is exactly the canonical signed kernel
whose translation covariance was proved from the original coefficients. -/
theorem firstBulkZeroSourceEffectiveKernel_eq
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius : ℝ)
    (sites : ℕ ≃ HexCoord) (S : Finset FieldOccurrence) :
    firstSourceEffectiveKernel (firstSourceFiniteInputMap ∅)
      (firstSourceCombinedCoefficient Q D.weights twist 0 ∅ 0 ∘ firstSourceFiniteInputMap ∅)
      L T D ζ radius sites S =
      firstTreeSourceEffectiveKernel Q L T D twist ζ radius sites S := by
  unfold firstSourceEffectiveKernel firstTreeSourceEffectiveKernel firstTreeEffectiveKernel
  rw [← firstBulkZeroSourceTupleEquiv.tsum_eq]
  apply tsum_congr
  intro i
  exact firstBulkZeroSourceGlobalCoefficient_eq Q L T D twist ζ radius 1 sites i S

end TiltedIsing.Impl.RG
