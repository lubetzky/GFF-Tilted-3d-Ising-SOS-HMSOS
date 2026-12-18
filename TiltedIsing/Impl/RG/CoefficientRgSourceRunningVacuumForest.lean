-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceAction
import TiltedIsing.Impl.RG.JetKernelOneStepNormalizedContraction

/-! # Signed rows of the running source-only shell -/

public section

namespace TiltedIsing.Impl.RG

/-- The signed field-free row at fixed Wick labels and positions.
The BBF coefficient uses the same selected occurrences and shell pairing
as the running source action (the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
@[expose] noncomputable def sourceRGVacuumForestRow {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) {r : ℕ} (d : SourceRGVacuumColorDatum r)
    (K : Fin r → SourceRGRawKernel) :=
  fun z =>
    jetKernelOneStepInputProduct d.family (sourceRGRawMaskedInput d.family d.mask K)
        (jetKernelOneStepOccurrences z (fun i => (Fin.cast d.vacuum i).elim0)
          (fun i => (Fin.cast d.vacuum i).elim0)) *
      gaussianMarkedTreeCoefficient d.family id id (renormalizedExternalVectors _)
        (jetKernelOneStepCovariance g.value z) (renormalizedExternalMonomial _)

private theorem alternating_empty {L X : Type*} {n : ℕ}
    (K : (Fin n → L) → (Fin n → X) → ℂ) (h : n = 0)
    (α : Fin n → L) (x : Fin n → X) :
    jetKernelOneStepAlternating K α x = K α x := by
  subst n
  classical
  unfold jetKernelOneStepAlternating
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 0))]
  · simp
  · intro π _ hπ
    exact (hπ (Subsingleton.elim _ _)).elim
  · simp

/-- At the field-free output the exterior alternation is the identity.
Each datum is its signed BBF sum with the input factorial conversion
unchanged. This replaces the Wick coefficient at each internal tuple
before taking its sum. -/
theorem sourceRGVacuumContraction_eq_forest {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) {r : ℕ} (d : SourceRGVacuumColorDatum r)
    (K : Fin r → SourceRGRawKernel) :
    sourceRGVacuumContraction g r d K =
      jetKernelOneStepDatumNormalization d.family * ∑' z, sourceRGVacuumForestRow g d K z := by
  letI : Nonempty (Fin r) := ⟨⟨0, d.arity_pos⟩⟩
  have heven (i : Fin r) : Even (d.family.words i).length := d.length i ▸ d.even i
  unfold sourceRGVacuumContraction jetKernelOneStepAlternatingContraction
  rw [alternating_empty _ d.vacuum, jetKernelOneStepNormalizedContraction_eq_forest _ heven]
  rfl

/-- The running source-only term at every shell of the prescribed
sampled ordinary member has the signed forest representation with one
or more source-dependent input slots. The shell pairing, normalization
history and initial sourced endpoint are precisely those of the
running recursion. The order of its infinite sums is preserved
(the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem sourceRGSourceOnlyScaleTerm_eq_forest (D : AdaptedInfraredCutoffData)
    (shells : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
    (V₀ : JetKernel D.shell.p) {F : Finset CoefficientRgEdge}
    (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel) (j : ℕ)
    (A : CoefficientRgFiniteSource F) :
    let g := sourceRGPairing D shells j
    let V := (sourceRGSourceFreeInput D shells H V₀ j).value
    let δ := sourceRGSourceFieldDifference D shells H V₀ δ₀ j A
    sourceRGSourceOnlyScaleTerm D shells H V₀ δ₀ j A =
      ∑' r : ℕ, ∑' d : SourceRGVacuumColorDatum (r + 1),
        (Nat.factorial (r + 1) : ℂ)⁻¹ *
          ∑ M ∈ (Finset.univ : Finset (Finset (Fin (r + 1)))).filter Finset.Nonempty,
            jetKernelOneStepDatumNormalization d.family *
              ∑' z, sourceRGVacuumForestRow g d (fun i => if i ∈ M then δ else V) z := by
  simp only [sourceRGSourceOnlyScaleTerm, sourceRGSourceOnlyIncrement,
    sourceRGVacuumContraction_eq_forest]

end TiltedIsing.Impl.RG

end
