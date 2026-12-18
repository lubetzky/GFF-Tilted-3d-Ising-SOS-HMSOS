-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledRecursion
public import TiltedIsing.Impl.RG.JetKernelCanonicalFlow
public import TiltedIsing.Impl.RG.JetKernelOneStepColorOperators
public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalSelf
public import TiltedIsing.Impl.RG.CoefficientRgBulkSourceCarrier

import Mathlib.Tactic

/-!
# The source-dependent effective action and the source-only scale terms

§5.5.1 [`sec:bulk-sources`]: "Let `S_UV(A)` be the
source-dependent constant from the first integration, with its value at zero
subtracted. At infrared step `j`, write the extracted source-only term as
`S_j(A) = Σ_{m≥1} Σ_{e₁,…,e_m} W_{j,m}(e₁,…,e_m) ∏ A(eᵢ)`." The source-only
terms are "extracted into the logarithm of the generating function at each
step" (Lemma 5.30 [`lem:source-endpoints-localization`]), and
`S_∞(A) = S_UV(A) + Σ_j S_j(A)` (Theorem 5.34 [`thm:bulk-source-functional`]).

This file defines these objects from the actual integration step of the
source-free flow (`sourceRGGaussianStep`, `coefficientRgSampledIntegratedKernel`).

* A finitely supported source breaks translation invariance, so the field part
  of the source-dependent action at a fixed source vector `A` is a raw kernel
  (`SourceRGRawKernel`, the values of a `JetKernel` without its translation
  law). The Gaussian step is extended to raw kernels by the same canonical
  operators (`sourceRGRawGaussianStep`); on actual jet kernels it is the
  existing step (`sourceRGRawGaussianStep_jetKernel`).
* The connected field-free output of one Gaussian step is the contraction of
  the same canonical color data with every occurrence contracted
  (`SourceRGVacuumColorDatum`, `sourceRGVacuumContraction`). In infinite
  volume the field-free contraction of the translation-invariant source-free
  action is extensive; the source-only term keeps exactly the connected
  diagrams with at least one source-dependent vertex
  (`sourceRGSourceOnlyIncrement`). In every finite volume this is the
  difference of the connected field-free contractions at `A` and at `0`, by
  multilinearity of the contraction in its inputs.
* The source-dependent part of the field action, `V_j(A) − V_j(0)`, is integrated
  in full at every step and then normalized with the prescribed field ratio;
  the source-free part follows the prescribed-history recursion
  `coefficientRgSampledIntegratedKernel` unchanged (`sourceRGSourceFieldDifference`).
* `sourceRGSourceOnlyScaleTerm j A = S_j(A)` and the action
  `sourceRGSourceActionAt` with its accumulated source-only scalar
  `S_UV + Σ_{k<j} S_k`.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Classical

/-! ## Raw kernels and the raw Gaussian step -/

/-- The field part of a source-dependent action at a fixed source vector: the
values of a jet kernel on jet legs and lattice positions. There is no
translation law, because a finitely supported source breaks it. -/
abbrev SourceRGRawKernel := (n : ℕ) → (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ

/-- Pointwise sum of raw kernels. -/
def sourceRGRawAdd (K L : SourceRGRawKernel) : SourceRGRawKernel :=
  fun n a x => K n a x + L n a x

/-- Pointwise difference of raw kernels. -/
def sourceRGRawSub (K L : SourceRGRawKernel) : SourceRGRawKernel :=
  fun n a x => K n a x - L n a x

/-- The field normalization `ψ ↦ ζ^{1/2} ψ` on raw kernels, as
`JetKernel.normalize`. -/
noncomputable def sourceRGRawNormalize (ζ : ℂ) (K : SourceRGRawKernel) : SourceRGRawKernel :=
  fun n a x => ζ⁻¹ ^ (n / 2) * K n a x

/-- Restrict a complete raw input word to a label sector, as
`jetKernelOneStepMaskedInput`. -/
noncomputable def sourceRGRawMaskedInput {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (mask : (i : Fin r) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin r → SourceRGRawKernel) (i : Fin r)
    (α : Fin (a.words i).length → JetLeg) (x : Fin (a.words i).length → ℤ × ℤ) : ℂ :=
  if mask i α then K i (a.words i).length α x else 0

/-- Place an output of fixed degree in its sector, as `JetKernel.oneStepSector`. -/
noncomputable def sourceRGRawSector {n : ℕ}
    (F : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ) : SourceRGRawKernel :=
  fun k a x => if h : k = n then F (h ▸ a) (h ▸ x) else 0

/-- The canonical color contraction of `JetKernel.oneStepColorContraction` on
raw inputs. -/
noncomputable def sourceRGRawColorContraction {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (r : ℕ) (d : JetKernelOneStepColorDatum r)
    (K : Fin r → SourceRGRawKernel) : SourceRGRawKernel :=
  sourceRGRawSector (jetKernelOneStepAlternatingContraction d.family g.value
    (sourceRGRawMaskedInput d.family d.mask K))

/-- **One Gaussian step on raw kernels**: the no-contraction term, the
contracted one-input part over the canonical self indices, and the part with
at least two inputs with its `1/r!` factor — the operator
`JetKernelIntegration.integration` of `jetKernelCanonicalIntegration` applied to a raw kernel. -/
noncomputable def sourceRGRawGaussianStep {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (V : SourceRGRawKernel) : SourceRGRawKernel :=
  fun n a x =>
    (V n a x + ∑' z : JetKernelOneStepCanonicalSelfIndex,
        sourceRGRawColorContraction g 1 z.datum (fun _ => V) n a x) +
      ∑' r : ℕ, ∑' d : JetKernelOneStepColorDatum (r + 2),
        (Nat.factorial (r + 2) : ℂ)⁻¹ * sourceRGRawColorContraction g (r + 2) d (fun _ => V) n a x

/-- The shell pairing integrated at step `j` by `sourceRGIntegration`. -/
noncomputable def sourceRGPairing (D : AdaptedInfraredCutoffData)
    (shells : SourceRGNormalizedShells) (j : ℕ) : JetKernelOneStepPairingData D.shell.p :=
  jetKernelOneStepShellPairingData D.shell.p
    (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (shells j w)))

/-- **The raw step extends the actual step.** On a jet kernel, the raw Gaussian
step with the step-`j` shell pairing is the value of `sourceRGGaussianStep`. -/
theorem sourceRGRawGaussianStep_jetKernel (D : AdaptedInfraredCutoffData)
    (shells : SourceRGNormalizedShells) (j : ℕ) (V : JetKernel D.shell.p) :
    sourceRGRawGaussianStep (sourceRGPairing D shells j) V.value =
      (sourceRGGaussianStep D shells j V).value := by
  funext n a x
  rfl

/-! ## The connected field-free contraction -/

/-- A field-free canonical color datum: the data of `JetKernelOneStepColorDatum`
with every occurrence contracted (no external occurrence). -/
structure SourceRGVacuumColorDatum (r : ℕ) where
  arity_pos : 0 < r
  degree : Fin r → ℕ
  retained : Fin r → ℕ
  selection : JetKernelOneStepSelections (fun i => degree i + 2) retained
  color : (i : Fin r) → Fin (degree i + 2) → Bool
  balanced :
    firstTreeRoleCount (jetKernelOneStepInputRole selection
      (fun i j => jetKernelOneStepColorRepresentative (color i j))) .fastWhite =
    firstTreeRoleCount (jetKernelOneStepInputRole selection
      (fun i j => jetKernelOneStepColorRepresentative (color i j))) .fastBlack
  vacuum :
    firstTreeRoleCount (jetKernelOneStepInputRole selection
      (fun i j => jetKernelOneStepColorRepresentative (color i j))) .external = 0
  even : ∀ i, Even (degree i + 2)

/-- The occurrence family of a field-free datum. -/
noncomputable def SourceRGVacuumColorDatum.family {r : ℕ} (d : SourceRGVacuumColorDatum r) :=
  jetKernelOneStepColorFamily d.selection
    (fun i j => jetKernelOneStepColorRepresentative (d.color i j)) d.balanced

/-- The family retains each original complete degree. -/
theorem SourceRGVacuumColorDatum.length {r : ℕ} (d : SourceRGVacuumColorDatum r) (i : Fin r) :
    (d.family.words i).length = d.degree i + 2 :=
  jetKernelOneStepColorFamily_length _ _ _ i

/-- The color sector of each input occurrence. -/
def SourceRGVacuumColorDatum.mask {r : ℕ} (d : SourceRGVacuumColorDatum r) (i : Fin r)
    (α : Fin (d.family.words i).length → JetLeg) : Prop :=
  ∀ j, ((α j).1.val % 2 = 0 ↔ d.color i (Fin.cast (d.length i) j) = true)

/-- **The connected field-free Gaussian contraction** of `r` raw inputs for a
field-free datum: the canonical signed normalized contraction
`jetKernelOneStepAlternatingContraction` evaluated on the empty external
word. -/
noncomputable def sourceRGVacuumContraction {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (r : ℕ) (d : SourceRGVacuumColorDatum r)
    (K : Fin r → SourceRGRawKernel) : ℂ :=
  jetKernelOneStepAlternatingContraction d.family g.value
    (sourceRGRawMaskedInput d.family d.mask K)
    (fun i => (Fin.cast d.vacuum i).elim0) (fun i => (Fin.cast d.vacuum i).elim0)

/-- **The extracted source-only term of one Gaussian step.** For the source-free
input `V` and the source-dependent part `δ` of the input, the connected
field-free contraction of `V + δ` with its value at `δ = 0` removed: every
`r ≥ 1` and field-free datum, with the `1/r!` factor, summed over the nonempty
sets `M` of input slots that carry `δ` (the others carry `V`). -/
noncomputable def sourceRGSourceOnlyIncrement {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (V δ : SourceRGRawKernel) : ℂ :=
  ∑' r : ℕ, ∑' d : SourceRGVacuumColorDatum (r + 1),
    (Nat.factorial (r + 1) : ℂ)⁻¹ *
      ∑ M ∈ (Finset.univ : Finset (Finset (Fin (r + 1)))).filter Finset.Nonempty,
        sourceRGVacuumContraction g (r + 1) d (fun i => if i ∈ M then δ else V)

/-- A field-free contraction with a vanishing input in some slot vanishes. -/
theorem sourceRGVacuumContraction_eq_zero_of_slot {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (r : ℕ) (d : SourceRGVacuumColorDatum r)
    (K : Fin r → SourceRGRawKernel) (i₀ : Fin r) (h : K i₀ = fun _ _ _ => 0) :
    sourceRGVacuumContraction g r d K = 0 := by
  have hz : ∀ (y : Fin (d.family.words i₀).length → JetLeg)
      (z : Fin (d.family.words i₀).length → ℤ × ℤ),
      sourceRGRawMaskedInput d.family d.mask K i₀ y z = 0 := by
    intro y z
    simp [sourceRGRawMaskedInput, h]
  have hprod : ∀ y, jetKernelOneStepInputProduct d.family
      (sourceRGRawMaskedInput d.family d.mask K) y = 0 := by
    intro y
    unfold jetKernelOneStepInputProduct
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (hz _ _)
  unfold sourceRGVacuumContraction jetKernelOneStepAlternatingContraction
    jetKernelOneStepAlternating jetKernelOneStepNormalizedContraction
    jetKernelOneStepContraction
  simp [hprod]

/-- The source-only increment vanishes when the source-dependent part does. -/
theorem sourceRGSourceOnlyIncrement_zero {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (V : SourceRGRawKernel) :
    sourceRGSourceOnlyIncrement g V (fun _ _ _ => 0) = 0 := by
  unfold sourceRGSourceOnlyIncrement
  have hterm : ∀ (r : ℕ) (d : SourceRGVacuumColorDatum (r + 1)) (M : Finset (Fin (r + 1))),
      M.Nonempty → sourceRGVacuumContraction g (r + 1) d
        (fun i => if i ∈ M then (fun _ _ _ => 0) else V) = 0 := by
    rintro r d M ⟨i₀, hi₀⟩
    exact sourceRGVacuumContraction_eq_zero_of_slot g (r + 1) d _ i₀ (by simp [hi₀])
  have hsum : ∀ (r : ℕ) (d : SourceRGVacuumColorDatum (r + 1)),
      (∑ M ∈ (Finset.univ : Finset (Finset (Fin (r + 1)))).filter Finset.Nonempty,
        sourceRGVacuumContraction g (r + 1) d
          (fun i => if i ∈ M then (fun _ _ _ => 0) else V)) = 0 := by
    intro r d
    refine Finset.sum_eq_zero fun M hM => hterm r d M (Finset.mem_filter.mp hM).2
  simp [hsum]

/-! ## The source-dependent recursion -/

/-- For literal-recursion diagnostics, the input at step `j` by the prescribed-history
recursion: the prescribed local part plus the actual remainder
(`sourceRGIntegratedKernel`). -/
noncomputable def sourceRGLiteralSourceFreeInput (D : AdaptedInfraredCutoffData)
    (shells : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
    (V₀ : JetKernel D.shell.p) (j : ℕ) : JetKernel D.shell.p :=
  (JetKernel.localize D.shell.p (infraredScale D.shell j) (H.localCoefficients j)).add
    (sourceRGRemainder (infraredScale D.shell j) (sourceRGIntegratedKernel D shells H V₀ j))

/-- The literal recursion is the normalized step on its diagnostic input. -/
theorem sourceRGLiteralIntegratedKernel_succ (D : AdaptedInfraredCutoffData)
    (shells : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
    (V₀ : JetKernel D.shell.p) (j : ℕ) :
    sourceRGIntegratedKernel D shells H V₀ (j + 1) =
      (sourceRGGaussianStep D shells j (sourceRGLiteralSourceFreeInput D shells H V₀ j)).normalize
        (H.normalization j) :=
  rfl

/-- The source-free input at this step uses the prescribed local coefficients
and the trimmed remainder of the same sampled flow. -/
noncomputable def sourceRGSourceFreeInput (D : AdaptedInfraredCutoffData)
    (shells : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
    (V₀ : JetKernel D.shell.p) (j : ℕ) : JetKernel D.shell.p :=
  sourceRGSampledSourceFreeInput D shells H V₀ j

/-- The sampled recursion integrates the prescribed source-free input. -/
theorem sourceRGIntegratedKernel_succ (D : AdaptedInfraredCutoffData)
    (shells : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
    (V₀ : JetKernel D.shell.p) (j : ℕ) :
    coefficientRgSampledIntegratedKernel D shells H V₀ (j + 1) =
      (sourceRGGaussianStep D shells j (sourceRGSourceFreeInput D shells H V₀ j)).normalize
        (H.normalization j) :=
  coefficientRgSampledIntegratedKernel_succ D shells H V₀ j

/-- **The source-dependent part of the field action**, `V_j(A) − V_j(0)`. At
step `0` it is the source-dependent part `δ₀(A)` of the first-step kernel. At
each later step the full input `V_j^in(0) + δ_j(A)` is integrated by the step-`j`
Gaussian step, the step of the source-free input is subtracted, and the field
ratio of the history is applied. -/
noncomputable def sourceRGSourceFieldDifference (D : AdaptedInfraredCutoffData)
    (shells : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
    (V₀ : JetKernel D.shell.p) {F : Finset CoefficientRgEdge}
    (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel) :
    ℕ → CoefficientRgFiniteSource F → SourceRGRawKernel
  | 0 => δ₀
  | j + 1 => fun A =>
    sourceRGRawNormalize (H.normalization j)
      (sourceRGRawSub
        (sourceRGRawGaussianStep (sourceRGPairing D shells j)
          (sourceRGRawAdd (sourceRGSourceFreeInput D shells H V₀ j).value
            (sourceRGSourceFieldDifference D shells H V₀ δ₀ j A)))
        (sourceRGRawGaussianStep (sourceRGPairing D shells j)
          (sourceRGSourceFreeInput D shells H V₀ j).value))

/-- **The source-only scale term** `S_j(A)` of §5.5.1 [`sec:bulk-sources`]: the connected field-free output of the step-`j` Gaussian
integration of the source-dependent input, with its value at zero source
removed. -/
noncomputable def sourceRGSourceOnlyScaleTerm (D : AdaptedInfraredCutoffData)
    (shells : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
    (V₀ : JetKernel D.shell.p) {F : Finset CoefficientRgEdge}
    (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel) (j : ℕ)
    (A : CoefficientRgFiniteSource F) : ℂ :=
  sourceRGSourceOnlyIncrement (sourceRGPairing D shells j)
    (sourceRGSourceFreeInput D shells H V₀ j).value
    (sourceRGSourceFieldDifference D shells H V₀ δ₀ j A)

/-- The source-dependent effective action at an infrared step: its source-free
part (an actual jet kernel), the source-dependent part of its field action at
each source vector, and the accumulated extracted source-only scalar. -/
structure SourceRGSourceAction (p : Fin 2 → ℝ × ℝ) (F : Finset CoefficientRgEdge) where
  sourceFree : JetKernel p
  fieldDifference : CoefficientRgFiniteSource F → SourceRGRawKernel
  sourceOnly : CoefficientRgFiniteSource F → ℂ

/-- The full field part `V_j(A)` of a source-dependent action. -/
def SourceRGSourceAction.field {p : Fin 2 → ℝ × ℝ} {F : Finset CoefficientRgEdge}
    (S : SourceRGSourceAction p F) (A : CoefficientRgFiniteSource F) : SourceRGRawKernel :=
  sourceRGRawAdd S.sourceFree.value (S.fieldDifference A)

/-- **The source-dependent action at step `j`**: the source-free recursion
`coefficientRgSampledIntegratedKernel`, the source-dependent field part
`sourceRGSourceFieldDifference`, and the scalar `S_UV + Σ_{k<j} S_k`
(`coefficientRgSourceTruncation`, Theorem 5.34 [`thm:bulk-source-functional`]). -/
noncomputable def sourceRGSourceActionAt (D : AdaptedInfraredCutoffData)
    (shells : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
    (V₀ : JetKernel D.shell.p) {F : Finset CoefficientRgEdge}
    (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (Suv : CoefficientRgFiniteSource F → ℂ) (j : ℕ) : SourceRGSourceAction D.shell.p F where
  sourceFree := coefficientRgSampledIntegratedKernel D shells H V₀ j
  fieldDifference := sourceRGSourceFieldDifference D shells H V₀ δ₀ j
  sourceOnly := coefficientRgSourceTruncation F Suv
    (sourceRGSourceOnlyScaleTerm D shells H V₀ δ₀) j

/-- **One-step recursion of the source-only scalar**: integrating step `j` adds
exactly `S_j(A)`. -/
theorem sourceRGSourceActionAt_sourceOnly_succ (D : AdaptedInfraredCutoffData)
    (shells : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
    (V₀ : JetKernel D.shell.p) {F : Finset CoefficientRgEdge}
    (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (Suv : CoefficientRgFiniteSource F → ℂ) (j : ℕ) (A : CoefficientRgFiniteSource F) :
    (sourceRGSourceActionAt D shells H V₀ δ₀ Suv (j + 1)).sourceOnly A =
      (sourceRGSourceActionAt D shells H V₀ δ₀ Suv j).sourceOnly A +
        sourceRGSourceOnlyScaleTerm D shells H V₀ δ₀ j A := by
  simp only [sourceRGSourceActionAt, coefficientRgSourceTruncation, Finset.sum_range_succ]
  ring

/-- **One-step recursion of the field part**: the source-free part follows the
normalized step, and at zero source difference the field part of the next action
is the normalized raw step of the source-free input. -/
theorem sourceRGSourceActionAt_sourceFree_succ (D : AdaptedInfraredCutoffData)
    (shells : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
    (V₀ : JetKernel D.shell.p) {F : Finset CoefficientRgEdge}
    (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (Suv : CoefficientRgFiniteSource F → ℂ) (j : ℕ) :
    (sourceRGSourceActionAt D shells H V₀ δ₀ Suv (j + 1)).sourceFree.value =
      sourceRGRawNormalize (H.normalization j)
        (sourceRGRawGaussianStep (sourceRGPairing D shells j)
          (sourceRGSourceFreeInput D shells H V₀ j).value) := by
  rw [sourceRGRawGaussianStep_jetKernel]
  rfl

/-- Without a source-dependent initial part the source-dependent part vanishes at
every step. -/
theorem sourceRGSourceFieldDifference_zero (D : AdaptedInfraredCutoffData)
    (shells : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
    (V₀ : JetKernel D.shell.p) {F : Finset CoefficientRgEdge}
    (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (h₀ : δ₀ 0 = fun _ _ _ => 0) (j : ℕ) :
    sourceRGSourceFieldDifference D shells H V₀ δ₀ j 0 = fun _ _ _ => 0 := by
  induction j with
  | zero => exact h₀
  | succ j ih =>
    have hadd : sourceRGRawAdd (sourceRGSourceFreeInput D shells H V₀ j).value
        (fun _ _ _ => 0) = (sourceRGSourceFreeInput D shells H V₀ j).value := by
      funext n a x
      simp [sourceRGRawAdd]
    funext n a x
    simp only [sourceRGSourceFieldDifference, ih, hadd, sourceRGRawSub, sub_self,
      sourceRGRawNormalize, mul_zero]

/-- **The source-only scale terms vanish at zero source** (`m ≥ 1` in
§5.5.1 [`sec:bulk-sources`]), when the first-step source-dependent part does. -/
theorem sourceRGSourceOnlyScaleTerm_zero (D : AdaptedInfraredCutoffData)
    (shells : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
    (V₀ : JetKernel D.shell.p) {F : Finset CoefficientRgEdge}
    (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (h₀ : δ₀ 0 = fun _ _ _ => 0) (j : ℕ) :
    sourceRGSourceOnlyScaleTerm D shells H V₀ δ₀ j 0 = 0 := by
  unfold sourceRGSourceOnlyScaleTerm
  rw [sourceRGSourceFieldDifference_zero D shells H V₀ δ₀ h₀ j]
  exact sourceRGSourceOnlyIncrement_zero _ _

/-- Compatibility name for the sampled source-dependent field difference. -/
noncomputable abbrev sourceRGSampledSourceFieldDifference (D : AdaptedInfraredCutoffData)
    (shells : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
    (V₀ : JetKernel D.shell.p) {F : Finset CoefficientRgEdge}
    (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel) :
    ℕ → CoefficientRgFiniteSource F → SourceRGRawKernel :=
  sourceRGSourceFieldDifference D shells H V₀ δ₀

/-- Compatibility name for the sampled source-only scale term. -/
noncomputable abbrev sourceRGSampledSourceOnlyScaleTerm (D : AdaptedInfraredCutoffData)
    (shells : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
    (V₀ : JetKernel D.shell.p) {F : Finset CoefficientRgEdge}
    (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel) (j : ℕ)
    (A : CoefficientRgFiniteSource F) : ℂ :=
  sourceRGSourceOnlyScaleTerm D shells H V₀ δ₀ j A

/-- Compatibility name for the sampled source action. -/
noncomputable abbrev sourceRGSampledSourceActionAt (D : AdaptedInfraredCutoffData)
    (shells : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
    (V₀ : JetKernel D.shell.p) {F : Finset CoefficientRgEdge}
    (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (Suv : CoefficientRgFiniteSource F → ℂ) (j : ℕ) : SourceRGSourceAction D.shell.p F :=
  sourceRGSourceActionAt D shells H V₀ δ₀ Suv j

end TiltedIsing.Impl.RG

/-!
## `sourceRGSourceOnlyScaleTerm` (the producer of `scaleTerm`)

```lean
noncomputable def sourceRGSourceOnlyScaleTerm (D : AdaptedInfraredCutoffData)
    (shells : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
    (V₀ : JetKernel D.shell.p) {F : Finset CoefficientRgEdge}
    (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel) (j : ℕ)
    (A : CoefficientRgFiniteSource F) : ℂ :=
  sourceRGSourceOnlyIncrement (sourceRGPairing D shells j)
    (sourceRGSourceFreeInput D shells H V₀ j).value
    (sourceRGSourceFieldDifference D shells H V₀ δ₀ j A)
```

* Source: §5.5.1 [`sec:bulk-sources`] (`S_j(A)`), with the
  extraction at each step, Lemma 5.30 [`lem:source-endpoints-localization`], and `S_∞ = S_UV + Σ_j S_j`,
  Theorem 5.34 [`thm:bulk-source-functional`].
* Shells: the actual normalized shells `shells` enter only through
  `sourceRGPairing D shells j`, the pairing integrated by `sourceRGIntegration`
  at step `j`; for the critical flow they are `criticalCausalShells …`, whose
  uniform shell bounds are `criticalCausalShells_sourceRGShellBounds`
  (`CoefficientRgShellControlAbsorbed`).
* Source-free part: the actual prescribed-history recursion
  (`sourceRGIntegratedKernel_succ`, `sourceRGRawGaussianStep_jetKernel`).
* Inputs, not fixed here: `V₀` (the source-free first-step kernel), `δ₀` (the
  source-dependent part of the first-step field kernel at each source vector),
  `Suv` in `sourceRGSourceActionAt` (`S_UV`). Their identification with the
  first-step source expansion (`CoefficientRgTorusFirstStepFamilyOutput.bulkKernel`,
  monomials `A^m` over `FirstSourceEdge`) is NOT made in this file.
* Not proved here: absolute convergence of the series in the definitions (the
  `tsum`s are Lean's, `0` off summability), analyticity on a source polydisc,
  the bounds of `lem:source-shell-summability`, and the finite-volume
  multilinear identity
  `sourceRGSourceOnlyIncrement g V δ = vac(V + δ) − vac(V)`.

## `sourceRGRawGaussianStep_jetKernel`

```lean
theorem sourceRGRawGaussianStep_jetKernel (D : AdaptedInfraredCutoffData)
    (shells : SourceRGNormalizedShells) (j : ℕ) (V : JetKernel D.shell.p) :
    sourceRGRawGaussianStep (sourceRGPairing D shells j) V.value =
      (sourceRGGaussianStep D shells j V).value
```

* The raw step used for the source-dependent action is literally the Gaussian step on every jet kernel (proof `rfl`).
-/
