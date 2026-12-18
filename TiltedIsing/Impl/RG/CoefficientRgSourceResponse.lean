-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceFunctionalSeries
public import TiltedIsing.Impl.RG.CoefficientRgSourceShellSums
public import Mathlib.Analysis.Analytic.IteratedFDeriv

import Mathlib.Tactic

/-!
# The connected response coefficients of the producer

The spatial part of the proof of `thm:bulk-source-functional` (the proof of Theorem 5.34 [`thm:bulk-source-functional`])
for the source-dependent recursion of `CoefficientRgSourceAction` built from the
first step:

* `coefficientRgSourceSeriesLimit_firstStep_extend` (PROVEN, no premise): the
  functional `S_∞ = S_UV + Σ_j S_j` of a finite edge set `F` at `A` equals that of
  a larger edge set at the extension of `A` by zero. The producer depends on the
  source only through its extension by zero.
* `coefficientRgProducerResponse`: the connected response coefficient
  `𝒦_m(e₁,…,e_m) = ∂_{A(e₁)} ⋯ ∂_{A(e_m)} S_∞(A)|_{A=0}` (Theorem 5.34 [`thm:bulk-source-functional`]), as the
  `m`-th iterated derivative at zero of the functional of the edge set of `e`.
* `CoefficientRgSourceTaylorControl.iteratedFDeriv_limit_single`: under Taylor
  control, the derivative is the permutation sum of the summed Taylor kernels.
* `coefficientRgProducerResponse_bounds_of_sourceShellSummability` (PROVEN UNDER
  `lem:source-shell-summability`): the response coefficient is the derivative for
  every finite `F` containing the edges, equals `m!(W^{UV}_m + Σ_j W_{j,m})`, the
  one-source coefficient is bounded, and eq. (5.39) [`eq:bulk-response-decay`] holds with
  `s₀ = infraredScale D.shell 0`. The proof is the source's: "Summing the two bounds of `lem:source-shell-summability` with `eq:dyadic-source-sum` gives `eq:bulk-response-decay`, including the additional factor `(1+s₀D)^{-3/4}` for two edges. Differentiation restores `m!`."
* `coefficientRgBulkSourceResponseData_of_sourceShellSummability`: the record
  `CoefficientRgBulkSourceResponseData L`, conditional on
  `lem:source-shell-summability`, on the cumulant identification (eq. (5.39) [`eq:bulk-response-decay`] and sec:finite-volume-sources) and on translation covariance
  (the proof of Theorem 5.34 [`thm:bulk-source-functional`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer

noncomputable section

/-! ## Restriction compatibility of the producer -/

theorem coefficientRgSourceExtend_dite {F G : Finset CoefficientRgEdge} (hFG : F ⊆ G)
    (A : CoefficientRgFiniteSource F) (e : CoefficientRgEdge) :
    (if h : e ∈ G then coefficientRgSourceExtend hFG A ⟨e, h⟩ else 0) =
      (if h : e ∈ F then A ⟨e, h⟩ else 0) := by
  by_cases hF : e ∈ F
  · simp [hF, hFG hF, coefficientRgSourceExtend]
  · simp [hF, coefficientRgSourceExtend]

theorem coefficientRgFirstStepSourceMonomial_extend {F G : Finset CoefficientRgEdge}
    (hFG : F ⊆ G) (A : CoefficientRgFiniteSource F)
    (m : CoefficientRgFirstStepPlanarMultiIndex) :
    coefficientRgFirstStepSourceMonomial (coefficientRgSourceExtend hFG A) m =
      coefficientRgFirstStepSourceMonomial A m := by
  unfold coefficientRgFirstStepSourceMonomial
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [coefficientRgSourceExtend_dite hFG A e]

theorem coefficientRgFirstStepSourcePart_extend
    (bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    {F G : Finset CoefficientRgEdge} (hFG : F ⊆ G) (A : CoefficientRgFiniteSource F)
    (S : Finset FieldOccurrence) :
    coefficientRgFirstStepSourcePart bulkKernel (coefficientRgSourceExtend hFG A) S =
      coefficientRgFirstStepSourcePart bulkKernel A S := by
  unfold coefficientRgFirstStepSourcePart
  simp_rw [coefficientRgFirstStepSourceMonomial_extend hFG A]

/-- `S_UV` of a larger edge set at the extension by zero is `S_UV` of `F`. -/
theorem coefficientRgFirstStepUltravioletSource_extend
    (bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    {F G : Finset CoefficientRgEdge} (hFG : F ⊆ G) (A : CoefficientRgFiniteSource F) :
    coefficientRgFirstStepUltravioletSource bulkKernel G (coefficientRgSourceExtend hFG A) =
      coefficientRgFirstStepUltravioletSource bulkKernel F A :=
  coefficientRgFirstStepSourcePart_extend bulkKernel hFG A ∅

/-- `δ₀` of a larger edge set at the extension by zero is `δ₀` of `F`. -/
theorem coefficientRgFirstStepSourceField_extend [LinearOrder FieldOccurrence]
    (bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (p : Fin 2 → ℝ × ℝ) {F G : Finset CoefficientRgEdge} (hFG : F ⊆ G)
    (A : CoefficientRgFiniteSource F) :
    coefficientRgFirstStepSourceField bulkKernel p (coefficientRgSourceExtend hFG A) =
      coefficientRgFirstStepSourceField bulkKernel p A := by
  unfold coefficientRgFirstStepSourceField
  have h : coefficientRgFirstStepSourcePart bulkKernel (coefficientRgSourceExtend hFG A) =
      coefficientRgFirstStepSourcePart bulkKernel A :=
    funext fun S => coefficientRgFirstStepSourcePart_extend bulkKernel hFG A S
  rw [h]

/-- The source-dependent field part depends on the source only through `δ₀`. -/
theorem sourceRGSourceFieldDifference_comp (D : AdaptedInfraredCutoffData)
    (shells : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
    (V₀ : JetKernel D.shell.p) {F G : Finset CoefficientRgEdge}
    (δF : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (δG : CoefficientRgFiniteSource G → SourceRGRawKernel)
    (ι : CoefficientRgFiniteSource F → CoefficientRgFiniteSource G)
    (hδ : ∀ A, δG (ι A) = δF A) (j : ℕ) (A : CoefficientRgFiniteSource F) :
    sourceRGSourceFieldDifference D shells H V₀ δG j (ι A) =
      sourceRGSourceFieldDifference D shells H V₀ δF j A := by
  induction j with
  | zero => exact hδ A
  | succ j ih => simp only [sourceRGSourceFieldDifference, ih]

/-- `S_j` of a larger edge set at the extension by zero is `S_j` of `F`. -/
theorem sourceRGSourceOnlyScaleTerm_firstStep_extend [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    {F G : Finset CoefficientRgEdge} (hFG : F ⊆ G) (j : ℕ) (A : CoefficientRgFiniteSource F) :
    sourceRGSourceOnlyScaleTerm D shells H V₀
        (coefficientRgFirstStepSourceField bulkKernel D.shell.p) j
        (coefficientRgSourceExtend hFG A) =
      sourceRGSourceOnlyScaleTerm D shells H V₀
        (coefficientRgFirstStepSourceField bulkKernel D.shell.p) j A := by
  unfold sourceRGSourceOnlyScaleTerm
  rw [sourceRGSourceFieldDifference_comp D shells H V₀ _ _ (coefficientRgSourceExtend hFG)
    (coefficientRgFirstStepSourceField_extend bulkKernel D.shell.p hFG) j A]

/-- The bulk source series `S_∞ = S_UV + Σ_j S_j` of the producer for the edge
set `F` (Theorem 5.34 [`thm:bulk-source-functional`]). -/
def coefficientRgProducerSourceLimit [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (F : Finset CoefficientRgEdge) : CoefficientRgFiniteSource F → ℂ :=
  coefficientRgSourceSeriesLimit (coefficientRgFirstStepUltravioletSource bulkKernel F)
    (sourceRGSourceOnlyScaleTerm D shells H V₀
      (coefficientRgFirstStepSourceField bulkKernel D.shell.p))

/-- **Restriction compatibility of the producer's `S_∞`** (no premise): for
`F ⊆ G` and every source `A` on `F`, `S_∞^G(A extended by zero) = S_∞^F(A)`. -/
theorem coefficientRgSourceSeriesLimit_firstStep_extend [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    {F G : Finset CoefficientRgEdge} (hFG : F ⊆ G) (A : CoefficientRgFiniteSource F) :
    coefficientRgProducerSourceLimit D shells H V₀ bulkKernel F A =
      coefficientRgProducerSourceLimit D shells H V₀ bulkKernel G
        (coefficientRgSourceExtend hFG A) := by
  unfold coefficientRgProducerSourceLimit coefficientRgSourceSeriesLimit
  rw [coefficientRgFirstStepUltravioletSource_extend bulkKernel hFG A]
  simp_rw [sourceRGSourceOnlyScaleTerm_firstStep_extend D shells H V₀ bulkKernel hFG]

/-! ## The response coefficients -/

/-- The finite edge set of an edge tuple. -/
def coefficientRgEdgeTupleSupport {m : ℕ} (e : Fin m → CoefficientRgEdge) :
    Finset CoefficientRgEdge :=
  Finset.univ.image e

theorem mem_coefficientRgEdgeTupleSupport {m : ℕ} (e : Fin m → CoefficientRgEdge) (i : Fin m) :
    e i ∈ coefficientRgEdgeTupleSupport e :=
  Finset.mem_image_of_mem e (Finset.mem_univ i)

/-- **The connected response coefficient** `𝒦_m(e₁,…,e_m) =
∂_{A(e₁)} ⋯ ∂_{A(e_m)} S_∞(A)|_{A=0}` of the producer (Theorem 5.34 [`thm:bulk-source-functional`]),
computed on the edge set of `e`. -/
def coefficientRgProducerResponse [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (m : ℕ) (e : Fin m → CoefficientRgEdge) : ℂ :=
  iteratedFDeriv ℂ m
    (coefficientRgProducerSourceLimit D shells H V₀ bulkKernel (coefficientRgEdgeTupleSupport e))
    0 (fun i => Pi.single ⟨e i, mem_coefficientRgEdgeTupleSupport e i⟩ (1 : ℂ))

/-- Under Taylor control, the `m`-th derivative of `S_∞` at zero in the
coordinate directions `e₁, …, e_m` is the permutation sum of the summed Taylor
kernels `W^{UV}_m + Σ_j W_{j,m}`. -/
theorem CoefficientRgSourceTaylorControl.iteratedFDeriv_limit_single
    {F : Finset CoefficientRgEdge} {Suv : CoefficientRgFiniteSource F → ℂ}
    {S : ℕ → CoefficientRgFiniteSource F → ℂ} (h : CoefficientRgSourceTaylorControl F Suv S)
    (m : ℕ) (e : Fin m → F) :
    iteratedFDeriv ℂ m (coefficientRgSourceSeriesLimit Suv S) 0
        (fun i => Pi.single (e i) (1 : ℂ)) =
      ∑ σ : Equiv.Perm (Fin m), h.coefficient m (fun i => e (σ i)) := by
  rw [h.hasFPowerSeriesOnBall.iteratedFDeriv_eq_sum_of_completeSpace]
  refine Finset.sum_congr rfl fun σ _ => ?_
  change coefficientRgSourceTaylorMultilinear m (h.coefficient m) _ = _
  rw [coefficientRgSourceTaylorMultilinear_apply]
  rw [Finset.sum_eq_single (fun i => e (σ i))]
  · simp
  · intro b _ hb
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
    simp [hi]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

/-- The Taylor control of an edge set from explicit kernels on all edges (the
construction of `sourceShellSummability_taylorControl`, with the kernels
retained). -/
def coefficientRgSourceTaylorControlOfKernels {F : Finset CoefficientRgEdge}
    {Suv : CoefficientRgFiniteSource F → ℂ} {S : ℕ → CoefficientRgFiniteSource F → ℂ}
    (W : ℕ → (m : ℕ) → (Fin m → CoefficientRgEdge) → ℂ)
    (Wuv : (m : ℕ) → (Fin m → CoefficientRgEdge) → ℂ) (C r₀ : ℝ) (hC : 0 < C) (hr₀ : 0 < r₀)
    (hWb : ∀ j m e, ‖W j m e‖ ≤ C ^ m * (2 : ℝ) ^ (-(3 : ℝ) * j / 4))
    (hWuvb : ∀ m e, ‖Wuv m e‖ ≤ C ^ m) (hW0 : ∀ j e, W j 0 e = 0) (hWuv0 : ∀ e, Wuv 0 e = 0)
    (hexp : ∀ A : CoefficientRgFiniteSource F, ‖A‖ < r₀ →
      (∀ j, HasSum (fun m => coefficientRgSourceTaylorSum m (fun e => W j m (fun i => (e i).1)) A)
        (S j A)) ∧
      HasSum (fun m => coefficientRgSourceTaylorSum m (fun e => Wuv m (fun i => (e i).1)) A)
        (Suv A)) :
    CoefficientRgSourceTaylorControl F Suv S where
  kernel := fun j m e => W j m (fun i => (e i).1)
  uvKernel := fun m e => Wuv m (fun i => (e i).1)
  C := C
  C_pos := hC
  r₀ := r₀
  r₀_pos := hr₀
  kernel_bound := fun j m _ => hWb j m _
  uvKernel_bound := fun m _ => hWuvb m _
  kernel_zero := fun j _ => hW0 j _
  uvKernel_zero := fun _ => hWuv0 _
  expansion := fun j A hA => (hexp A hA).1 j
  uvExpansion := fun A hA => (hexp A hA).2

/-- The diameter of an edge tuple is nonnegative. -/
theorem coefficientRgEdgeTupleDiameter_nonneg {m : ℕ} (e : Fin m → CoefficientRgEdge) :
    0 ≤ coefficientRgEdgeTupleDiameter e := by
  unfold coefficientRgEdgeTupleDiameter
  split_ifs with hm
  · exact le_rfl
  · exact Finset.le_sup'_of_le _ (Finset.mem_univ
      ((⟨0, Nat.pos_of_ne_zero hm⟩ : Fin m), (⟨0, Nat.pos_of_ne_zero hm⟩ : Fin m)))
      (Real.sqrt_nonneg _)

/-- `s_j x = (s_0 x)/2^j` (§5.4.1 [`sec:infrared-scales`]). -/
theorem infraredScale_mul_eq_div (D : InfraredShellData) (j : ℕ) (x : ℝ) :
    infraredScale D j * x = infraredScale D 0 * x / 2 ^ j := by
  simp only [infraredScale, pow_zero, div_one]
  ring

theorem two_rpow_neg_three_mul_div_four_eq (j : ℕ) :
    (2 : ℝ) ^ (-(3 : ℝ) * j / 4) = ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ j := by
  rw [two_rpow_neg_three_mul_div_four]
  unfold coefficientRgSourceRatio
  congr 2
  ring

/-- `(1+R)^{-3/4} (1+R)^{-3/4} = (1+R)^{-3/2}`. -/
theorem one_add_rpow_three_quarters_sq {R : ℝ} (hR : 0 ≤ R) :
    (1 + R) ^ (-(3 / 4 : ℝ)) * (1 + R) ^ (-(3 / 4 : ℝ)) = (1 + R) ^ (-(3 / 2 : ℝ)) := by
  rw [← Real.rpow_add (by linarith)]
  norm_num

/-- **The response coefficients and eq. (5.39) [`eq:bulk-response-decay`] from
`lem:source-shell-summability`** (proof of Theorem 5.34 [`thm:bulk-source-functional`]): the response coefficient of the producer is the source
derivative for every finite edge set containing its edges, the one-source
coefficient is bounded, and for `m ≥ 2`, with `s₀ = infraredScale D.shell 0`,
`|𝒦_m(e)| ≤ m! C^m (1 + s₀D(e))^{-3/4}` and
`|𝒦_2(e,e')| ≤ C (1 + s₀D(e,e'))^{-3/2}`. -/
theorem coefficientRgProducerResponse_bounds_of_sourceShellSummability
    [LinearOrder FieldOccurrence]
    {D : AdaptedInfraredCutoffData} {shells : SourceRGNormalizedShells}
    {H : JetKernelPrescribedHistory} {V₀ : JetKernel D.shell.p}
    {bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ}
    (hS : SourceShellSummabilityStatementAt D shells H V₀ bulkKernel) :
    ∃ Cr : ℝ, 0 < Cr ∧
      (∀ (F : Finset CoefficientRgEdge) (m : ℕ) (e : Fin m → CoefficientRgEdge)
          (he : ∀ i, e i ∈ F),
        coefficientRgProducerResponse D shells H V₀ bulkKernel m e =
          iteratedFDeriv ℂ m (coefficientRgProducerSourceLimit D shells H V₀ bulkKernel F) 0
            (fun i => Pi.single ⟨e i, he i⟩ (1 : ℂ))) ∧
      (∀ e : CoefficientRgEdge,
        ‖coefficientRgProducerResponse D shells H V₀ bulkKernel 1 (fun _ => e)‖ ≤ Cr) ∧
      (∀ m : ℕ, 2 ≤ m → ∀ e : Fin m → CoefficientRgEdge,
        ‖coefficientRgProducerResponse D shells H V₀ bulkKernel m e‖ ≤
          (Nat.factorial m : ℝ) * Cr ^ m *
            (1 + infraredScale D.shell 0 * coefficientRgEdgeTupleDiameter e) ^ (-(3 / 4 : ℝ))) ∧
      (∀ e : Fin 2 → CoefficientRgEdge,
        ‖coefficientRgProducerResponse D shells H V₀ bulkKernel 2 e‖ ≤
          Cr * (1 + infraredScale D.shell 0 * coefficientRgEdgeTupleDiameter e) ^
            (-(3 / 2 : ℝ))) := by
  obtain ⟨C, c, r₀, hC, hc, hr₀, W, Wuv, hWsym, hWuvsym, hW0, hWuv0, hWb, hW2, hWuvb, hWuv2,
    hexp⟩ := hS
  -- the derivative is `m! (W^{UV}_m + Σ_j W_{j,m})` on every edge set
  have hderiv : ∀ (F : Finset CoefficientRgEdge) (m : ℕ) (e : Fin m → CoefficientRgEdge)
      (he : ∀ i, e i ∈ F),
      iteratedFDeriv ℂ m (coefficientRgProducerSourceLimit D shells H V₀ bulkKernel F) 0
          (fun i => Pi.single ⟨e i, he i⟩ (1 : ℂ)) =
        (Nat.factorial m : ℂ) * (Wuv m e + ∑' j, W j m e) := by
    intro F m e he
    let h : CoefficientRgSourceTaylorControl F
        (coefficientRgFirstStepUltravioletSource bulkKernel F)
        (sourceRGSourceOnlyScaleTerm D shells H V₀
          (coefficientRgFirstStepSourceField bulkKernel D.shell.p)) :=
      coefficientRgSourceTaylorControlOfKernels W Wuv C r₀ hC hr₀
        (fun j m e => (hWb j m e).trans (mul_exp_neg_sqrt_le (mul_nonneg
          (pow_nonneg hC.le m) (Real.rpow_nonneg (by norm_num) _)) hc.le))
        (fun m e => (hWuvb m e).trans (mul_exp_neg_sqrt_le (pow_nonneg hC.le m) hc.le))
        hW0 hWuv0 (fun A hA => hexp F A hA)
    have := h.iteratedFDeriv_limit_single m (fun i => ⟨e i, he i⟩)
    unfold coefficientRgProducerSourceLimit
    rw [this]
    have hσ : ∀ σ : Equiv.Perm (Fin m),
        h.coefficient m (fun i => (⟨e (σ i), he (σ i)⟩ : F)) = Wuv m e + ∑' j, W j m e := by
      intro σ
      change Wuv m (e ∘ σ) + ∑' j, W j m (e ∘ σ) = _
      rw [hWuvsym m e σ]
      simp_rw [hWsym _ m e σ]
    simp_rw [hσ]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hresp : ∀ (m : ℕ) (e : Fin m → CoefficientRgEdge),
      coefficientRgProducerResponse D shells H V₀ bulkKernel m e =
        (Nat.factorial m : ℂ) * (Wuv m e + ∑' j, W j m e) :=
    fun m e => hderiv _ m e (mem_coefficientRgEdgeTupleSupport e)
  -- the dyadic sum
  obtain ⟨Cd, hCd, hdy⟩ := dyadicSourceSum_le (θ := 3 / 4) (by norm_num) (by norm_num) hc
  set ρ : ℝ := (2 : ℝ) ^ (-(3 / 4 : ℝ))
  -- the summed kernel bound for every `m`
  have hsum_le : ∀ (m : ℕ) (e : Fin m → CoefficientRgEdge),
      ‖Wuv m e + ∑' j, W j m e‖ ≤ 2 * Cd * C ^ m *
        (1 + infraredScale D.shell 0 * coefficientRgEdgeTupleDiameter e) ^ (-(3 / 4 : ℝ)) := by
    intro m e
    set R := infraredScale D.shell 0 * coefficientRgEdgeTupleDiameter e
    have hR : 0 ≤ R := mul_nonneg (le_of_lt (by
      simp [infraredScale, D.shell.dStar.property])) (coefficientRgEdgeTupleDiameter_nonneg e)
    have hmaj : HasSum (fun j : ℕ => C ^ m * (ρ ^ j * Real.exp (-c * Real.sqrt (R / 2 ^ j))))
        (C ^ m * ∑' j : ℕ, ρ ^ j * Real.exp (-c * Real.sqrt (R / 2 ^ j))) :=
      (dyadicSourceSum_summable (by norm_num) hc.le R).hasSum.mul_left _
    have hW : ‖∑' j, W j m e‖ ≤ C ^ m * ∑' j : ℕ, ρ ^ j * Real.exp (-c * Real.sqrt (R / 2 ^ j)) :=
      tsum_of_norm_bounded hmaj fun j => (hWb j m e).trans_eq (by
        rw [two_rpow_neg_three_mul_div_four_eq, infraredScale_mul_eq_div D.shell j]
        ring)
    have hU : ‖Wuv m e‖ ≤ C ^ m * (Cd * (1 + R) ^ (-(3 / 4 : ℝ))) :=
      (hWuvb m e).trans (mul_le_mul_of_nonneg_left
        (exp_neg_sqrt_le_of_dyadic (by norm_num) hc.le hdy hR) (pow_nonneg hC.le m))
    have hW' : ‖∑' j, W j m e‖ ≤ C ^ m * (Cd * (1 + R) ^ (-(3 / 4 : ℝ))) :=
      hW.trans (mul_le_mul_of_nonneg_left (hdy R hR) (pow_nonneg hC.le m))
    calc ‖Wuv m e + ∑' j, W j m e‖ ≤ ‖Wuv m e‖ + ‖∑' j, W j m e‖ := norm_add_le _ _
      _ ≤ C ^ m * (Cd * (1 + R) ^ (-(3 / 4 : ℝ))) + C ^ m * (Cd * (1 + R) ^ (-(3 / 4 : ℝ))) :=
          add_le_add hU hW'
      _ = 2 * Cd * C ^ m * (1 + R) ^ (-(3 / 4 : ℝ)) := by ring
  -- the sharper two-source bound
  have hpair_le : ∀ e : Fin 2 → CoefficientRgEdge,
      ‖Wuv 2 e + ∑' j, W j 2 e‖ ≤ 2 * C * Cd *
        (1 + infraredScale D.shell 0 * coefficientRgEdgeTupleDiameter e) ^ (-(3 / 2 : ℝ)) := by
    intro e
    set R := infraredScale D.shell 0 * coefficientRgEdgeTupleDiameter e with hRdef
    have hR : 0 ≤ R := mul_nonneg (le_of_lt (by
      simp [infraredScale, D.shell.dStar.property])) (coefficientRgEdgeTupleDiameter_nonneg e)
    set P : ℝ := (1 + R) ^ (-(3 / 4 : ℝ)) with hPdef
    have hP : 0 ≤ P := Real.rpow_nonneg (by linarith) _
    have hmaj : HasSum (fun j : ℕ => C * P * (ρ ^ j * Real.exp (-c * Real.sqrt (R / 2 ^ j))))
        (C * P * ∑' j : ℕ, ρ ^ j * Real.exp (-c * Real.sqrt (R / 2 ^ j))) :=
      (dyadicSourceSum_summable (by norm_num) hc.le R).hasSum.mul_left _
    have hW : ‖∑' j, W j 2 e‖ ≤ C * P * ∑' j : ℕ, ρ ^ j * Real.exp (-c * Real.sqrt (R / 2 ^ j)) :=
      tsum_of_norm_bounded hmaj fun j => (hW2 j e).trans_eq (by
        rw [two_rpow_neg_three_mul_div_four_eq, infraredScale_mul_eq_div D.shell j, hPdef, hRdef]
        ring)
    have hW' : ‖∑' j, W j 2 e‖ ≤ C * P * (Cd * P) :=
      hW.trans (mul_le_mul_of_nonneg_left (hdy R hR) (mul_nonneg hC.le hP))
    have hU : ‖Wuv 2 e‖ ≤ C * P * (Cd * P) := by
      refine (hWuv2 e).trans ?_
      rw [show infraredScale D.shell 0 * coefficientRgEdgeTupleDiameter e = R from rfl]
      exact mul_le_mul_of_nonneg_left
        (exp_neg_sqrt_le_of_dyadic (by norm_num) hc.le hdy hR) (mul_nonneg hC.le hP)
    have hPP : P * P = (1 + R) ^ (-(3 / 2 : ℝ)) := one_add_rpow_three_quarters_sq hR
    calc ‖Wuv 2 e + ∑' j, W j 2 e‖ ≤ ‖Wuv 2 e‖ + ‖∑' j, W j 2 e‖ := norm_add_le _ _
      _ ≤ C * P * (Cd * P) + C * P * (Cd * P) := add_le_add hU hW'
      _ = 2 * C * Cd * (P * P) := by ring
      _ = 2 * C * Cd * (1 + R) ^ (-(3 / 2 : ℝ)) := by rw [hPP]
  -- the constants
  set K : ℝ := max 1 (2 * Cd)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK2 : 2 * Cd ≤ K := le_max_right _ _
  refine ⟨max (C * K) (4 * C * Cd), lt_max_of_lt_left (by positivity), ?_, ?_, ?_, ?_⟩
  · intro F m e he
    rw [hresp, hderiv F m e he]
  · intro e
    rw [hresp, norm_mul, Nat.factorial_one, Nat.cast_one, norm_one, one_mul]
    refine (hsum_le 1 _).trans ?_
    have hP : (1 + infraredScale D.shell 0 * coefficientRgEdgeTupleDiameter
        (fun _ : Fin 1 => e)) ^ (-(3 / 4 : ℝ)) ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos ?_ (by norm_num)
      have : 0 ≤ infraredScale D.shell 0 * coefficientRgEdgeTupleDiameter (fun _ : Fin 1 => e) :=
        mul_nonneg (le_of_lt (by simp [infraredScale, D.shell.dStar.property]))
          (coefficientRgEdgeTupleDiameter_nonneg _)
      linarith
    calc 2 * Cd * C ^ 1 * (1 + infraredScale D.shell 0 *
          coefficientRgEdgeTupleDiameter (fun _ : Fin 1 => e)) ^ (-(3 / 4 : ℝ))
        ≤ 2 * Cd * C ^ 1 * 1 := mul_le_mul_of_nonneg_left hP (by positivity)
      _ = 2 * Cd * C := by ring
      _ ≤ K * C := mul_le_mul_of_nonneg_right hK2 hC.le
      _ = C * K := mul_comm _ _
      _ ≤ max (C * K) (4 * C * Cd) := le_max_left _ _
  · intro m hm e
    rw [hresp, norm_mul, Complex.norm_natCast]
    set P : ℝ := (1 + infraredScale D.shell 0 * coefficientRgEdgeTupleDiameter e) ^
      (-(3 / 4 : ℝ))
    have hR : 0 ≤ P := Real.rpow_nonneg (by
      have : 0 ≤ infraredScale D.shell 0 * coefficientRgEdgeTupleDiameter e :=
        mul_nonneg (le_of_lt (by simp [infraredScale, D.shell.dStar.property]))
          (coefficientRgEdgeTupleDiameter_nonneg _)
      linarith) _
    have hKm : 2 * Cd * C ^ m ≤ (max (C * K) (4 * C * Cd)) ^ m := by
      calc 2 * Cd * C ^ m ≤ K * C ^ m := mul_le_mul_of_nonneg_right hK2 (by positivity)
        _ ≤ K ^ m * C ^ m := mul_le_mul_of_nonneg_right
            (le_self_pow₀ hK1 (by omega)) (by positivity)
        _ = (C * K) ^ m := by rw [mul_pow, mul_comm]
        _ ≤ (max (C * K) (4 * C * Cd)) ^ m :=
            pow_le_pow_left₀ (by positivity) (le_max_left _ _) m
    calc (Nat.factorial m : ℝ) * ‖Wuv m e + ∑' j, W j m e‖
        ≤ (Nat.factorial m : ℝ) * (2 * Cd * C ^ m * P) :=
          mul_le_mul_of_nonneg_left (hsum_le m e) (Nat.cast_nonneg _)
      _ = (Nat.factorial m : ℝ) * (2 * Cd * C ^ m) * P := by ring
      _ ≤ (Nat.factorial m : ℝ) * (max (C * K) (4 * C * Cd)) ^ m * P :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKm (Nat.cast_nonneg _)) hR
  · intro e
    rw [hresp, norm_mul, Complex.norm_natCast]
    have hR : 0 ≤ (1 + infraredScale D.shell 0 * coefficientRgEdgeTupleDiameter e) ^
        (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by
          have : 0 ≤ infraredScale D.shell 0 * coefficientRgEdgeTupleDiameter e :=
            mul_nonneg (le_of_lt (by simp [infraredScale, D.shell.dStar.property]))
              (coefficientRgEdgeTupleDiameter_nonneg _)
          linarith) _
    calc (Nat.factorial 2 : ℝ) * ‖Wuv 2 e + ∑' j, W j 2 e‖
        ≤ 2 * (2 * C * Cd *
          (1 + infraredScale D.shell 0 * coefficientRgEdgeTupleDiameter e) ^ (-(3 / 2 : ℝ))) := by
          rw [Nat.factorial_two, Nat.cast_ofNat]
          exact mul_le_mul_of_nonneg_left (hpair_le e) (by norm_num)
      _ = (4 * C * Cd) *
          (1 + infraredScale D.shell 0 * coefficientRgEdgeTupleDiameter e) ^ (-(3 / 2 : ℝ)) := by
          ring
      _ ≤ max (C * K) (4 * C * Cd) *
          (1 + infraredScale D.shell 0 * coefficientRgEdgeTupleDiameter e) ^ (-(3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hR

/-- **The bulk-source response record for the producer**, CONDITIONAL on
`lem:source-shell-summability` (`hS`), on the identification of the response
coefficients with the edge cumulants of `L` (`hcum`; eq. (5.39) [`eq:bulk-response-decay`], proved in
the source by the finite-volume comparison of sec:finite-volume-sources), and on
their translation covariance (`htrans`; the proof of Theorem 5.34 [`thm:bulk-source-functional`]). The functional of
every edge set is the producer's `S_∞` with `S_UV` and the extracted `S_j`; the
restriction compatibility is proved without premise; the derivative identity,
the one-source bound and eq. (5.39) [`eq:bulk-response-decay`] come from `hS`. -/
theorem coefficientRgBulkSourceResponseData_of_sourceShellSummability
    [LinearOrder FieldOccurrence]
    {D : AdaptedInfraredCutoffData} {shells : SourceRGNormalizedShells}
    {H : JetKernelPrescribedHistory} {V₀ : JetKernel D.shell.p}
    {bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ}
    (hS : SourceShellSummabilityStatementAt D shells H V₀ bulkKernel)
    (L : StationaryErgodicLozengeLaw)
    (hcum : ∀ (m : ℕ), 1 ≤ m → ∀ e : Fin m → CoefficientRgEdge,
      Complex.ofReal (coefficientRgEdgeCumulant L m e) =
        coefficientRgProducerResponse D shells H V₀ bulkKernel m e)
    (htrans : ∀ (m : ℕ) (e : Fin m → CoefficientRgEdge) (d : HexCoord),
      coefficientRgProducerResponse D shells H V₀ bulkKernel m
          (fun i => ((e i).1 + d, (e i).2)) =
        coefficientRgProducerResponse D shells H V₀ bulkKernel m e) :
    ∃ Rd : CoefficientRgBulkSourceResponseData L,
      Rd.coefficient = coefficientRgProducerResponse D shells H V₀ bulkKernel ∧
      (∀ F, (Rd.sourceFunctional F).limit =
        coefficientRgProducerSourceLimit D shells H V₀ bulkKernel F) ∧
      (∀ F, (Rd.sourceFunctional F).ultraviolet =
        coefficientRgFirstStepUltravioletSource bulkKernel F) ∧
      (∀ F, (Rd.sourceFunctional F).scaleTerm = sourceRGSourceOnlyScaleTerm D shells H V₀
        (coefficientRgFirstStepSourceField bulkKernel D.shell.p)) ∧
      Rd.s₀ = infraredScale D.shell 0 := by
  obtain ⟨Cr, hCr, hder, hone, hdecay, hpair⟩ :=
    coefficientRgProducerResponse_bounds_of_sourceShellSummability hS
  let Φ : ∀ F, CoefficientRgFiniteSourceFunctional F := fun F =>
    (Classical.choice (sourceShellSummability_taylorControl hS F)).functional
  refine ⟨{
    sourceFunctional := Φ
    source_restriction_compatible := fun F G hFG A =>
      coefficientRgSourceSeriesLimit_firstStep_extend D shells H V₀ bulkKernel hFG A
    coefficient := coefficientRgProducerResponse D shells H V₀ bulkKernel
    cumulant_eq := hcum
    translation_covariant := htrans
    C := Cr
    C_pos := hCr
    s₀ := infraredScale D.shell 0
    s₀_pos := by simp [infraredScale, D.shell.dStar.property]
    one_source_bound := hone
    response_decay := hdecay
    pair_response_decay := hpair
    coefficient_is_source_derivative := fun F m _ e he => hder F m e he },
    rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩

end

end TiltedIsing.Impl.RG

/-!
## `coefficientRgSourceSeriesLimit_firstStep_extend` (PROVEN)

```lean
theorem coefficientRgSourceSeriesLimit_firstStep_extend [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    {F G : Finset CoefficientRgEdge} (hFG : F ⊆ G) (A : CoefficientRgFiniteSource F) :
    coefficientRgProducerSourceLimit D shells H V₀ bulkKernel F A =
      coefficientRgProducerSourceLimit D shells H V₀ bulkKernel G
        (coefficientRgSourceExtend hFG A)
```

* The field `source_restriction_compatible` of `CoefficientRgBulkSourceResponseData`
  for the producer, for EVERY source (not only on the polydisc). No premise: the
  first-step monomials see `A` only through its extension by zero, and the
  recursion sees the source only through `δ₀`.

## `coefficientRgProducerResponse_bounds_of_sourceShellSummability`

```lean
theorem coefficientRgProducerResponse_bounds_of_sourceShellSummability
    [LinearOrder FieldOccurrence] {D shells H V₀ bulkKernel}
    (hS : SourceShellSummabilityStatementAt D shells H V₀ bulkKernel) :
    ∃ Cr : ℝ, 0 < Cr ∧
      (∀ F m e (he : ∀ i, e i ∈ F),
        coefficientRgProducerResponse D shells H V₀ bulkKernel m e =
          iteratedFDeriv ℂ m (coefficientRgProducerSourceLimit D shells H V₀ bulkKernel F) 0
            (fun i => Pi.single ⟨e i, he i⟩ (1 : ℂ))) ∧
      (∀ e, ‖coefficientRgProducerResponse … 1 (fun _ => e)‖ ≤ Cr) ∧
      (∀ m, 2 ≤ m → ∀ e, ‖coefficientRgProducerResponse … m e‖ ≤
          m ! * Cr ^ m * (1 + infraredScale D.shell 0 * coefficientRgEdgeTupleDiameter e) ^ (-(3/4))) ∧
      (∀ e : Fin 2 → CoefficientRgEdge, ‖coefficientRgProducerResponse … 2 e‖ ≤
          Cr * (1 + infraredScale D.shell 0 * coefficientRgEdgeTupleDiameter e) ^ (-(3/2)))
```

* Source: Theorem 5.34 [`thm:bulk-source-functional`] (statement) and
  the proof of Theorem 5.34 [`thm:bulk-source-functional`] (proof of the spatial estimates).
* PROVEN UNDER `hS` (`lem:source-shell-summability` for the producer, NOT
  PROVED). Inside the proof the coefficient equals `m!(W^{UV}_m(e) + Σ_j W_{j,m}(e))`
  (Mathlib's `HasFPowerSeriesOnBall.iteratedFDeriv_eq_sum_of_completeSpace` and
  the symmetry of the kernels), and the bounds are eq. (5.34) [`eq:source-shell-pointwise`]
  summed over `j` with `dyadicSourceSum_le` at `R = s₀D`. For two sources, the
  factor `(1+s₀D)^{-3/4}` of eq. (5.35) [`eq:two-source-shell-pointwise`] times the dyadic bound
  gives `(1+s₀D)^{-3/2}`. The ultraviolet kernels use the `k = 0` term.
* Not here: translation covariance and the cumulant identification.

## `coefficientRgBulkSourceResponseData_of_sourceShellSummability`

```lean
theorem coefficientRgBulkSourceResponseData_of_sourceShellSummability
    [LinearOrder FieldOccurrence] {D shells H V₀ bulkKernel}
    (hS : SourceShellSummabilityStatementAt D shells H V₀ bulkKernel)
    (L : StationaryErgodicLozengeLaw)
    (hcum : ∀ m, 1 ≤ m → ∀ e, Complex.ofReal (coefficientRgEdgeCumulant L m e) =
        coefficientRgProducerResponse D shells H V₀ bulkKernel m e)
    (htrans : ∀ m e (d : HexCoord), coefficientRgProducerResponse … m
        (fun i => ((e i).1 + d, (e i).2)) = coefficientRgProducerResponse … m e) :
    ∃ Rd : CoefficientRgBulkSourceResponseData L,
      Rd.coefficient = coefficientRgProducerResponse D shells H V₀ bulkKernel ∧
      (∀ F, (Rd.sourceFunctional F).limit = coefficientRgProducerSourceLimit … F) ∧
      (∀ F, (Rd.sourceFunctional F).ultraviolet = coefficientRgFirstStepUltravioletSource bulkKernel F) ∧
      (∀ F, (Rd.sourceFunctional F).scaleTerm = sourceRGSourceOnlyScaleTerm D shells H V₀
        (coefficientRgFirstStepSourceField bulkKernel D.shell.p)) ∧
      Rd.s₀ = infraredScale D.shell 0
```

* CONDITIONAL helper (`_of_` name); it is not a source result. The three
  hypotheses are source results that are NOT PROVED: `hS` is
  `lem:source-shell-summability`; `hcum` is the identification of the
  coefficients with the cumulants of `L` (eq. (5.39) [`eq:bulk-response-decay`], by the finite-volume
  comparison of sec:finite-volume-sources); `htrans` is translation covariance
  (the proof of Theorem 5.34 [`thm:bulk-source-functional`]).
* The record's functional, restriction compatibility, derivative identity,
  constants and bounds are supplied by the proved theorems above.
-/
