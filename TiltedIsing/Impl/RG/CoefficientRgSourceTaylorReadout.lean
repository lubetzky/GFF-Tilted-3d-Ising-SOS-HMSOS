-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceFirstStepTie
public import TiltedIsing.Impl.RG.CoefficientRgSourceFunctionalSeries
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic

/-! # Taylor coefficients with one factorial for labeled source tuples -/

public section

namespace TiltedIsing.Impl.RG

open Filter Topology
open scoped Classical ENNReal

/-- The coefficient indexed by a labeled edge tuple is the mixed derivative
divided by the degree factorial. This convention counts all ordered tuples,
including tuples with repeated edges (§5.5.1 [`sec:bulk-sources`]). -/
@[expose] noncomputable def coefficientRgSourceTaylorReadout {F : Finset CoefficientRgEdge}
    (G : CoefficientRgFiniteSource F → ℂ) {m : ℕ} (e : Fin m → F) : ℂ :=
  ((Nat.factorial m : ℂ)⁻¹) * iteratedFDeriv ℂ m G 0 (fun i => Pi.single (e i) 1)

/-- Expanding the diagonal derivative in the coordinate basis yields
exactly the sum of labeled monomials in a fixed degree. -/
theorem coefficientRgSourceTaylorSum_eq_diagonalDerivative {F : Finset CoefficientRgEdge}
    (G : CoefficientRgFiniteSource F → ℂ) (m : ℕ) (A : CoefficientRgFiniteSource F) :
    coefficientRgSourceTaylorSum m (coefficientRgSourceTaylorReadout G) A =
      ((Nat.factorial m : ℂ)⁻¹) * iteratedFDeriv ℂ m G 0 (fun _ => A) := by
  let M := iteratedFDeriv ℂ m G 0
  have hA : (∑ e : F, A e • (Pi.single e (1 : ℂ))) = A := by
    funext v
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single v]
    · simp
    · intro e _ he
      simp [Pi.single_eq_of_ne (Ne.symm he)]
    · simp
  have hM : M (fun _ => A) = ∑ e : Fin m → F, (∏ i, A (e i)) *
        M (fun i => Pi.single (e i) (1 : ℂ)) := by
    conv_lhs => rw [← hA]
    have hs := M.toMultilinearMap.map_sum (fun (_ : Fin m) (e : F) => A e • Pi.single e (1 : ℂ))
    simpa only [MultilinearMap.map_smul_univ, smul_eq_mul,
      ContinuousMultilinearMap.coe_coe] using hs
  change _ = (Nat.factorial m : ℂ)⁻¹ * M (fun _ => A)
  rw [hM, Finset.mul_sum, coefficientRgSourceTaylorSum]
  apply Finset.sum_congr rfl
  intro e _
  unfold coefficientRgSourceTaylorReadout
  change (Nat.factorial m : ℂ)⁻¹ * M (fun i => Pi.single (e i) 1) * _ = _
  ring

/-- A power-series representation of the actual source function on a
source ball supplies its expansion by these labeled kernels on that
same ball. The analytic radius and the spatial estimates must be
verified for the source function itself. -/
theorem coefficientRgSourceTaylor_hasSum_of_powerSeries {F : Finset CoefficientRgEdge}
    {G : CoefficientRgFiniteSource F → ℂ}
    {p : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource F) ℂ} {r : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall G p 0 r) {A : CoefficientRgFiniteSource F}
    (hA : A ∈ Metric.eball 0 r) :
    HasSum (fun m => coefficientRgSourceTaylorSum m (coefficientRgSourceTaylorReadout G) A)
      (G A) := by
  simpa only [coefficientRgSourceTaylorSum_eq_diagonalDerivative, smul_eq_mul, zero_add]
    using hp.hasSum_iteratedFDeriv hA

/-- A labeled Taylor readout is preserved by extension of the source
coordinates whenever the larger source function restricts to the
smaller germ. This is local at zero and uses the chart of the bigger
function only on its own source neighborhood. -/
theorem coefficientRgSourceTaylorReadout_eq_of_extension
    {F F' : Finset CoefficientRgEdge} {m : ℕ}
    {G : CoefficientRgFiniteSource F → ℂ} {G' : CoefficientRgFiniteSource F' → ℂ}
    (L : CoefficientRgFiniteSource F →L[ℂ] CoefficientRgFiniteSource F')
    {U : Set (CoefficientRgFiniteSource F')} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hG : ContDiffOn ℂ m G' U) (hres : G =ᶠ[𝓝 0] G' ∘ L)
    (e : Fin m → F) (e' : Fin m → F')
    (hL : ∀ i, L (Pi.single (e i) 1) = Pi.single (e' i) 1) :
    coefficientRgSourceTaylorReadout G e = coefficientRgSourceTaylorReadout G' e' := by
  have hpre := hU.preimage L.continuous
  have hz : L 0 ∈ U := by simpa only [map_zero] using h0
  have hd := L.iteratedFDerivWithin_comp_right hG hU.uniqueDiffOn hpre.uniqueDiffOn hz
    (i := m) le_rfl
  rw [iteratedFDerivWithin_of_isOpen m hpre hz, iteratedFDerivWithin_of_isOpen m hU hz,
    map_zero] at hd
  unfold coefficientRgSourceTaylorReadout
  rw [(hres.iteratedFDeriv ℂ m).eq_of_nhds, hd,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [hL]

/-- The first-step support kernel only uses the source field extended
by zero. Two finite-support representations of the same field evaluate
every multi-index monomial identically (Theorem 5.13 [`thm:bulk-first-step`]; §5.5.1 [`sec:bulk-sources`]). -/
theorem coefficientRgFirstStepSourcePart_eq_of_extension
    (bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    {F F' : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource F)
    (A' : CoefficientRgFiniteSource F')
    (hA : ∀ e : CoefficientRgEdge,
      (if h : e ∈ F then A ⟨e, h⟩ else 0) = (if h : e ∈ F' then A' ⟨e, h⟩ else 0)) :
    coefficientRgFirstStepSourcePart bulkKernel A =
      coefficientRgFirstStepSourcePart bulkKernel A' := by
  funext S
  unfold coefficientRgFirstStepSourcePart
  apply tsum_congr
  intro m
  have hm : coefficientRgFirstStepSourceMonomial A m =
      coefficientRgFirstStepSourceMonomial A' m := by
    unfold coefficientRgFirstStepSourceMonomial
    exact Finset.prod_congr rfl fun e _ => congrArg (fun x : ℂ => x ^ m e) (hA e)
  rw [hm]

/-- The ultraviolet term and all source-only shell terms of the actual
producer agree when two support representations give the same edge
source field. The zero-source interaction stays fixed in the induction
(§5.5.1 [`sec:bulk-sources`]). -/
theorem coefficientRgSourceOnly_terms_eq_of_extension [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    {F F' : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource F)
    (A' : CoefficientRgFiniteSource F')
    (hA : ∀ e : CoefficientRgEdge,
      (if h : e ∈ F then A ⟨e, h⟩ else 0) = (if h : e ∈ F' then A' ⟨e, h⟩ else 0)) :
    coefficientRgFirstStepUltravioletSource bulkKernel F A =
      coefficientRgFirstStepUltravioletSource bulkKernel F' A' ∧
    ∀ j, sourceRGSourceOnlyScaleTerm D shells H V₀
        (coefficientRgFirstStepSourceField bulkKernel D.shell.p) j A =
      sourceRGSourceOnlyScaleTerm D shells H V₀
        (coefficientRgFirstStepSourceField bulkKernel D.shell.p) j A' := by
  have hp := coefficientRgFirstStepSourcePart_eq_of_extension bulkKernel A A' hA
  have hk : ∀ j, sourceRGSourceFieldDifference D shells H V₀
        (coefficientRgFirstStepSourceField bulkKernel D.shell.p) j A =
      sourceRGSourceFieldDifference D shells H V₀
        (coefficientRgFirstStepSourceField bulkKernel D.shell.p) j A' := by
    intro j
    induction j with
    | zero => simp only [sourceRGSourceFieldDifference, coefficientRgFirstStepSourceField, hp]
    | succ j ih => simp only [sourceRGSourceFieldDifference, ih]
  exact ⟨congrFun hp ∅, fun j => by simp only [sourceRGSourceOnlyScaleTerm, hk j]⟩

/-! ## Statement

The source variables are exactly the coordinates on the specified finite
edge set. Each tuple entry gives one coordinate direction in the mixed
derivative. The inverse factorial converts the derivative into the
Taylor coefficient for ordered tuples. The same analytic radius applies
after the basis expansion. The readout is identical on different supports once the actual source
germs agree under the source-coordinate extension. The signed bulk monomials and the physical shell recursion depend only on
the extended source field. The physical analytic representations and
marked-tree bounds remain inputs.
-/

end TiltedIsing.Impl.RG
