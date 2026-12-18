-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceTaylorReadout
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-! # Intrinsic tuples for the Taylor expansion of the physical source terms -/

public section

namespace TiltedIsing.Impl.RG

open Filter Topology
open scoped ENNReal

/-- The finite support of a labeled source tuple, with repeated coordinates
retained in the tuple and only one copy of each edge in its support. -/
@[expose] def coefficientRgSourceTupleSupport {m : ℕ}
    (e : Fin m → CoefficientRgEdge) : Finset CoefficientRgEdge :=
  Finset.univ.image e

/-- The Taylor readout on precisely the support of an ordered source tuple.
For a family of source terms compatible under zero extension, it equals the
readout on any finite support containing the tuple (§5.5.1 [`sec:bulk-sources`]). -/
@[expose] noncomputable def coefficientRgSourceTupleReadout
    (G : (F : Finset CoefficientRgEdge) → CoefficientRgFiniteSource F → ℂ)
    {m : ℕ} (e : Fin m → CoefficientRgEdge) : ℂ :=
  coefficientRgSourceTaylorReadout (G (coefficientRgSourceTupleSupport e))
    (fun i => ⟨e i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)

/-- Extend a finite source field by zero to a larger finite set. -/
@[expose] noncomputable def coefficientRgSourceExtendTo (F F' : Finset CoefficientRgEdge) :
    CoefficientRgFiniteSource F →L[ℂ] CoefficientRgFiniteSource F' := by
  classical
  let L : CoefficientRgFiniteSource F →ₗ[ℂ] CoefficientRgFiniteSource F' :=
    { toFun := fun A e => if h : e.1 ∈ F then A ⟨e.1, h⟩ else 0
      map_add' := fun A B => by
        funext e
        by_cases h : e.1 ∈ F <;> simp [h]
      map_smul' := fun z A => by
        funext e
        by_cases h : e.1 ∈ F <;> simp [h] }
  exact L.toContinuousLinearMap

/-- Extending between nested supports gives the same function of all
edges when both source fields are extended by zero. -/
theorem coefficientRgSourceExtendTo_zeroExtension {F F' : Finset CoefficientRgEdge}
    (hFF' : F ⊆ F') (A : CoefficientRgFiniteSource F) (e : CoefficientRgEdge) :
    (if h : e ∈ F then A ⟨e, h⟩ else 0) =
      if h : e ∈ F' then coefficientRgSourceExtendTo F F' A ⟨e, h⟩ else 0 := by
  classical
  by_cases h : e ∈ F
  · simp [coefficientRgSourceExtendTo, h, hFF' h]
  · by_cases h' : e ∈ F' <;> simp [coefficientRgSourceExtendTo, h, h']

/-- The embedding sends a coordinate basis vector to the basis vector
at the same edge in the larger finite set. -/
theorem coefficientRgSourceExtendTo_single {F F' : Finset CoefficientRgEdge}
    (hFF' : F ⊆ F') (e : F) :
    coefficientRgSourceExtendTo F F' (Pi.single e 1) =
      Pi.single (⟨e.1, hFF' e.2⟩ : F') 1 := by
  classical
  funext v
  change (if h : v.1 ∈ F then (Pi.single e 1 : CoefficientRgFiniteSource F) ⟨v.1, h⟩
    else (0 : ℂ)) = _
  by_cases hv : v.1 = e.1
  · have he : v = ⟨e.1, hFF' e.2⟩ := Subtype.ext hv
    subst v
    simp [e.2]
  · have ht : v ≠ ⟨e.1, hFF' e.2⟩ := fun he => hv (congrArg Subtype.val he)
    rw [Pi.single_eq_of_ne ht]
    split_ifs with h
    · exact Pi.single_eq_of_ne (fun he => hv (congrArg Subtype.val he)) _
    · rfl

/-- The labels of a Taylor coefficient can be read on their intrinsic
support and used in the exact source expansion on any larger finite set. -/
theorem coefficientRgSourceTuple_hasSum_of_powerSeries
    (G : (F : Finset CoefficientRgEdge) → CoefficientRgFiniteSource F → ℂ)
    {r : ℝ≥0∞}
    (hG : ∀ F, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (G F) p 0 r)
    (hcompat : ∀ {F F'} (_ : F ⊆ F') (A : CoefficientRgFiniteSource F),
      G F A = G F' (coefficientRgSourceExtendTo F F' A))
    {F : Finset CoefficientRgEdge} {A : CoefficientRgFiniteSource F}
    (hA : A ∈ Metric.eball 0 r) :
    HasSum (fun m => coefficientRgSourceTaylorSum m
      (fun e : Fin m → F => coefficientRgSourceTupleReadout G (fun i => (e i).1)) A)
      (G F A) := by
  obtain ⟨p, hp⟩ := hG F
  have heq (m : ℕ) (e : Fin m → F) :
      coefficientRgSourceTupleReadout G (fun i => (e i).1) =
        coefficientRgSourceTaylorReadout (G F) e := by
    let F₀ := coefficientRgSourceTupleSupport (fun i => (e i).1)
    have hs : F₀ ⊆ F := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact (e i).2
    let e₀ (i : Fin m) : F₀ :=
      ⟨(e i).1, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
    change coefficientRgSourceTaylorReadout (G F₀) e₀ =
      coefficientRgSourceTaylorReadout (G F) e
    have h0 : (0 : CoefficientRgFiniteSource F) ∈ Metric.eball 0 r :=
      Metric.mem_eball_self hp.r_pos
    exact coefficientRgSourceTaylorReadout_eq_of_extension
      (coefficientRgSourceExtendTo F₀ F) Metric.isOpen_eball h0
      hp.analyticOnNhd.contDiffOn_of_completeSpace (Eventually.of_forall (hcompat hs))
      e₀ e (fun i => coefficientRgSourceExtendTo_single hs (e₀ i))
  simpa only [heq] using coefficientRgSourceTaylor_hasSum_of_powerSeries hp hA

/-- A common ball of analytic representations of the physical source-only
and ultraviolet terms supplies the exact physical Taylor expansions with
one intrinsic coefficient per tuple (§5.5.1 [`sec:bulk-sources`]). -/
theorem coefficientRgSourceOnlyTuple_expansions_of_powerSeries [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    {r : ℝ≥0∞} :
    let U (F : Finset CoefficientRgEdge) := coefficientRgFirstStepUltravioletSource bulkKernel F
    let G (j : ℕ) (F : Finset CoefficientRgEdge) :=
      sourceRGSourceOnlyScaleTerm D shells H V₀ (F := F)
        (coefficientRgFirstStepSourceField bulkKernel D.shell.p) j
    (∀ F, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (U F) p 0 r) →
    (∀ j F, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (G j F) p 0 r) →
    ∀ (F : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource F), A ∈ Metric.eball 0 r →
      (∀ j, HasSum (fun m => coefficientRgSourceTaylorSum m
          (fun e : Fin m → F => coefficientRgSourceTupleReadout (G j) (fun i => (e i).1)) A)
          (G j F A)) ∧
      HasSum (fun m => coefficientRgSourceTaylorSum m
        (fun e : Fin m → F => coefficientRgSourceTupleReadout U (fun i => (e i).1)) A) (U F A) := by
  intro U G hU hG F A hA
  have hcompat {F F' : Finset CoefficientRgEdge}
      (hFF' : F ⊆ F') (B : CoefficientRgFiniteSource F) :=
    coefficientRgSourceOnly_terms_eq_of_extension D shells H V₀ bulkKernel B
      (coefficientRgSourceExtendTo F F' B) (coefficientRgSourceExtendTo_zeroExtension hFF' B)
  exact ⟨fun j => coefficientRgSourceTuple_hasSum_of_powerSeries (G j) (hG j)
    (fun h B => (hcompat h B).2 j) hA,
    coefficientRgSourceTuple_hasSum_of_powerSeries U hU (fun h B => (hcompat h B).1) hA⟩

/-! ## Statement

On a fixed finite source set the Taylor expansion is the mixed derivative
readout with one factorial. For a labeled tuple its coordinate directions
can be extended by zero from its own set of edges, preserving the larger
readout. Both physical source functions agree under that extension by
their exact definitions. The only analytic input is the existence of the
power-series representations on the stated ball. Uniform tree estimates
for these coefficients remain separate.
-/

end TiltedIsing.Impl.RG
