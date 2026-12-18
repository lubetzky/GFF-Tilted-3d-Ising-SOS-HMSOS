-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! # Marking one endpoint in the physical raw step -/

public section

namespace TiltedIsing.Impl.RG

open Classical

/-- Marking a single differentiated endpoint in the finite product of raw
coefficients at fixed internal positions (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceMarkedEndpoint_hasDerivAt_of_slotDerivatives {r : ℕ}
    (V K : Fin r → ℂ) (δ : Fin r → ℂ → ℂ)
    (hδ : ∀ i, HasDerivAt (δ i) (K i) 0) (h₀ : ∀ i, δ i 0 = 0) :
    HasDerivAt (fun t => ∏ i, (V i + δ i t))
      (∑ i, (∏ k ∈ (Finset.univ : Finset (Fin r)).erase i, V k) * K i) 0 := by
  simpa only [h₀, add_zero, smul_eq_mul] using
    (HasDerivAt.fun_finsetProd (u := Finset.univ)
      (f := fun i t => V i + δ i t) (fun i _ => (hδ i).const_add (V i)))

/-- Only the positive-contraction part of the actual Gaussian step. -/
@[expose] noncomputable def sourceRGRawContractedStep {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (V : SourceRGRawKernel) : SourceRGRawKernel :=
  fun n α x =>
    (∑' z : JetKernelOneStepCanonicalSelfIndex,
        sourceRGRawColorContraction g 1 z.datum (fun _ => V) n α x) +
      ∑' r : ℕ, ∑' d : JetKernelOneStepColorDatum (r + 2),
        (Nat.factorial (r + 2) : ℂ)⁻¹ *
          sourceRGRawColorContraction g (r + 2) d (fun _ => V) n α x

/-- The candidate one-source derivative of the positive-contraction part.
Each color term is evaluated with exactly one marked endpoint. -/
@[expose] noncomputable def sourceRGRawMarkedContraction {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (V K : SourceRGRawKernel) : SourceRGRawKernel :=
  fun n α x =>
    (∑' z : JetKernelOneStepCanonicalSelfIndex,
        sourceRGRawColorContraction g 1 z.datum (fun _ => K) n α x) +
      ∑' r : ℕ, ∑' d : JetKernelOneStepColorDatum (r + 2),
        (Nat.factorial (r + 2) : ℂ)⁻¹ *
          ∑ i : Fin (r + 2),
            sourceRGRawColorContraction g (r + 2) d
              (Function.update (fun _ => V) i K) n α x

/-- Analytic and absolute summation input for the differentiated contraction
on the actual raw source flow at the specified scale. The unmarked endpoint
is the physical zero-source input, and the mark is its running source
derivative. -/
@[expose] def CoefficientRgPhysicalSourceContractedDerivative
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    {F : Finset CoefficientRgEdge} (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (a : CoefficientRgFiniteSource F) (j : ℕ) : Prop :=
  let δ := sourceRGSourceFieldDifference D shells H V₀ δ₀ j
  let V := (sourceRGSourceFreeInput D shells H V₀ j).value
  let g := sourceRGPairing D shells j
  ∀ n α x, HasDerivAt
    (fun t : ℂ => sourceRGRawContractedStep g (sourceRGRawAdd V (δ (t • a))) n α x)
    (sourceRGRawMarkedContraction g V (sourceRGRawOneSource δ a) n α x) 0

/-- Once differentiation through the contracted sums is justified, the
physical raw recursion differentiates to the free term plus the marked
contraction, followed by the same field normalization. -/
theorem sourceRGSourceFieldDifference_oneSource_succ_of_contractedDerivative
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    {F : Finset CoefficientRgEdge} (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (a : CoefficientRgFiniteSource F) (j : ℕ)
    (hδ : ∀ n α x, DifferentiableAt ℂ
      (fun t : ℂ => sourceRGSourceFieldDifference D shells H V₀ δ₀ j (t • a) n α x) 0)
    (hK : CoefficientRgPhysicalSourceContractedDerivative D shells H V₀ δ₀ a j) :
    let δ := sourceRGSourceFieldDifference D shells H V₀ δ₀ j
    let V := (sourceRGSourceFreeInput D shells H V₀ j).value
    let g := sourceRGPairing D shells j
    let K := sourceRGRawOneSource δ a
    sourceRGRawOneSource (sourceRGSourceFieldDifference D shells H V₀ δ₀ (j + 1)) a =
      sourceRGRawNormalize (H.normalization j)
        (sourceRGRawAdd K (sourceRGRawMarkedContraction g V K)) := by
  intro δ V g K
  funext n α x
  have hfree : HasDerivAt (fun t : ℂ => V n α x + δ (t • a) n α x) (K n α x) 0 :=
    (hδ n α x).hasDerivAt.const_add (V n α x)
  have hsum := (hfree.add (hK n α x)).sub_const
    ((V n α x) + sourceRGRawContractedStep g V n α x)
  have hnorm := hsum.const_mul ((H.normalization j)⁻¹ ^ (n / 2))
  unfold sourceRGRawOneSource
  simpa only [sourceRGSourceFieldDifference, sourceRGRawNormalize, sourceRGRawAdd,
    sourceRGRawSub, sourceRGRawGaussianStep, sourceRGRawContractedStep, Pi.add_apply, add_assoc] using hnorm.deriv

/-! ## Statement

The proof of Proposition 5.31 [`prop:source-flow-bound`] differentiates one source at zero along the physical bulk
flow. Each fixed product has one marked slot. The derivative input states
the interchange with all the contracted sums at that scale. The successor
identity applies it to the raw physical recursion with its prescribed
history and leaves the endpoint count and field normalization intact.
-/

end TiltedIsing.Impl.RG
