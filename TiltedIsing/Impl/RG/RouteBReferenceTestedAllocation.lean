-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceTestedFibres
public import TiltedIsing.Impl.RG.RouteBVacuumAllocationSum
import all TiltedIsing.Impl.RG.RouteBReferenceScalarAllocationComparison

/-! # Signed tested contraction at a fixed all-order allocation -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- Summing the tested BBF family at fixed arity, colour and owner assignment
gives the tested allocated contraction. The owner assignment includes every
source ordinal even when some edge coordinates coincide. -/
theorem packet9RouteB_testedAllocation_hasSum
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    {m r : ℕ} (d : SourceRGVacuumColorDatum (r + 1)) (owner : Fin m → Fin (r + 1))
    (weight : (Fin m → CoefficientRgEdge) → ℂ) :
    let J := BulkVacuumOccurrences d ×
      JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex
    let word (e : Fin m → CoefficientRgEdge) := List.ofFn e
    let alloc (e : Fin m → CoefficientRgEdge) := owner ∘ Fin.cast (List.length_ofFn (f := e))
    let row (e : Fin m → CoefficientRgEdge) (u : J) :=
      bulkVacuumBBFRow G U (word e) ⟨r, d, alloc e, u.1, u.2⟩
    (∀ e, Summable (fun u => ‖row e u‖)) →
    Summable (fun u : (Fin m → CoefficientRgEdge) × J => ‖weight u.1 * row u.1 u.2‖) →
    HasSum (fun u : (Fin m → CoefficientRgEdge) × J => weight u.1 * row u.1 u.2)
      (∑' e, weight e *
        ((((r + 1).factorial : ℂ)⁻¹ * (((word e).length.factorial : ℂ)⁻¹) *
          ∏ i, ((subword (word e) (alloc e) i).length.factorial : ℂ)) *
          sourceRGVacuumContraction G (r + 1) d (fun i => U (subword (word e) (alloc e) i)))) := by
  intro J word alloc row hWord hTest
  have hRow (e : Fin m → CoefficientRgEdge) :=
    (bulkVacuumBBFRow_hasSum_fixedAllocation_of_summable G U (word e) r d (alloc e)
      (hWord e)).mul_left (weight e)
  have hSum := hTest.of_norm.hasSum.prod_fiberwise hRow
  exact hTest.of_norm.hasSum_iff.mpr hSum.tsum_eq.symm

/-- In the fibre used by the all-order reference comparison, the signed
sum of tested lattice rows is the tested contraction with the entire
ordered allocation held fixed. -/
theorem packet9RouteB_testedAllocation_fibre_eq
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    {m r : ℕ} (d : SourceRGVacuumColorDatum (r + 1)) (owner : Fin m → Fin (r + 1))
    (weight : (Fin m → CoefficientRgEdge) → ℂ) :
    let I := Σ e : Fin m → CoefficientRgEdge, BulkVacuumRowIndex (List.ofFn e).length
    let root (u : I) : Σ k : ℕ, SourceRGVacuumColorDatum (k + 1) × (Fin m → Fin (k + 1)) :=
      ⟨u.2.1, u.2.2.1, u.2.2.2.1 ∘ Fin.cast List.length_ofFn.symm⟩
    let tested (u : I) := weight u.1 * bulkVacuumBBFRow G U (List.ofFn u.1) u.2
    (∀ e : Fin m → CoefficientRgEdge,
      Summable (fun u => ‖bulkVacuumBBFRow G U (List.ofFn e) u‖)) →
    Summable (fun u => ‖tested u‖) →
    (∑' u : {u // root u = ⟨r, d, owner⟩}, tested u.val) =
      ∑' e, let w := List.ofFn e
        let own := owner ∘ Fin.cast (List.length_ofFn (f := e))
        weight e *
          ((((r + 1).factorial : ℂ)⁻¹ * (w.length.factorial : ℂ)⁻¹ *
            ∏ i, ((subword w own i).length.factorial : ℂ)) *
            sourceRGVacuumContraction G (r + 1) d (fun i => U (subword w own i))) := by
  intro I root tested hWord hTest
  let E : I ≃ (Fin m → CoefficientRgEdge) × BulkVacuumRowIndex m :=
    Equiv.sigmaEquivProdOfEquiv fun e =>
      Equiv.sigmaCongrRight fun k =>
        Equiv.sigmaCongrRight fun a =>
          Equiv.sigmaCongr
            (Equiv.arrowCongr (finCongr (List.length_ofFn (f := e))) (Equiv.refl (Fin (k + 1))))
            (fun _ => Equiv.refl _)
  let L (x : (Fin m → CoefficientRgEdge) × BulkVacuumRowIndex m) :
      Σ k : ℕ, SourceRGVacuumColorDatum (k + 1) × (Fin m → Fin (k + 1)) :=
    ⟨x.2.1, x.2.2.1, x.2.2.2.1⟩
  let a : Σ k : ℕ, SourceRGVacuumColorDatum (k + 1) × (Fin m → Fin (k + 1)) := ⟨r, d, owner⟩
  have hE (u : I) : root u = L (E u) := rfl
  let EK : {u : I // root u = a} ≃
      {x : (Fin m → CoefficientRgEdge) × BulkVacuumRowIndex m // L x = a} :=
    E.subtypeEquiv fun u => by rw [hE u]
  let K := (allocationFibreEquiv (I := Fin m → CoefficientRgEdge) a).trans EK.symm
  rw [← K.tsum_eq (fun u => tested u.val)]
  have hEval (x : (Fin m → CoefficientRgEdge) × (BulkVacuumOccurrences d ×
      JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)) :
      tested (K x).val = weight x.1 *
        bulkVacuumBBFRow G U (List.ofFn x.1)
          ⟨r, d, owner ∘ Fin.cast (List.length_ofFn (f := x.1)), x.2.1, x.2.2⟩ := rfl
  simp_rw [hEval]
  refine (packet9RouteB_testedAllocation_hasSum G U d owner weight ?_ ?_).tsum_eq
  · intro e
    apply (hWord e).comp_injective
    intro u v he
    simpa only [Sigma.mk.inj_iff, heq_iff_eq, true_and, Prod.mk.eta] using he
  · have hCompose : Summable (fun x : (Fin m → CoefficientRgEdge) × (BulkVacuumOccurrences d ×
        JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) =>
        ‖tested (K x).val‖) :=
      hTest.comp_injective (Subtype.val_injective.comp K.injective)
    simpa only [hEval] using hCompose

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
