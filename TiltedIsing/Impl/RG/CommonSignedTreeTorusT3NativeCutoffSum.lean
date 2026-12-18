-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeCutoffVertex
public import TiltedIsing.Impl.RG.JetKernelOneStepFinite
import TiltedIsing.Impl.RG.RenormalizedTreeVertexBBF
import Mathlib.Tactic

/-! # Exact finite sum of the native contracted vertex -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- Truncate the production operator in the internal occurrence slots.
The native finite multilinear contraction, its output alternation and
the labelled source allocation are evaluated before choosing row addresses. -/
@[expose] noncomputable def physicalT3FiniteNativeContraction {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s+1)) (q + q + n)) (word : SourceWord)
    (S : Finset (Fin (q + q) → JetLeg × (ℤ × ℤ)))
    (mask : (i : Fin (s+1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ) (U : SourceWord → Raw)
    (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) : ℂ :=
  ((s+1).factorial : ℂ)⁻¹ * allocate word U (fun K =>
    jetKernelOneStepAlternating (fun b y =>
      jetKernelOneStepDatumNormalization a *
        jetKernelOneStepFiniteContraction a g S (sourceRGRawMaskedInput a mask K) b y) α x)

/-- The independently evaluated finite contraction equals the sum over
its production occurrences. The covariance in each channel is the
selected matrix of the finite multilinear operator. -/
theorem physicalT3FiniteNativeContraction_eq_productionSum {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s+1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length) (word : SourceWord)
    (S : Finset (Fin (q + q) → JetLeg × (ℤ × ℤ)))
    (mask : (i : Fin (s+1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ) (U : SourceWord → Raw)
    (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    physicalT3FiniteNativeContraction a word S mask g U α x =
      ∑ p : PhysicalT3ProductionVertex a word S, physicalT3ProductionVertexWeight mask g U α x p := by
  have hC (C : Matrix (Fin q) (Fin q) ℂ) :
      renormalizedVertexCumulant a C =
        ∑ h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex,
          renormalizedVertexBBFChannel a C h.1.val h.2.val := by
    rw [renormalizedVertexCumulant_eq_bbf a heven, Fintype.sum_sigma]
    refine (Finset.sum_coe_sort _ _).symm.trans ?_
    apply Finset.sum_congr rfl
    intro T _
    exact (Finset.sum_coe_sort _ _).symm
  unfold physicalT3FiniteNativeContraction allocate jetKernelOneStepAlternating
  simp only [jetKernelOneStepFiniteContraction_apply, hC]
  simp only [PhysicalT3ProductionVertex, Fintype.sum_prod_type, physicalT3ProductionVertexWeight]
  simp_rw [← Finset.sum_coe_sort S]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.sum_congr rfl
  intro π _
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro h _
  unfold physicalT3CutoffVertexFactor
  rw [mul_inv_rev]
  ring

/-- The full weight-preserving address correspondence assembles this
finite native vertex. There is one row per production occurrence. -/
theorem physicalT3FiniteNativeContraction_eq_childWordSum {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s+1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length) (word : SourceWord)
    (S : Finset (Fin (q + q) → JetLeg × (ℤ × ℤ)))
    (mask : (i : Fin (s+1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ) (U : SourceWord → Raw)
    (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    letI := Fintype.ofEquiv (PhysicalT3ProductionVertex a word S)
      (physicalT3CutoffVertexEquiv a word S α x)
    physicalT3FiniteNativeContraction a word S mask g U α x =
      ∑ v : PhysicalT3CutoffVertex a word S α x, v.weight mask g U := by
  let e := physicalT3CutoffVertexEquiv a word S α x
  let _ : Fintype (PhysicalT3CutoffVertex a word S α x) := Fintype.ofEquiv _ e
  change _ = ∑ v : PhysicalT3CutoffVertex a word S α x, v.weight mask g U
  rw [physicalT3FiniteNativeContraction_eq_productionSum a heven]
  rw [← Equiv.sum_comp e]
  exact Finset.sum_congr rfl (fun p _ => (physicalT3CutoffVertexEquiv_weight
    a word S α x mask g U p).symm)

end TiltedIsing.Impl.RG.Packet3
