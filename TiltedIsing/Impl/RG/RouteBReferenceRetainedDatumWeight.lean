-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRetainedDatumFibre
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocationWord
public import TiltedIsing.Impl.RG.JetKernelOneStepNormalizedContraction
public import TiltedIsing.Impl.Reference.PlaneScalars
import TiltedIsing.Impl.RG.JetKernelOneStepConservation
import Mathlib.Tactic

/-! # Coefficients in the conserved retained-datum regrouping -/

public section

open Classical
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- After the child Fourier read, the source factorial of each owner cancels the
corresponding child denominator. The normalized contraction cancels the exterior
factorial and leaves one inverse field factorial per local input permutation. -/
theorem routeB_allocatedReceiverWeight
    (D : AdaptedInfraredCutoffData) {r m q f : ℕ}
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+f))
    (owner : Fin m → Fin (r+1)) :
    let n v := (item5AllocationSlots owner v).length
    let k v := (A.words v).length
    ((((r+1).factorial : ℂ)⁻¹ * (m.factorial : ℂ)⁻¹) *
        (∏ v, ((n v).factorial : ℂ)) *
        ((f.factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization A)) *
      (∏ v, (packet7C3SeedPhysicalFactor D (k v) : ℂ) / ((n v).factorial : ℂ)) =
    (((r+1).factorial : ℂ)⁻¹ * (m.factorial : ℂ)⁻¹) *
      (∏ v, ((k v).factorial : ℂ)⁻¹) *
      ((packet7C3SeedPhysicalFactor D f : ℂ) *
        (((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ r) *
          ((((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^ q))) := by
  intro n k
  have hCount : ∑ v, k v = f + 2 * q := by
    have h : ∑ v, k v = q + q + f := by
      simpa [k] using jetKernelOneStep_sum_occurrences A (fun _ => (1 : ℕ))
    omega
  rw [← prod_packet7C3SeedPhysicalFactor_complex D k f q hCount]
  have hF : (f.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hN : (∏ v, ((n v).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hNorm : (f.factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization A =
      (∏ v, ((k v).factorial : ℂ))⁻¹ := by
    change (f.factorial : ℂ)⁻¹ * ((f.factorial : ℂ) / ∏ v, ((k v).factorial : ℂ)) = _
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hF, one_mul]
  rw [hNorm]
  simp only [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  calc
    _ = ((∏ v, ((n v).factorial : ℂ)) * (∏ v, ((n v).factorial : ℂ))⁻¹) *
        ((((r+1).factorial : ℂ)⁻¹ * (m.factorial : ℂ)⁻¹) *
          (∏ v, ((k v).factorial : ℂ))⁻¹ *
          ∏ v, (packet7C3SeedPhysicalFactor D (k v) : ℂ)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hN, one_mul]

/-- The datum-to-pick equivalence preserves the retained field degree and the condition
that a one-vertex term has a fast pair. The one-vertex condition singles out canonical
self contractions. A pairless one-vertex term belongs to the carry. -/
noncomputable def routeBContractedDatumPickEquiv
    {r m f : ℕ} {d src : Fin (r+1) → ℕ}
    (legs : ∀ v, Fin (d v+2) → SelectedPlaneLeg)
    (π : ∀ v, Equiv.Perm (Fin (d v+2))) (he : ∀ v, Even (d v+2))
    (keep : Fin m ≃ Σ v, Fin (src v))
    (hkeep : ∀ v, StrictMono (fun k => keep.symm ⟨v,k⟩))
    (relabel : ∀ K : NativePositionRetainedSubset (fun v => d v+2) (fun v l => (legs v l).1),
      Equiv.Perm (Fin K.degree)) :=
  let E := routeBRetainedDatumPickEquiv legs π he keep hkeep relabel
  E.subtypeEquiv
    (p := fun x => x.1.degree = f ∧ (r = 0 → 0 < x.1.pairs))
    (q := fun x => x.1.val.external = f ∧ (r = 0 → 0 < x.1.val.pairs))
    (fun x => by
      change (x.1.degree = f ∧ (r = 0 → 0 < x.1.pairs)) ↔
        ((planeLatticeDatum x.1 π he).external = f ∧ (r = 0 → 0 < (planeLatticeDatum x.1 π he).pairs))
      rw [planeLatticeDatum_external, planeLatticeDatum_pairs])

/-- Once each local permutation is transported to the same plane summand, the normalized
sum over the contracted lattice fibres contributes one copy of the retained plane fibre. -/
theorem routeB_retainedDatumPick_average
    {r m f : ℕ} {d src : Fin (r+1) → ℕ}
    (legs : ∀ v, Fin (d v+2) → SelectedPlaneLeg) (he : ∀ v, Even (d v+2))
    (keep : Fin m ≃ Σ v, Fin (src v))
    (hkeep : ∀ v, StrictMono (fun k => keep.symm ⟨v,k⟩))
    (relabel : (∀ v, Equiv.Perm (Fin (d v+2))) →
      ∀ K : NativePositionRetainedSubset (fun v => d v+2) (fun v l => (legs v l).1),
        Equiv.Perm (Fin K.degree))
    (row : {x : Σ K : NativePositionRetainedSubset (fun v => d v+2) (fun v l => (legs v l).1),
      FiniteWindowRetainedPickFibre K // x.1.degree = f ∧ (r = 0 → 0 < x.1.pairs)} → ℂ) :
    let E π := routeBContractedDatumPickEquiv (f := f) legs π he keep hkeep (relabel π)
    (∑ π, (∏ v, ((d v+2).factorial : ℂ)⁻¹) * (∑' a, row ((E π).symm a))) = ∑' a, row a := by
  intro E
  have hSum (π) : (∑' a, row ((E π).symm a)) = ∑' a, row a := (E π).symm.tsum_eq row
  simp_rw [hSum]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_pi]
  simp only [Fintype.card_perm, Fintype.card_fin, Nat.cast_prod, Finset.prod_inv_distrib]
  rw [← mul_assoc, mul_inv_cancel₀, one_mul]
  exact Finset.prod_ne_zero_iff.mpr fun v _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
