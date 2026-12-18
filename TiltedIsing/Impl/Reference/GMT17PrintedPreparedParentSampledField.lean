-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchorTransport
import TiltedIsing.Impl.RG.JetKernelOneStepEnlargedSampling
import Mathlib.Tactic

/-! # Sampling a restored prepared field on the actual cell lattice -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- Sample each original displacement of a finite prepared field at the
real inverse cell coordinate. The charge and the restoring phase stay
inside the finite field sum. -/
@[expose] noncomputable def preparedParentSampledField
    (D : InfraredShellData) (j : ℕ) (α : Fin 4) (t : Position) (F : PlaneField)
    (u : Fin 2 → ℤ) : ℂ :=
  F.sum fun v c =>
    let y := v.1 + t - chartCellSite α 0
    let z : ℂ := ⟨((y.1 : ℝ) + y.2) / 2, ((y.1 : ℝ) - y.2) / 2⟩
    c * (fermiPhase v.2 t * chartMajoranaInverseEntry v.2 α) *
      shellInverseFourierInterpolation (jetCircularSamplingCutoff (chartCellSamplingRadius D j))
        ((z.re, z.im) - ((u 0 : ℝ), (u 1 : ℝ)))

/-- At a retained occurrence, multiply the sampled field by its common
chart packet evaluated at the sampling index. -/
@[expose] noncomputable def preparedParentSampledOccurrenceTest (D : InfraredShellData)
    {j n : ℕ} (q : Probe j n) (t : Position) (i : Fin n) (F : PlaneField)
    (u : Fin 2 → ℤ) : ℂ :=
  preparedParentSampledField D j (q.color i) t F u *
    (preparedParentCellPacket D (q.packet i) (q.color i)).value
      (⟨(u 0 : ℝ), (u 1 : ℝ)⟩ : ℂ)

/-- The sampled lattice field has precisely the restored evaluation on
the common slow packet, including the fractional offsets in inherited
displacement stencils. Summability is supplied by exact circular sampling
on each of the finitely many original field occurrences. -/
theorem preparedParentSampledField_hasSum (D : InfraredShellData)
    {j n : ℕ} (q : Probe j n) (t : Position) (i : Fin n) (F : PlaneField) :
    HasSum (preparedParentSampledOccurrenceTest D q t i F)
      (preparedParentRestoredCellFieldTest D q t i F) := by
  classical
  let b := preparedParentCellPacket D (q.packet i) (q.color i)
  let d := chartCellSamplingRadius D j
  let z (v : Leg) : ℂ :=
    let y := v.1 + t - chartCellSite (q.color i) 0
    ⟨((y.1 : ℝ) + y.2) / 2, ((y.1 : ℝ) - y.2) / 2⟩
  let c (v : Leg) := F v * (fermiPhase v.2 t * chartMajoranaInverseEntry v.2 (q.color i))
  have hv (v : Leg) :
      HasSum (fun u : Fin 2 → ℤ => c v *
        shellInverseFourierInterpolation (jetCircularSamplingCutoff d)
          (((z v).re, (z v).im) - ((u 0 : ℝ), (u 1 : ℝ))) *
          b.value (⟨(u 0 : ℝ), (u 1 : ℝ)⟩ : ℂ)) (c v * b.value (z v)) := by
    have hchart : 2 * d < Real.pi := by
      have hadd := chartCellSamplingRadius_lt D j
      dsimp only [d]
      linarith
    simpa only [JetLowFunction.jet_zero, mul_assoc] using
      (b.jet_sampling_circularRadius (chartCellSamplingRadius_pos D j)
        (le_refl d) hchart JetMultiIndex.zero (z v)).mul_left (c v)
  have hsum := hasSum_sum (s := F.support) fun v _ => hv v
  have hr : (∑ v ∈ F.support, c v * b.value (z v)) =
      preparedParentRestoredCellFieldTest D q t i F := by
    simp only [preparedParentRestoredCellFieldTest, Finsupp.linearCombination_apply,
      Finsupp.sum, smul_eq_mul, b, z, c, mul_assoc]
  rw [← hr]
  apply hsum.congr_fun
  intro u
  simp only [preparedParentSampledOccurrenceTest, preparedParentSampledField,
    Finsupp.sum, Finset.sum_mul, b, c, z, d]

private theorem hasSum_sampledFactors {X : Type*} {n : ℕ}
    (f : Fin n → X → ℂ) (value : Fin n → ℂ) (h : ∀ i, HasSum (f i) (value i)) :
    HasSum (fun u : Fin n → X => ∏ i, f i (u i)) (∏ i, value i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => X)
    let head : X → ℂ := f 0
    let tail (u : Fin n → X) : ℂ := ∏ i, f i.succ (u i)
    have hh : HasSum head (value 0) := h 0
    have ht : HasSum tail (∏ i : Fin n, value i.succ) :=
      ih (fun i => f i.succ) (fun i => value i.succ) (fun i => h i.succ)
    have hp := hh.mul ht (summable_mul_of_summable_norm hh.summable.norm ht.summable.norm)
    rw [Fin.prod_univ_succ]
    apply (e.hasSum_iff (f := fun u => ∏ i, f i (u i))).mp
    refine hp.congr_fun ?_
    rintro ⟨x, u⟩
    simp only [Function.comp_apply, Fin.prod_univ_succ, head, tail]
    rfl

/-- Each retained occurrence contributes a separate lattice variable.
Their joint series reconstructs the original ordered tested word,
including when two original occurrences use the same site. -/
theorem preparedParentSampledWord_hasSum (D : InfraredShellData)
    {j n : ℕ} (q : Probe j n) (t : Position) (F : Fin n → PlaneField) :
    HasSum (fun u : Fin n → Fin 2 → ℤ =>
      ∏ i, preparedParentSampledOccurrenceTest D q t i (F i) (u i))
      (∏ i, preparedParentRestoredCellFieldTest D q t i (F i)) := by
  apply hasSum_sampledFactors
  intro i
  exact preparedParentSampledField_hasSum D q t i (F i)

end TiltedIsing.Impl.Reference.GMT17Printed
