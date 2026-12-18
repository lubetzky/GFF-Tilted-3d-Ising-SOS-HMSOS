-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeChiralBandSplit
import TiltedIsing.Impl.RG.ReferenceLatticeChiralLowModeMass
import Mathlib.Tactic

/-! # Scale-zero trace budget -/

public section

open scoped BigOperators Matrix.Norms.L2Operator

namespace TiltedIsing.Impl.RG

private theorem norm_trace_mul_rows_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X A : Matrix ι ι ℂ) (g : ι → ℂ) (b : ℝ) (hb : 0 ≤ b)
    (hrow : ∀ i, (∑ j, ‖A i j‖ ^ 2) ≤ b ^ 2) :
    ‖(X * (Matrix.diagonal g * A)).trace‖ ≤ ‖X‖ * b * ∑ i, ‖g i‖ := by
  have hcol (i : ι) : (∑ j, ‖X j i‖ ^ 2) ≤ ‖X‖ ^ 2 := by
    have h := X.l2_opNorm_mulVec (EuclideanSpace.single i (1 : ℂ))
    rw [PiLp.norm_single, norm_one, mul_one] at h
    have hv : X.mulVec (EuclideanSpace.single i (1 : ℂ)).ofLp = fun j => X j i := by
      ext j
      simp [Matrix.mulVec, dotProduct, EuclideanSpace.single,
        Finset.sum_ite_eq']
    have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [EuclideanSpace.norm_sq_eq, hv] at hs
    exact hs
  have hdiag (i : ι) : ‖(A * X) i i‖ ≤ b * ‖X‖ := by
    have hc : (∑ j, ‖A i j‖ * ‖X j i‖) ^ 2 ≤ (b * ‖X‖) ^ 2 := by
      rw [mul_pow]
      exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans
        (mul_le_mul (hrow i) (hcol i) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
    calc
      _ ≤ ∑ j, ‖A i j‖ * ‖X j i‖ := by
        simpa only [Matrix.mul_apply, norm_mul] using
          (norm_sum_le (Finset.univ : Finset ι) fun j => A i j * X j i)
      _ ≤ _ := (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)).mp hc
  rw [Matrix.trace_mul_comm X, Matrix.mul_assoc, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.diagonal_mul]
  calc
    _ ≤ ∑ i, ‖g i * (A * X) i i‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖g i‖ * (b * ‖X‖) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hdiag i) (norm_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

private theorem norm_sq_source_row_le {ι : Type*} [Fintype ι] (k : ι → ℤ × ℤ)
    (hk : Function.Injective k) (A : (ℤ × ℤ) →₀ ℂ) (i : ι) :
    (∑ j, ‖A (k i - k j)‖ ^ 2) ≤ ∑ p ∈ A.support, ‖A p‖ ^ 2 := by
  classical
  let f := fun j => k i - k j
  have hf : Function.Injective f := fun x y h => hk (sub_right_inj.mp h)
  let s := (Finset.univ : Finset ι).image f
  have hs : (∑ p ∈ s, ‖A p‖ ^ 2) = ∑ j, ‖A (k i - k j)‖ ^ 2 :=
    Finset.sum_image (fun _ _ _ _ h => hf h)
  rw [← hs]
  let u := s.filter (· ∈ A.support)
  have hu : (∑ p ∈ u, ‖A p‖ ^ 2) = ∑ p ∈ s, ‖A p‖ ^ 2 := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hpu
    have hps : p ∉ A.support := fun ha => hpu (Finset.mem_filter.mpr ⟨hp, ha⟩)
    simp [Finsupp.notMem_support_iff.mp hps]
  rw [← hu]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun p hp => (Finset.mem_filter.mp hp).2) (fun _ _ _ => sq_nonneg _)

/-- The scale-zero part is bounded in trace duality by
`C √V ‖A‖₂`, and hence by a common constant times `H²(A) + V`. -/
theorem referenceLatticeChiralScaleZero_trace_mul_le
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ S ∈ K, S.det ≠ 0)
    (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ S ∈ K, ∀ t : ℝ, 0 < t →
      ∀ (χ : ReferenceLatticeProfile) (hB : (t • S).det ≠ 0) (N : ℕ) (ω : Bool)
        (A : (ℤ × ℤ) →₀ ℂ),
        let B := t • S
        let ι := Fin (Fintype.card (ReferenceLatticeRetainedMode χ B hB N))
        ∀ X : Matrix ι ι ℂ,
          ‖(X * referenceLatticeChiralScaleMatrix χ B hB N ω 0 A).trace‖ ≤
            ‖X‖ * C * (referenceLatticeSourceH2Sq B A + referenceLatticeVolume B) := by
  classical
  obtain ⟨C, hC, hmass⟩ := referenceLatticeChiralScaleZero_mode_mass_bound K hK hdet hvol
  refine ⟨C / 2, by positivity, ?_⟩
  intro S hS t ht χ hB N ω A B ι X
  let V := referenceLatticeVolume B
  have hV : 0 ≤ V := (referenceLatticeVolume_pos B hB).le
  let b := Real.sqrt (∑ p ∈ A.support, ‖A p‖ ^ 2)
  let e := referenceLatticeModeEnumeration χ B hB N
  let g : ι → ℂ := fun i => referenceLatticeTorusScalePropagator χ B 0 ω (e i).1
  let P : Matrix ι ι ℂ := fun i j => A ((e i).1 - (e j).1)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hbsq : b ^ 2 = ∑ p ∈ A.support, ‖A p‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hrow (i : ι) : (∑ j, ‖P i j‖ ^ 2) ≤ b ^ 2 := by
    rw [hbsq]
    exact norm_sq_source_row_le _ (Subtype.val_injective.comp e.injective) A i
  have he : referenceLatticeChiralScaleMatrix χ B hB N ω 0 A =
      Matrix.diagonal g * P := by
    ext i j
    rw [Matrix.diagonal_mul]
    rfl
  have hg : (∑ i, ‖g i‖) ≤ C * V := by
    let f := fun k : ReferenceLatticeRetainedMode χ B hB N =>
      ‖referenceLatticeTorusScalePropagator χ B 0 ω k.1‖
    change (∑ i, f (e i)) ≤ C * V
    rw [e.sum_comp f]
    exact hmass S hS t ht χ hB N ω
  have hE : V * b ^ 2 ≤ referenceLatticeSourceH2Sq B A := by
    rw [hbsq]
    apply mul_le_mul_of_nonneg_left _ hV
    apply Finset.sum_le_sum
    intro p _
    have hp : 1 ≤ (1 + momentumNorm (referenceLatticePeriodicMomentum B p) ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (momentumNorm (referenceLatticePeriodicMomentum B p)),
        sq_nonneg (momentumNorm (referenceLatticePeriodicMomentum B p) ^ 2)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hp (sq_nonneg ‖A p‖)
  have hbudget : 2 * (V * b) ≤ referenceLatticeSourceH2Sq B A + V := by
    nlinarith [mul_nonneg hV (sq_nonneg (b - 1))]
  rw [he]
  calc
    _ ≤ ‖X‖ * b * (∑ i, ‖g i‖) := norm_trace_mul_rows_le X P g b hb hrow
    _ ≤ ‖X‖ * b * (C * V) := mul_le_mul_of_nonneg_left hg (by positivity)
    _ = (‖X‖ * (C / 2)) * (2 * (V * b)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbudget (by positivity)

end TiltedIsing.Impl.RG
