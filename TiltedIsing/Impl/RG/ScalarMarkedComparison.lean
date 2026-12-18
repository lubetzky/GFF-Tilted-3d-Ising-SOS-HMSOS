-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightShellMoments
import Mathlib.Tactic

/-! # Order-two marked comparison, finite-row estimate

This is the finite-row summation adapter for the order-two estimate in the proof of Lemma 5.52 [`lem:low-momentum-density-comparison`]. It applies the connecting-weight estimate (copied read-only,
`CommonSignedTreeTorusT3SuccessorHeightShellMoments.lean`) before the
lattice and plane rows are summed. The extraction of these rows from
`Packet9ScalarGroups` is a separate bridge.
-/

@[expose] public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- For the one relative offset in an order-two row, the source's diameter weight is exactly
the connecting weight at that displacement. This is the geometric part of extracting the
`m = 2`, `n = 0` row masses from `Packet9ScalarGroups.mass`. -/
theorem packet9ScalarSingletonDiameter {X : Type*} (position : X → Plane)
    (u : Fin 1 → X) :
    Metric.diam (insert (0 : Plane) (Set.range (position ∘ u))) = ‖position (u 0)‖ := by
  have hrange : Set.range (position ∘ u) = {position (u 0)} := by
    ext y
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      congr 1
      exact Subsingleton.elim i 0
    · intro hy
      exact ⟨0, hy.symm⟩
  rw [hrange]
  have hinsert : insert (0 : Plane) {position (u 0)} =
      ({0, position (u 0)} : Set Plane) := by
    ext y
    simp
  calc
    Metric.diam (insert (0 : Plane) {position (u 0)}) =
        Metric.diam ({0, position (u 0)} : Set Plane) := congrArg Metric.diam hinsert
    _ = dist 0 (position (u 0)) := Metric.diam_pair
    _ = ‖position (u 0)‖ := by simp [dist_eq_norm]

/-- Rewriting the one-offset source weight to the connecting weight used by the multiplier
bound. -/
theorem packet9ScalarSingletonWeight_eq_connectingWeight {X : Type*}
    (position : X → Plane) (u : Fin 1 → X) (κ s : ℝ) :
    Real.exp (κ * Real.sqrt
      (s * Metric.diam (insert (0 : Plane) (Set.range (position ∘ u))))) =
      packet8ConnectingWeight κ s (position (u 0)) := by
  rw [packet9ScalarSingletonDiameter]
  rfl

/-- The signed Fourier multiplier carried by one marked row. -/
noncomputable def packet9ScalarMarkedRowMultiplier {ι : Type*} [Fintype ι]
    (L : ι → (ℤ × ℤ) → ℂ) (μ : ι → Measure Plane) (C : ι → Plane → ℂ)
    (p : Plane) : ℂ :=
  ∑ i, packet8SignedShellMultiplier (L i) (μ i) (C i) p

/-- Sum the per-row order-two bounds after applying the connecting-weight estimate to each row.
The common `B` is the sum of the lattice and plane connecting-weight masses; the conclusion is the
zero-momentum bound and the first-difference bound of (two-density-shell), the proof of Lemma 5.52 [`lem:low-momentum-density-comparison`].
This theorem is the analytic summation step used once the actual scalar marked groups have been
identified with their displacement kernels. -/
theorem packet9ScalarMarkedRowMultiplier_bounds_of_connectingWeight
    {ι : Type*} [Fintype ι]
    (L : ι → (ℤ × ℤ) → ℂ) (μ : ι → Measure Plane) (C : ι → Plane → ℂ)
    {a s B : ℝ} (ha : 0 < a) (hs : 0 < s)
    (hC : ∀ i, AEStronglyMeasurable (C i) (μ i))
    (hWL : ∀ i, Integrable
      (fun x => packet8ConnectingWeight a s (packet8LatticePosition x) * ‖L i x‖)
      Measure.count)
    (hWC : ∀ i, Integrable
      (fun x => packet8ConnectingWeight a s x * ‖C i x‖) (μ i))
    (hMass : ∑ i,
      ((∫ x, packet8ConnectingWeight a s (packet8LatticePosition x) * ‖L i x‖ ∂Measure.count) +
        ∫ x, packet8ConnectingWeight a s x * ‖C i x‖ ∂(μ i)) ≤ B) :
    let K := max 1 (2 / a ^ 2) * B
    ‖packet9ScalarMarkedRowMultiplier L μ C 0‖ ≤ K ∧
    ∀ p : Plane,
      ‖packet9ScalarMarkedRowMultiplier L μ C p -
          packet9ScalarMarkedRowMultiplier L μ C 0‖ ≤
        (2 * K) * min 1 (‖p‖ / s) := by
  classical
  let A : ℝ := max 1 (2 / a ^ 2)
  let mass : ι → ℝ := fun i =>
    (∫ x, packet8ConnectingWeight a s (packet8LatticePosition x) * ‖L i x‖ ∂Measure.count) +
      ∫ x, packet8ConnectingWeight a s x * ‖C i x‖ ∂(μ i)
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  have hmass_nonneg (i : ι) : 0 ≤ mass i := by
    dsimp [mass]
    exact add_nonneg
      (integral_nonneg fun x => by unfold packet8ConnectingWeight; positivity)
      (integral_nonneg fun x => by unfold packet8ConnectingWeight; positivity)
  have hzero (i : ι) :
      ‖packet8SignedShellMultiplier (L i) (μ i) (C i) 0‖ ≤ A * mass i := by
    have h := packet8SignedShellMultiplier_bounds_of_connectingWeight
      (L i) (μ i) (C i) ha hs (hC i) (hWL i) (hWC i) (le_of_eq rfl)
    simpa [A, mass] using h.1
  have hdiff (i : ι) (p : Plane) :
      ‖packet8SignedShellMultiplier (L i) (μ i) (C i) p -
          packet8SignedShellMultiplier (L i) (μ i) (C i) 0‖ ≤
        (2 * (A * mass i)) * min 1 (‖p‖ / s) := by
    have h := packet8SignedShellMultiplier_bounds_of_connectingWeight
      (L i) (μ i) (C i) ha hs (hC i) (hWL i) (hWC i) (le_of_eq rfl)
    simpa [A, mass, mul_assoc] using h.2 p
  have hMass' : ∑ i, mass i ≤ B := by
    simpa [mass] using hMass
  have hzero_sum :
      ‖packet9ScalarMarkedRowMultiplier L μ C 0‖ ≤ A * B := by
    calc
      _ ≤ ∑ i, ‖packet8SignedShellMultiplier (L i) (μ i) (C i) 0‖ := by
        simp only [packet9ScalarMarkedRowMultiplier]
        exact norm_sum_le _ _
      _ ≤ ∑ i, A * mass i := Finset.sum_le_sum fun i _ => hzero i
      _ = A * ∑ i, mass i := by rw [Finset.mul_sum]
      _ ≤ A * B := mul_le_mul_of_nonneg_left hMass' hA
  have hdiff_sum (p : Plane) :
      ‖packet9ScalarMarkedRowMultiplier L μ C p -
          packet9ScalarMarkedRowMultiplier L μ C 0‖ ≤
        (2 * (A * B)) * min 1 (‖p‖ / s) := by
    have hsub :
        packet9ScalarMarkedRowMultiplier L μ C p -
            packet9ScalarMarkedRowMultiplier L μ C 0 =
          ∑ i, (packet8SignedShellMultiplier (L i) (μ i) (C i) p -
            packet8SignedShellMultiplier (L i) (μ i) (C i) 0) := by
      simp [packet9ScalarMarkedRowMultiplier, Finset.sum_sub_distrib]
    rw [hsub]
    calc
      _ ≤ ∑ i, ‖packet8SignedShellMultiplier (L i) (μ i) (C i) p -
          packet8SignedShellMultiplier (L i) (μ i) (C i) 0‖ := norm_sum_le _ _
      _ ≤ ∑ i, (2 * (A * mass i)) * min 1 (‖p‖ / s) :=
        Finset.sum_le_sum fun i _ => hdiff i p
      _ = (2 * A * min 1 (‖p‖ / s)) * ∑ i, mass i := by
        rw [Finset.mul_sum]
        congr 1
        funext i
        ring
      _ ≤ (2 * A * min 1 (‖p‖ / s)) * B := by
        have hcoef : 0 ≤ 2 * A * min 1 (‖p‖ / s) := by positivity
        exact mul_le_mul_of_nonneg_left hMass' hcoef
      _ = (2 * (A * B)) * min 1 (‖p‖ / s) := by ring
  refine ⟨?_, ?_⟩
  · simpa [A, packet9ScalarMarkedRowMultiplier] using hzero_sum
  · intro p
    simpa [A, packet9ScalarMarkedRowMultiplier] using hdiff_sum p

end TiltedIsing.Impl.RG

end
