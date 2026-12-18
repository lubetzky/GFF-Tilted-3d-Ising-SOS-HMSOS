-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeZeroSectorTransferSum

/-! # Finite transfer sums outside the zero sector -/

public section

open Classical Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

/-- The contribution of all nonzero transfer assignments in the finite cutoff
sum vanishes when each such assignment supplies a nonzero leg alongside a
zero leg. The transfer weights are summable and independent of the cutoff. -/
theorem referenceLatticeCarrierGroupedWickFiniteNonzeroSum_tendsto_zero
    (profile : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S ∈ K)
    (a : ℝ) (ha : 0 < a) (hB : (a • S).det ≠ 0)
    {V : Type*} [Fintype V] [LinearOrder V] (degree : V → ℕ)
    (r : ℕ) (v : (ℤ × ℤ) → ℂ) (hv : Summable (fun p => ‖v p‖))
    (χ : (Fin r → ℤ × ℤ) → (x : V) → Fin (degree x) → Bool)
    (p : (Fin r → ℤ × ℤ) → (x : V) → Fin (degree x) → ℤ × ℤ)
    (z : (Fin r → ℤ × ℤ) → V → Bool)
    (hz : ∀ t x i, z t x = decide (p t x i = 0))
    (T : ℕ → Finset (ℤ × ℤ))
    (hlegs : ∀ t : Fin r → ℤ × ℤ, (∃ i, t i ≠ 0) →
      ∃ (x y : V) (i : Fin (degree x)) (j : Fin (degree y)),
        p t x i = 0 ∧ p t y j ≠ 0) :
    Tendsto (fun N => ∑ t : Fin r → {q // q ∈ T N},
      (∏ i, v (t i).val) *
        (if ∃ i, (t i).val ≠ 0 then referenceLatticeCarrierGroupedWickWeight
          (referenceLatticeDatum profile (a • S) hB N) degree
          (χ (fun i => (t i).val)) (p (fun i => (t i).val)) else 0))
      atTop (𝓝 0) := by
  classical
  have h := referenceLatticeCarrierGroupedWickTransferSum_tendsto_zero
    profile K hK hdet hvol S hS a ha hB degree r v hv χ p z hz
    (fun N t => (∀ i, t i ∈ T N) ∧ ∃ i, t i ≠ 0)
    (fun _ t ht => hlegs t ht.2)
  convert h using 1
  funext N
  rw [referenceLatticeFiniteTransferSum_eq_tsum (T N)
    (fun t => (∏ i, v (t i)) *
      (if ∃ i, t i ≠ 0 then referenceLatticeCarrierGroupedWickWeight
        (referenceLatticeDatum profile (a • S) hB N) degree (χ t) (p t) else 0))]
  apply tsum_congr
  intro t
  by_cases ht : ∀ i, t i ∈ T N <;> by_cases hn : ∃ i, t i ≠ 0 <;>
    simp [ht, hn]

/-- Subtracting the all-zero sector leaves precisely the nonzero transfer
assignments, including when zero is absent from the finite cutoff set. -/
theorem referenceLatticeFiniteTransferSum_sub_zeroSector
    {A : Type*} [Zero A] [DecidableEq A] {r : ℕ}
    (T : Finset A) (F : (Fin r → A) → ℂ) :
    (∑ t : Fin r → {q // q ∈ T}, F (fun i => (t i).val)) -
      (∑ t : Fin r → {q // q ∈ T},
        if ∀ i, (t i).val = 0 then F (fun i => (t i).val) else 0) =
      ∑ t : Fin r → {q // q ∈ T},
        if ∃ i, (t i).val ≠ 0 then F (fun i => (t i).val) else 0 := by
  classical
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : ∀ i, (t i).val = 0
  · simp [h]
  · have hn : ∃ i, (t i).val ≠ 0 := by simpa using h
    simp [h, hn]

end TiltedIsing.Impl.RG
