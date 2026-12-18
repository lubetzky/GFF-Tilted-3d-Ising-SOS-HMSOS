-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeZeroSectorFiniteSum

/-! # Zero-source and interaction legs in the zero-sector argument -/

public section

open Classical Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

/-- A source vertex has one leg and an interaction vertex has two legs. -/
@[expose] def referenceLatticeZeroSectorDegree {m r : ℕ} : Fin m ⊕ₗ Fin r → ℕ
  | .inl _ => 1
  | .inr _ => 2

/-- A zero-momentum source leg and the opposite interaction momenta. -/
@[expose] def referenceLatticeZeroSectorMomentum {m r : ℕ}
    (t : Fin r → ℤ × ℤ) (v : Fin m ⊕ₗ Fin r) :
    Fin (referenceLatticeZeroSectorDegree v) → ℤ × ℤ :=
  match v with
  | .inl _ => fun _ => 0
  | .inr j => fun k => if k.val = 0 then t j else -(t j)

/-- Nonzero interaction transfer supplies a nonzero leg, while every source
vertex supplies a zero leg. -/
theorem referenceLatticeZeroSectorMomentum_legs {m r : ℕ} (hm : 0 < m)
    (t : Fin r → ℤ × ℤ) (ht : ∃ i, t i ≠ 0) :
    ∃ (x y : Fin m ⊕ₗ Fin r)
      (i : Fin (referenceLatticeZeroSectorDegree x))
      (j : Fin (referenceLatticeZeroSectorDegree y)),
      referenceLatticeZeroSectorMomentum t x i = 0 ∧
      referenceLatticeZeroSectorMomentum t y j ≠ 0 := by
  obtain ⟨j, hj⟩ := ht
  exact ⟨Sum.inl ⟨0, hm⟩, Sum.inr j, ⟨0, by simp [referenceLatticeZeroSectorDegree]⟩,
    ⟨0, by simp [referenceLatticeZeroSectorDegree]⟩, rfl, hj⟩

/-- The two interaction legs are simultaneously zero. -/
theorem referenceLatticeZeroSectorMomentum_zero {m r : ℕ}
    (t : Fin r → ℤ × ℤ) (v : Fin m ⊕ₗ Fin r)
    (i : Fin (referenceLatticeZeroSectorDegree v)) :
    (match v with | .inl _ => true | .inr j => decide (t j = 0)) =
      decide (referenceLatticeZeroSectorMomentum t v i = 0) := by
  change Fin m ⊕ Fin r at v
  cases v with
  | inl j => rfl
  | inr j =>
    simp only [referenceLatticeZeroSectorMomentum]
    split <;> simp_all

/-- The nonzero-transfer part of a grouped coefficient with zero-momentum
source vertices vanishes as the ultraviolet cutoff is removed. -/
theorem referenceLatticeZeroSectorVertices_nonzeroSum_tendsto_zero
    (profile : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S ∈ K)
    (a : ℝ) (ha : 0 < a) (hB : (a • S).det ≠ 0)
    {m : ℕ} (hm : 0 < m) (r : ℕ)
    (v : (ℤ × ℤ) → ℂ) (hv : Summable (fun p => ‖v p‖))
    (χ : (Fin r → ℤ × ℤ) → (x : Fin m ⊕ₗ Fin r) →
      Fin (referenceLatticeZeroSectorDegree x) → Bool)
    (T : ℕ → Finset (ℤ × ℤ)) :
    Tendsto (fun N => ∑ t : Fin r → {q // q ∈ T N},
      (∏ i, v (t i).val) *
        (if ∃ i, (t i).val ≠ 0 then referenceLatticeCarrierGroupedWickWeight
          (referenceLatticeDatum profile (a • S) hB N) referenceLatticeZeroSectorDegree
          (χ (fun i => (t i).val)) (referenceLatticeZeroSectorMomentum (fun i => (t i).val))
        else 0)) atTop (𝓝 0) := by
  apply referenceLatticeCarrierGroupedWickFiniteNonzeroSum_tendsto_zero
    profile K hK hdet hvol S hS a ha hB referenceLatticeZeroSectorDegree r v hv χ
    referenceLatticeZeroSectorMomentum
    (fun t v => match v with | .inl _ => true | .inr j => decide (t j = 0))
  · intro t x i
    change Fin m ⊕ Fin r at x
    cases x with
    | inl j => exact referenceLatticeZeroSectorMomentum_zero t (Sum.inl j) i
    | inr j => exact referenceLatticeZeroSectorMomentum_zero t (Sum.inr j) i
  · exact fun t ht => referenceLatticeZeroSectorMomentum_legs hm t ht

/-- Subtracting the all-zero interaction sector from the grouped finite sum
leaves a term that vanishes as the ultraviolet cutoff is removed. -/
theorem referenceLatticeZeroSectorVertices_separation
    (profile : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S ∈ K)
    (a : ℝ) (ha : 0 < a) (hB : (a • S).det ≠ 0)
    {m : ℕ} (hm : 0 < m) (r : ℕ)
    (v : (ℤ × ℤ) → ℂ) (hv : Summable (fun p => ‖v p‖))
    (χ : (Fin r → ℤ × ℤ) → (x : Fin m ⊕ₗ Fin r) →
      Fin (referenceLatticeZeroSectorDegree x) → Bool)
    (T : ℕ → Finset (ℤ × ℤ)) :
    Tendsto (fun N =>
      (∑ t : Fin r → {q // q ∈ T N},
        (∏ i, v (t i).val) * referenceLatticeCarrierGroupedWickWeight
          (referenceLatticeDatum profile (a • S) hB N) referenceLatticeZeroSectorDegree
          (χ (fun i => (t i).val)) (referenceLatticeZeroSectorMomentum (fun i => (t i).val))) -
      (∑ t : Fin r → {q // q ∈ T N},
        if ∀ i, (t i).val = 0 then
          (∏ i, v (t i).val) * referenceLatticeCarrierGroupedWickWeight
            (referenceLatticeDatum profile (a • S) hB N) referenceLatticeZeroSectorDegree
            (χ (fun i => (t i).val)) (referenceLatticeZeroSectorMomentum (fun i => (t i).val))
        else 0)) atTop (𝓝 0) := by
  have h := referenceLatticeZeroSectorVertices_nonzeroSum_tendsto_zero
    profile K hK hdet hvol S hS a ha hB hm r v hv χ T
  convert h using 1
  funext N
  let F : (Fin r → ℤ × ℤ) → ℂ := fun t =>
    (∏ i, v (t i)) * referenceLatticeCarrierGroupedWickWeight
      (referenceLatticeDatum profile (a • S) hB N) referenceLatticeZeroSectorDegree
      (χ t) (referenceLatticeZeroSectorMomentum t)
  change (∑ t : Fin r → {q // q ∈ T N}, F (fun i => (t i).val)) -
    (∑ t : Fin r → {q // q ∈ T N},
      if ∀ i, (t i).val = 0 then F (fun i => (t i).val) else 0) = _
  rw [referenceLatticeFiniteTransferSum_sub_zeroSector]
  apply Finset.sum_congr rfl
  intro t _
  split <;> simp_all [F]

end TiltedIsing.Impl.RG
