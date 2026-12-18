-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeHarmonicInteraction
public import TiltedIsing.Impl.RG.ReferenceLatticeZeroSectorVertices

/-! # Grouped harmonic separation -/

public section

open Classical Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

/-- At fixed shape and scale, replacing a normalized summable interaction
sample by its zero-transfer part changes the grouped coefficient by a term
that vanishes as the ultraviolet cutoff is removed. -/
theorem referenceLatticeZeroSectorVertices_harmonic_separation
    (profile : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S ∈ K)
    (a : ℝ) (ha : 0 < a) (hB : (a • S).det ≠ 0)
    {m : ℕ} (hm : 0 < m) (r : ℕ)
    (v : (ℤ × ℤ) → ℂ) (hv : Summable (fun p => ‖v p‖)) (hv0 : v 0 = 1)
    (χ : (Fin r → ℤ × ℤ) → (x : Fin m ⊕ₗ Fin r) →
      Fin (referenceLatticeZeroSectorDegree x) → Bool)
    (T : ℕ → Finset (ℤ × ℤ)) :
    Tendsto (fun N =>
      (∑ t : Fin r → {q // q ∈ T N},
        (∏ i, v (t i).val) * referenceLatticeCarrierGroupedWickWeight
          (referenceLatticeDatum profile (a • S) hB N) referenceLatticeZeroSectorDegree
          (χ (fun i => (t i).val)) (referenceLatticeZeroSectorMomentum (fun i => (t i).val))) -
      (∑ t : Fin r → {q // q ∈ T N},
        (∏ i, referenceLatticeHarmonicSample (t i).val) *
          referenceLatticeCarrierGroupedWickWeight
            (referenceLatticeDatum profile (a • S) hB N) referenceLatticeZeroSectorDegree
            (χ (fun i => (t i).val)) (referenceLatticeZeroSectorMomentum (fun i => (t i).val))))
      atTop (𝓝 0) := by
  convert referenceLatticeZeroSectorVertices_separation
    profile K hK hdet hvol S hS a ha hB hm r v hv χ T using 1
  funext N
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  rw [referenceLatticeHarmonicSample_prod]
  split
  · rename_i h
    simp [h, hv0]
  · simp_all

/-- The same separation holds after a finite weighted sum over source choices. -/
theorem referenceLatticeZeroSectorVertices_harmonic_separation_sum
    (profile : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S ∈ K)
    (a : ℝ) (ha : 0 < a) (hB : (a • S).det ≠ 0)
    {m : ℕ} (hm : 0 < m) (r : ℕ)
    (v : (ℤ × ℤ) → ℂ) (hv : Summable (fun p => ‖v p‖)) (hv0 : v 0 = 1)
    {ι : Type*} (I : Finset ι) (w : ι → ℂ)
    (χ : ι → (Fin r → ℤ × ℤ) → (x : Fin m ⊕ₗ Fin r) →
      Fin (referenceLatticeZeroSectorDegree x) → Bool)
    (T : ℕ → Finset (ℤ × ℤ)) :
    Tendsto (fun N => ∑ j ∈ I, w j *
      ((∑ t : Fin r → {q // q ∈ T N},
        (∏ i, v (t i).val) * referenceLatticeCarrierGroupedWickWeight
          (referenceLatticeDatum profile (a • S) hB N) referenceLatticeZeroSectorDegree
          (χ j (fun i => (t i).val)) (referenceLatticeZeroSectorMomentum (fun i => (t i).val))) -
      (∑ t : Fin r → {q // q ∈ T N},
        (∏ i, referenceLatticeHarmonicSample (t i).val) *
          referenceLatticeCarrierGroupedWickWeight
            (referenceLatticeDatum profile (a • S) hB N) referenceLatticeZeroSectorDegree
            (χ j (fun i => (t i).val)) (referenceLatticeZeroSectorMomentum (fun i => (t i).val)))))
      atTop (𝓝 0) := by
  simpa using tendsto_finset_sum I (fun j _ =>
    (referenceLatticeZeroSectorVertices_harmonic_separation
      profile K hK hdet hvol S hS a ha hB hm r v hv hv0 (χ j) T).const_mul (w j))

end TiltedIsing.Impl.RG
