-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticePolarizedReindex
import Mathlib.Tactic

/-! # Normalization of grouped harmonic separation -/

public section

open Classical Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

/-- The grouped separation survives the volume factors carried by each
interaction vertex and the exponential-series factorial normalization. -/
theorem referenceLatticeZeroSectorVertices_harmonic_separation_normalized
    (profile : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S ∈ K)
    (a : ℝ) (ha : 0 < a) (hB : (a • S).det ≠ 0)
    {m : ℕ} (hm : 0 < m) (r : ℕ)
    (v : (ℤ × ℤ) → ℂ) (hv : Summable (fun p => ‖v p‖)) (hv0 : v 0 = 1)
    {ι : Type*} (I : Finset ι) (w : ι → ℂ) (vol : ℂ)
    (χ : ι → (Fin r → ℤ × ℤ) → (x : Fin m ⊕ₗ Fin r) →
      Fin (referenceLatticeZeroSectorDegree x) → Bool)
    (T : ℕ → Finset (ℤ × ℤ)) :
    Tendsto (fun N => (r.factorial : ℂ)⁻¹ * ∑ j ∈ I, w j *
      ((∑ t : Fin r → {q // q ∈ T N},
        (∏ i, vol * v (t i).val) * referenceLatticeCarrierGroupedWickWeight
          (referenceLatticeDatum profile (a • S) hB N) referenceLatticeZeroSectorDegree
          (χ j (fun i => (t i).val)) (referenceLatticeZeroSectorMomentum (fun i => (t i).val))) -
      (∑ t : Fin r → {q // q ∈ T N},
        (∏ i, vol * referenceLatticeHarmonicSample (t i).val) *
          referenceLatticeCarrierGroupedWickWeight
            (referenceLatticeDatum profile (a • S) hB N) referenceLatticeZeroSectorDegree
            (χ j (fun i => (t i).val)) (referenceLatticeZeroSectorMomentum (fun i => (t i).val)))))
      atTop (𝓝 0) := by
  have h := (referenceLatticeZeroSectorVertices_harmonic_separation_sum
    profile K hK hdet hvol S hS a ha hB hm r v hv hv0 I w χ T).const_mul
      ((r.factorial : ℂ)⁻¹ * vol ^ r)
  convert h using 1
  · funext N
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    simp_rw [mul_assoc, ← Finset.mul_sum, ← mul_sub]
    simp_rw [← mul_assoc, show ∀ j, w j * vol ^ r = vol ^ r * w j from fun j => mul_comm _ _]
    simp_rw [mul_assoc, ← Finset.mul_sum]
  · simp

end TiltedIsing.Impl.RG
