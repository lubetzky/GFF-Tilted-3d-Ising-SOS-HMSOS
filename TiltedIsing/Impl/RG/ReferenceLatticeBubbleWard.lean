-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeBubble

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- The finite lattice Ward identity, with its second term translated to the original loop
momentum. The cutoff makes both sums finite. -/
theorem referenceLatticeTorusBubble_wardDifference (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) (ω : Bool)
    (p : ℤ × ℤ) :
    referenceDensityDiracDispersion ω (referenceLatticePeriodicComplexMomentum B p) *
        referenceLatticeTorusBubble χ B hB N ω p =
      ((referenceLatticeVolume B : ℂ))⁻¹ *
        ∑' k : ℤ × ℤ, (referenceLatticeCutoffMultiplier χ B N k : ℂ) *
          ((referenceLatticeCutoffMultiplier χ B N (k + p) : ℂ) -
            (referenceLatticeCutoffMultiplier χ B N (k - p) : ℂ)) *
          referenceLatticeUncutMultiplier B ω k := by
  classical
  let c (k : ℤ × ℤ) : ℂ := referenceLatticeCutoffMultiplier χ B N k
  let G := referenceLatticeUncutMultiplier B ω
  let f (k : ℤ × ℤ) := c k * c (k + p) * G k
  let g (k : ℤ × ℤ) := c k * c (k + p) * G (k + p)
  let e : (ℤ × ℤ) ≃ (ℤ × ℤ) := Equiv.addRight p
  have hf : Summable f := by
    apply summable_of_ne_finset_zero (s := (referenceLatticeRetainedModeSet_finite χ B hB N).toFinset)
    intro k hk
    have hc : referenceLatticeCutoffMultiplier χ B N k = 0 := by
      have : k ∉ referenceLatticeRetainedModeSet χ B N := by simpa using hk
      simpa [referenceLatticeRetainedModeSet] using this
    simp [f, c, hc]
  have hg : Summable g := by
    apply summable_of_ne_finset_zero (s := (referenceLatticeRetainedModeSet_finite χ B hB N).toFinset)
    intro k hk
    have hc : referenceLatticeCutoffMultiplier χ B N k = 0 := by
      have : k ∉ referenceLatticeRetainedModeSet χ B N := by simpa using hk
      simpa [referenceLatticeRetainedModeSet] using this
    simp [g, c, hc]
  have hshift (k : ℤ × ℤ) : g k = (fun j => c j * c (j - p) * G j) (e k) := by
    change g k = c (k + p) * c (k + p - p) * G (k + p)
    have : k + p - p = k := by abel
    rw [this]
    ring
  rw [referenceLatticeTorusBubble_eq_tsum]
  rw [mul_left_comm, ← tsum_mul_left]
  have hpoint (k : ℤ × ℤ) :
      referenceDensityDiracDispersion ω (referenceLatticePeriodicComplexMomentum B p) *
        (referenceLatticeRawPropagatorMultiplier χ B N ω (k + p) *
          referenceLatticeRawPropagatorMultiplier χ B N ω k) = f k - g k := by
    rw [referenceLatticeRawPropagatorMultiplier_eq_cutoff_mul_uncut,
      referenceLatticeRawPropagatorMultiplier_eq_cutoff_mul_uncut]
    have hw := referenceLatticeUncutMultiplier_ward B hB ω k p
    dsimp [f, g, c, G]
    linear_combination (referenceLatticeCutoffMultiplier χ B N k : ℂ) *
      (referenceLatticeCutoffMultiplier χ B N (k + p) : ℂ) * hw
  simp_rw [hpoint]
  rw [hf.tsum_sub hg]
  have htranslate : (∑' k, g k) = ∑' k : ℤ × ℤ, c k * c (k - p) * G k := by
    simp_rw [hshift]
    change (∑' k, (fun j => c j * c (j - p) * G j) (e k)) = _
    exact e.tsum_eq (fun j => c j * c (j - p) * G j)
  rw [htranslate, ← hf.tsum_sub]
  · congr 1
    apply tsum_congr
    intro k
    dsimp [f, c, G]
    ring
  · have : Summable ((fun j => c j * c (j - p) * G j) ∘ e) := by
      convert hg using 1
      funext k
      exact (hshift k).symm
    exact e.summable_iff.mp this

end TiltedIsing.Impl.RG
