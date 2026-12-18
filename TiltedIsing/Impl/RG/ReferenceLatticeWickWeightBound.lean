-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeGroupedWick
public import TiltedIsing.Impl.RG.ReferenceLatticeCycleWeightBound

/-! # Bounds for grouped Wick weights on a fixed lattice -/

public section

open Classical

namespace TiltedIsing.Impl.RG

/-- A bound on the two-current bubble controls every fixed-degree grouped
Wick weight, uniformly in the cutoff and external transfers. -/
theorem referenceLatticeCarrierGroupedWickWeight_uniformBound_of_bubbleBound
    {V : Type*} [Fintype V] [LinearOrder V]
    (profile : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (degree : V → ℕ) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hbubble : ∀ (N : ℕ) (ω : Bool) (p : ℤ × ℤ),
      ‖referenceLatticeTorusBubble profile B hB N ω p‖ ≤ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (χ : (v : V) → Fin (degree v) → Bool)
      (p : (v : V) → Fin (degree v) → ℤ × ℤ),
      ‖referenceLatticeCarrierGroupedWickWeight
        (referenceLatticeDatum profile B hB N) degree χ p‖ ≤ C := by
  apply referenceLatticeCarrierGroupedWickWeight_uniformBound_of_cycleBounds
  intro A _ _ _
  exact referenceLatticeGroupedCycleWeight_uniformBound_of_bubbleBound
    profile B hB (Classical.choice inferInstance) C₀ hC₀ hbubble

/-- At fixed lattice, each fixed-degree grouped Wick weight is bounded uniformly
in the ultraviolet cutoff and all external transfers. -/
theorem referenceLatticeCarrierGroupedWickWeight_uniformBound_of_compactShape
    {V : Type*} [Fintype V] [LinearOrder V]
    (profile : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S ∈ K)
    (t : ℝ) (ht : 0 < t) (hB : (t • S).det ≠ 0) (degree : V → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (χ : (v : V) → Fin (degree v) → Bool)
      (p : (v : V) → Fin (degree v) → ℤ × ℤ),
      ‖referenceLatticeCarrierGroupedWickWeight
        (referenceLatticeDatum profile (t • S) hB N) degree χ p‖ ≤ C := by
  apply referenceLatticeCarrierGroupedWickWeight_uniformBound_of_cycleBounds
  intro A _ _ _
  exact referenceLatticeGroupedCycleWeight_uniformBound_of_compactShape
    profile K hK hdet hvol S hS t ht hB (Classical.choice inferInstance)

end TiltedIsing.Impl.RG
