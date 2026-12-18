-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeCycles
import Mathlib.Tactic

@[expose] public section

open Filter
open scoped BigOperators Topology
open Classical

namespace TiltedIsing.Impl.RG

/-- Central inversion negates the antiperiodic physical momentum. -/
theorem referenceLatticeModeMomentum_inversion
    (B : Matrix (Fin 2) (Fin 2) ℝ) (k : ℤ × ℤ) :
    referenceLatticeModeMomentum B (referenceLatticeInversion k) =
      -referenceLatticeModeMomentum B k := by
  have h := referenceLatticeTorusMomentum_inversion B k
  apply Prod.ext
  · simpa [referenceLatticeTorusMomentum] using congrArg Complex.re h
  · simpa [referenceLatticeTorusMomentum] using congrArg Complex.im h

/-- A radial cutoff is invariant under central inversion. -/
theorem referenceLatticeCutoffMultiplier_inversion (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (N : ℕ) (k : ℤ × ℤ) :
    referenceLatticeCutoffMultiplier χ B N (referenceLatticeInversion k) =
      referenceLatticeCutoffMultiplier χ B N k := by
  unfold referenceLatticeCutoffMultiplier
  rw [referenceLatticeModeMomentum_inversion, smul_neg]
  apply χ.chi_radial
  simp [momentumNorm]

/-- The cutoff propagator is odd under central inversion. -/
theorem referenceLatticeRawPropagatorMultiplier_inversion (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (N : ℕ) (ω : Bool) (k : ℤ × ℤ) :
    referenceLatticeRawPropagatorMultiplier χ B N ω (referenceLatticeInversion k) =
      -referenceLatticeRawPropagatorMultiplier χ B N ω k := by
  simp [referenceLatticeRawPropagatorMultiplier, referenceLatticeCutoffMultiplier_inversion,
    referenceLatticeTorusMomentum_inversion, referenceLatticeDiracDispersion_neg, div_neg]

/-- Every odd cutoff trace vanishes on any invertible period lattice. -/
theorem referenceLattice_odd_raw_trace_eq_zero (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) (ω : Bool)
    (r : ℕ) (hr : Odd r) :
    (∑ k : ReferenceLatticeRetainedMode χ B hB N,
      referenceLatticeRawPropagatorMultiplier χ B N ω k.1 ^ r) = 0 := by
  have hr0 : r ≠ 0 := by
    obtain ⟨k, hk⟩ := hr
    omega
  have hsum := referenceLatticeRetainedMode_sum_eq_tsum χ B hB N (fun k =>
    referenceLatticeRawPropagatorMultiplier χ B N ω k ^ r) (by
    intro k hk
    simp [referenceLatticeRawPropagatorMultiplier_eq_zero χ B N ω hk, hr0])
  apply hsum.trans
  let f := fun k : ℤ × ℤ => referenceLatticeRawPropagatorMultiplier χ B N ω k ^ r
  let e := referenceLatticeInversion_involutive.toPerm referenceLatticeInversion
  have he : (∑' k, f (e k)) = ∑' k, f k := e.tsum_eq f
  have hneg : ∀ k, f (e k) = -f k := by
    intro k
    change (referenceLatticeRawPropagatorMultiplier χ B N ω (referenceLatticeInversion k)) ^ r = _
    rw [referenceLatticeRawPropagatorMultiplier_inversion, hr.neg_pow]
  simp_rw [hneg, tsum_neg] at he
  change (∑' k, f k) = 0
  linear_combination -(1 / 2 : ℂ) * he

/-- At fixed shape, every cutoff trace of degree greater than two converges to the
absolutely summable uncut trace. -/
theorem referenceLattice_raw_trace_tendsto_uncut (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (ω : Bool)
    (r : ℕ) (hr : 2 < r) :
    Tendsto (fun N : ℕ => ∑ k : ReferenceLatticeRetainedMode χ B hB N,
      referenceLatticeRawPropagatorMultiplier χ B N ω k.1 ^ r) atTop
      (𝓝 (∑' k : ℤ × ℤ, referenceLatticeUncutMultiplier B ω k ^ r)) := by
  have h := referenceLatticeCycleProduct_tendsto_uncut χ B hB ω
    (List.replicate r (0 : ℤ × ℤ)) (by simpa using hr)
  have hr0 : r ≠ 0 := by omega
  have hsum (N : ℕ) := referenceLatticeRetainedMode_sum_eq_tsum χ B hB N
    (fun k => referenceLatticeRawPropagatorMultiplier χ B N ω k ^ r) (by
      intro k hk
      simp [referenceLatticeRawPropagatorMultiplier_eq_zero χ B N ω hk, hr0])
  simp only [List.map_replicate, List.prod_replicate, add_zero] at h
  exact h.congr' (Filter.Eventually.of_forall fun N => (hsum N).symm)

end TiltedIsing.Impl.RG
