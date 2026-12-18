-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeMomentumBounds
public import TiltedIsing.Impl.RG.ReferenceLatticeBubble

/-! # Low momentum counts for constant-source determinants -/

public section

open Classical

namespace TiltedIsing.Impl.RG

/-- The retained modes inside a momentum ball have a quadratic cardinality
bound uniform in a compact family of invertible period matrices and the cutoff. -/
theorem referenceLattice_compact_retained_lowMomentum_count
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ (hB : B.det ≠ 0) (N : ℕ) (R : ℝ), 0 ≤ R →
      ((Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
        momentumNorm (referenceLatticeModeMomentum B k.1) ≤ R)).card : ℝ) ≤ C * (R ^ 2 + 1) := by
  obtain ⟨C, hC, hc⟩ := referenceLattice_compact_dilated_shiftedBall_count K hK hdet
  refine ⟨C, hC, ?_⟩
  intro B hBK hB N R hR
  have hb := hc B hBK 1 (by norm_num) R hR
  simp only [one_smul, one_mul] at hb
  let s : Finset (ReferenceLatticeRetainedMode χ B hB N) :=
    Finset.univ.filter (fun k => momentumNorm (referenceLatticeModeMomentum B k.1) ≤ R)
  have hi : Set.InjOn (fun k : ReferenceLatticeRetainedMode χ B hB N => k.1) s := by
    intro a ha b hb hab
    exact Subtype.ext hab
  have hs : s.image Subtype.val ⊆ hb.1.toFinset := by
    intro k hk
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    apply hb.1.mem_toFinset.mpr
    exact (Finset.mem_filter.mp ha).2
  have hcard : s.card ≤ (referenceLatticeShiftedBall B R).ncard := by
    calc
      s.card = (s.image Subtype.val).card := (Finset.card_image_iff.mpr hi).symm
      _ ≤ hb.1.toFinset.card := Finset.card_le_card hs
      _ = (referenceLatticeShiftedBall B R).ncard := by
        rw [← Set.ncard_eq_toFinset_card _ hb.1]
  exact (Nat.cast_le.mpr hcard).trans hb.2

/-- A uniform weak quadratic bound for large propagator multipliers. -/
theorem referenceLattice_compact_largeMultiplier_count
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ (hB : B.det ≠ 0) (N : ℕ) (ω : Bool)
      (ε : ℝ), 0 < ε →
      ((Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
        ε ≤ ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖)).card : ℝ) ≤
          C * (ε⁻¹ ^ 2 + 1) := by
  obtain ⟨C, hC, hc⟩ := referenceLattice_compact_retained_lowMomentum_count χ K hK hdet
  refine ⟨C, hC, ?_⟩
  intro B hBK hB N ω ε hε
  have hsub : (Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
      ε ≤ ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖)) ⊆
      (Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
        momentumNorm (referenceLatticeModeMomentum B k.1) ≤ ε⁻¹)) := by
    intro k hk
    have hk' := (Finset.mem_filter.mp hk).2
    have hraw := referenceLatticeRawPropagatorMultiplier_norm_le_uncut χ B N ω k.1
    have hnorm : ‖referenceLatticeUncutMultiplier B ω k.1‖ =
        (momentumNorm (referenceLatticeModeMomentum B k.1))⁻¹ := by
      rw [referenceLatticeUncutMultiplier, norm_inv, referenceLatticeDiracDispersion_norm,
        referenceLatticeTorusMomentum_eq_physicalModeMomentum, referenceLattice_complexCoordinate_norm]
    change ε ≤ ‖referenceLatticeRawPropagatorMultiplier χ B N ω k.1‖ at hk'
    have h := hk'.trans (hraw.trans_eq hnorm)
    have hq : 0 < momentumNorm (referenceLatticeModeMomentum B k.1) := by
      have hn := momentumNorm_nonneg (referenceLatticeModeMomentum B k.1)
      by_contra hx
      have hz : momentumNorm (referenceLatticeModeMomentum B k.1) = 0 := by linarith
      simp [hz] at h
      linarith
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    exact (le_inv_comm₀ hq hε).mpr h
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
    (hc B hBK hB N ε⁻¹ (inv_nonneg.mpr hε.le))

end TiltedIsing.Impl.RG
