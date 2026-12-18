-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCoefficientRgMatching
public import TiltedIsing.Impl.Lozenge.SparseEntropyTorus
import TiltedIsing.Impl.Lozenge.GeometryPeriodicMatching
import TiltedIsing.Impl.Lozenge.GeometryPeriodicWrappingArea

/-! # Sparse orientations in the physical canonical matching space -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge SimpleGraph
open scoped Classical

private theorem torusOtherOrientationCycleCount_mul_scale (n Θ₁ Θ₂ : ℕ+) (i : Fin 3) :
    (torusOtherOrientationCycleCount n Θ₁ Θ₂ i : ℝ) * n ≤ 6 * torusArea n Θ₁ Θ₂ := by
  let V := QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)
  let G := torusHoneycombWithoutOrientation (diagonalLattice n Θ₁ Θ₂) i
  have hc (c : G.ConnectedComponent) : CyclicComponent G c := by
    obtain ⟨v, hv⟩ := c.nonempty_supp
    have hn : (G.neighborSet v).Nonempty := by
      obtain ⟨j, hj⟩ := exists_ne i
      exact ⟨quotientNeighbor _ v j, j, hj, rfl⟩
    obtain ⟨p, hp, hps⟩ :=
      (torusHoneycombWithoutOrientation_isCycles n Θ₁ Θ₂ i)
        |>.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hv hn
    exact ⟨v, p, hp, hps⟩
  have hsize (c : CyclicComponents G) : flatTorusSystole n Θ₁ Θ₂ ≤ (c.1.supp.ncard : ℝ) := by
    obtain ⟨v, p, hp, hs⟩ := c.2
    let f : G →g quotientWithoutOrientation (diagonalLattice n Θ₁ Θ₂) i :=
      ⟨id, fun h => h⟩
    have hl := quotientWithoutOrientation_cycle_length n Θ₁ Θ₂ i
      (p.map f) (hp.map Function.injective_id)
    rw [SimpleGraph.Walk.length_map] at hl
    exact hl.trans (by exact_mod_cast cycle_length_le_component_ncard hp c.1 hs)
  have hcard : Nat.card G.ConnectedComponent = Nat.card (CyclicComponents G) :=
    Nat.card_congr (Equiv.symm (Equiv.subtypeUnivEquiv hc))
  have hv : Nat.card V = 2 * torusArea n Θ₁ Θ₂ := by
    change Nat.card (DiagonalTorus n Θ₁ Θ₂ × Bool) = _
    rw [Nat.card_prod, diagonalTorus_card, mul_comm]
    simp [Nat.card_eq_fintype_card]
  have h := cyclicComponents_card_mul_le (G := G) _ hsize
  change (Nat.card (CyclicComponents G) : ℝ) * _ ≤ (Nat.card V : ℝ) at h
  rw [← hcard, hv, Nat.cast_mul, Nat.cast_ofNat] at h
  have h' := mul_le_mul_of_nonneg_left (flatTorusSystole_ge_third n Θ₁ Θ₂)
    (Nat.cast_nonneg (Nat.card G.ConnectedComponent) : 0 ≤ (_ : ℝ))
  change (Nat.card G.ConnectedComponent : ℝ) * n ≤ 6 * torusArea n Θ₁ Θ₂
  linarith only [h, h']

/-- The sparse count on the exact RG matching carrier, with the cyclic
multiplicity controlled by the physical systole (Lemma 3.4 [`lem:sparse-entropy`]; the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem hmsosCanonicalSparseMatchings_card_le
    {T : RGTorusShape} [Fintype (RGTorusPerfectEdgeMatching T)]
    (n Θ₁ Θ₂ : ℕ+) (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (δ : ℝ) (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2) (i : Fin 3) :
    (((Finset.univ : Finset (RGTorusPerfectEdgeMatching T)).filter (fun M =>
      (rgTorusPerfectMatchingOrientationCounts M i : ℝ) ≤ δ * torusArea n Θ₁ Θ₂)).card : ℝ) ≤
      Real.exp ((6 * Real.log 2 / (n : ℝ) + 2 * δ * Real.log δ⁻¹) * torusArea n Θ₁ Θ₂) := by
  let e := coefficientRgPhysicalMatchingEquiv n Θ₁ Θ₂ hL
  let S := (Finset.univ : Finset (RGTorusPerfectEdgeMatching T)).filter (fun M =>
      (rgTorusPerfectMatchingOrientationCounts M i : ℝ) ≤ δ * torusArea n Θ₁ Θ₂)
  have hc (M : RGTorusPerfectEdgeMatching T) :
      rgTorusPerfectMatchingOrientationCounts M i = (torusOrientationBlackVertices (e M) i).card := by
    rw [coefficientRgPhysicalMatching_counts n Θ₁ Θ₂ hL M i]
    rw [lozengeCount, ← Set.ncard_coe_finset]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun x => by
      simp [torusOrientationBlackVertices, e]))
  have hsubset : S.image e ⊆ sparseTorusMatchings δ n Θ₁ Θ₂ i := by
    intro N hN
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hN
    change e M ∈ Finset.univ.filter _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [← hc]
      exact (Finset.mem_filter.mp hM).2⟩
  have hcard : (S.card : ℝ) ≤ ((sparseTorusMatchings δ n Θ₁ Θ₂ i).card : ℝ) := by
    rw [← Finset.card_image_of_injective S e.injective]
    exact_mod_cast Finset.card_le_card hsubset
  apply hcard.trans
  apply (sparseEntropy_torus δ hδ hδhalf n Θ₁ Θ₂ i).trans
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul,
    ← Real.exp_add, Real.exp_le_exp]
  simp only [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hcycle := torusOtherOrientationCycleCount_mul_scale n Θ₁ Θ₂ i
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos
  have hcycle' := (le_div_iff₀ hn).mpr hcycle
  have hb := mul_le_mul_of_nonneg_right hcycle' (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  calc
    _ ≤ (6 * torusArea n Θ₁ Θ₂ / (n : ℝ)) * Real.log 2 +
        2 * δ * Real.log δ⁻¹ * torusArea n Θ₁ Θ₂ := add_le_add_left hb _
    _ = _ := by ring

end TiltedIsing.Impl.Transfer

end
