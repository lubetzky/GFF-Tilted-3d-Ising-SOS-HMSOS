-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorInputs

/-! # Logarithmic weight tilts for the free winding transform -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge
open scoped BigOperators Classical

noncomputable section

local instance freeSectorTiltMatchingFintype (T : RGTorusShape) :
    Fintype (RGTorusPerfectEdgeMatching T) := Fintype.ofFinite _

/-- The two increments (B_N^{-T}t) in source weight order. The second sign
accounts for the reflection in the project period coordinates (the proof of Lemma 5.41 [`lem:free-central-sector`]). -/
def freeSectorLogWeightTilt (T : RGTorusShape) (t : ℝ × ℝ) : Fin 3 → ℝ :=
  ![0,
    T.basis.i₁₁ * t.1 + T.basis.i₂₁ * t.2,
    -(T.basis.i₁₂ * t.1 + T.basis.i₂₂ * t.2)]

/-- The free partition sum with its two logarithmic weights incremented
by the period dual of the real Laplace parameter (the proof of Lemma 5.41 [`lem:free-central-sector`]). -/
def freeSectorTiltedPartition (T : RGTorusShape) (ρ : OpenDensitySimplex) (t : ℝ × ℝ) : ℝ :=
  ∑ M : RGTorusPerfectEdgeMatching T,
    ∏ e ∈ M.1, freeWeights ρ e.2.rev * Real.exp (freeSectorLogWeightTilt T t e.2.rev)

/-- The total edge log increment is the tilt paired with the matching winding. -/
theorem freeSectorTilt_edge_sum {T : RGTorusShape} (M : RGTorusPerfectEdgeMatching T)
    (t : ℝ × ℝ) :
    ∑ e ∈ M.1, freeSectorLogWeightTilt T t e.2.rev =
      let h := freeSectorHomology T (rgTorusPerfectMatchingOrientationCounts M)
      t.1 * h.1 + t.2 * h.2 := by
  calc
    _ = ∑ i : Fin 3, ∑ e ∈ M.1.filter (fun e => e.2 = i),
        freeSectorLogWeightTilt T t e.2.rev :=
      (Finset.sum_fiberwise_of_maps_to (fun e _ => Finset.mem_univ e.2) _).symm
    _ = ∑ i : Fin 3, (rgTorusPerfectMatchingOrientationCounts M i : ℝ) *
        freeSectorLogWeightTilt T t i.rev := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [rgTorusPerfectMatchingOrientationCounts, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun e he =>
        congrArg (fun d : Fin 3 => freeSectorLogWeightTilt T t d.rev)
          (Finset.mem_filter.mp he).2
    _ = _ := by
      rw [Fin.sum_univ_three]
      simp [freeSectorLogWeightTilt, freeSectorHomology, freeSectorDisplacement,
        torusCutCoordinates, realHex, Fin.rev]
      ring

/-- Exact change of the finite partition sum under the logarithmic weight tilt,
before the bulk pressure is removed (the proof of Lemma 5.41 [`lem:free-central-sector`]). -/
theorem freeSectorTiltedPartition_eq (T : RGTorusShape) (ρ : OpenDensitySimplex) (t : ℝ × ℝ) :
    freeSectorTiltedPartition T ρ t =
      ∑ M : RGTorusPerfectEdgeMatching T,
        let h := freeSectorHomology T (rgTorusPerfectMatchingOrientationCounts M)
        freeSectorMatchingWeight ρ M * Real.exp (t.1 * h.1 + t.2 * h.2) := by
  unfold freeSectorTiltedPartition
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, freeSectorTilt_edge_sum]
  rfl

/-- At zero tilt the same partition sum uses the original free weights. -/
theorem freeSectorTiltedPartition_zero (T : RGTorusShape) (ρ : OpenDensitySimplex) :
    freeSectorTiltedPartition T ρ 0 = freeSectorPartition ρ T := by
  rw [freeSectorTiltedPartition_eq, freeSectorPartition]
  simp

private theorem freeSectorPartition_pos_of_nonempty {T : RGTorusShape}
    (ρ : OpenDensitySimplex) (hne : Nonempty (RGTorusPerfectEdgeMatching T)) :
    0 < freeSectorPartition ρ T := by
  obtain ⟨M⟩ := hne
  exact (freeSectorMatchingWeight_pos ρ M).trans_le
    (Finset.single_le_sum (fun N _ => (freeSectorMatchingWeight_pos ρ N).le) (Finset.mem_univ M))

private theorem freeSectorMatchingLaw_toReal {T : RGTorusShape} (ρ : OpenDensitySimplex)
    (hne : Nonempty (RGTorusPerfectEdgeMatching T)) (M : RGTorusPerfectEdgeMatching T) :
    (freeSectorMatchingLaw ρ T hne M).toReal =
      freeSectorMatchingWeight ρ M / freeSectorPartition ρ T := by
  rw [freeSectorMatchingLaw, PMF.normalize_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
    tsum_fintype, ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top),
    ENNReal.toReal_ofReal (freeSectorMatchingWeight_pos ρ M).le, div_eq_mul_inv]
  simp only [ENNReal.toReal_ofReal (freeSectorMatchingWeight_pos ρ _).le, freeSectorPartition]

/-- The bulk-normalized tilted partition sum with the linear contribution of
the target homology removed (the proof of Lemma 5.41 [`lem:free-central-sector`]). -/
def freeSectorCenteredPartition (T : RGTorusShape) (ρ : OpenDensitySimplex)
    (t : ℝ × ℝ) : ℝ :=
  let m := freeSectorCenter T ρ
  Real.exp (-(freeSectorVolume T * freeSectorPressure ρ) - (t.1 * m.1 + t.2 * m.2)) *
    freeSectorTiltedPartition T ρ t

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. For each of the tori and densities in
the Laplace estimate, the exact centered transform is the ratio of the
centered, bulk-normalized partition sums at the given tilt and at zero.
This finite identity holds at every real tilt. -/
theorem freeSectorCenteredLaplace_eq_partition_ratio (T : RGTorusShape)
    (ρ : OpenDensitySimplex) (hne : Nonempty (RGTorusPerfectEdgeMatching T)) (t : ℝ × ℝ) :
    freeSectorCenteredLaplace T ρ hne t =
      freeSectorCenteredPartition T ρ t / freeSectorCenteredPartition T ρ 0 := by
  let h (M : RGTorusPerfectEdgeMatching T) :=
    freeSectorHomology T (rgTorusPerfectMatchingOrientationCounts M)
  let u := t.1 * (freeSectorCenter T ρ).1 + t.2 * (freeSectorCenter T ρ).2
  let v := -(freeSectorVolume T * freeSectorPressure ρ)
  let W := ∑ M : RGTorusPerfectEdgeMatching T,
    freeSectorMatchingWeight ρ M * Real.exp (t.1 * (h M).1 + t.2 * (h M).2)
  have hZ := (freeSectorPartition_pos_of_nonempty ρ hne).ne'
  rw [freeSectorCenteredPartition, freeSectorCenteredPartition, freeSectorTiltedPartition_zero,
    freeSectorTiltedPartition_eq]
  simp only [Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero, sub_zero]
  change freeSectorCenteredLaplace T ρ hne t =
    Real.exp (v - u) * W / (Real.exp v * freeSectorPartition ρ T)
  have halg :
      Real.exp (v - u) * W / (Real.exp v * freeSectorPartition ρ T) =
        W / Real.exp u / freeSectorPartition ρ T := by
    rw [Real.exp_sub]
    field_simp [hZ]
  rw [halg]
  unfold freeSectorCenteredLaplace
  rw [show W / Real.exp u / freeSectorPartition ρ T =
    ∑ M : RGTorusPerfectEdgeMatching T,
      (freeSectorMatchingWeight ρ M * Real.exp (t.1 * (h M).1 + t.2 * (h M).2)) /
        Real.exp u / freeSectorPartition ρ T by simp only [W, Finset.sum_div]]
  simp only [freeSectorMatchingLaw_toReal]
  refine Finset.sum_congr rfl fun M _ => ?_
  change freeSectorMatchingWeight ρ M / freeSectorPartition ρ T *
      Real.exp (t.1 * ((h M).1 - (freeSectorCenter T ρ).1) +
        t.2 * ((h M).2 - (freeSectorCenter T ρ).2)) = _
  rw [show t.1 * ((h M).1 - (freeSectorCenter T ρ).1) +
      t.2 * ((h M).2 - (freeSectorCenter T ρ).2) =
      (t.1 * (h M).1 + t.2 * (h M).2) - u by dsimp [u]; ring, Real.exp_sub]
  ring

end

end TiltedIsing.Impl.RG

end
