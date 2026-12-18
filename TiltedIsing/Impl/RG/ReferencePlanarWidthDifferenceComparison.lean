-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWidthSteinerComparison
public import TiltedIsing.Impl.RG.ReferencePlanarShellIncrementLimit

/-! # Width-dependent cutoff difference transfer -/

public section
open MeasureTheory Filter Topology Set
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

private theorem boxes_measurableSet {ι : Type*} [Fintype ι] (R : ℕ) :
    MeasurableSet (Set.univ.pi fun _ : ι => Metric.closedBall (0 : ℝ × ℝ) R) :=
  MeasurableSet.univ_pi fun _ => Metric.isClosed_closedBall.measurableSet

private theorem boxes_mono {ι : Type*} :
    Monotone (fun R : ℕ => Set.univ.pi fun _ : ι => Metric.closedBall (0 : ℝ × ℝ) R) :=
  fun _ _ hRR' => Set.pi_mono fun _ _ =>
    Metric.closedBall_subset_closedBall (by exact_mod_cast hRR')

private theorem boxes_cover {ι : Type*} [Fintype ι] :
    ⋃ R : ℕ, (Set.univ.pi fun _ : ι => Metric.closedBall (0 : ℝ × ℝ) R) = Set.univ := by
  refine Set.eq_univ_of_forall fun y => Set.mem_iUnion.mpr ?_
  obtain ⟨R, hR⟩ := exists_nat_ge (∑ i, ‖y i‖)
  refine ⟨R, fun i _ => mem_closedBall_zero_iff.mpr ?_⟩
  exact (Finset.single_le_sum (fun i _ => norm_nonneg (y i)) (Finset.mem_univ i)).trans hR

/-- Total-variation convergence of the cutoff differences. -/
theorem referencePlanar_widthCoefficient_sub_tendsto {r q f : ℕ} [Nonempty (Fin (r+q))]
    (w : ℝ) (hw : 0 < w) (M : ℕ) (h : ℤ) (n n' : ℕ) (hh : 0 ≤ h) (hM : h + (n : ℤ) ≤ M) (hM' : h + (n' : ℤ) ≤ M)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    Tendsto (fun k => ((referencePlanar_widthCoefficient (r := r) w χ α h n j -
        referencePlanar_widthCoefficient (r := r) w χ α h n' j) -
      (referenceUV_torusCoefficient (r := r) (w * (referencePlanar_side k / w))
          (mul_pos hw (div_pos (referencePlanar_side_pos k) hw))
          (referencePlanar_widthTorusPotential (referencePlanar_side k / w) w
            (div_pos (referencePlanar_side_pos k) hw) hw) χ α M h n j -
        referenceUV_torusCoefficient (r := r) (w * (referencePlanar_side k / w))
          (mul_pos hw (div_pos (referencePlanar_side_pos k) hw))
          (referencePlanar_widthTorusPotential (referencePlanar_side k / w) w
            (div_pos (referencePlanar_side_pos k) hw) hw) χ α M h n' j)).variation
        univ) atTop (𝓝 0) := by
  have h1 := referencePlanar_widthCoefficient_tendsto (r := r) w hw M h n hM χ α j
  have h2 := referencePlanar_widthCoefficient_tendsto (r := r) w hw M h n' hM' χ α j
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using h1.add h2) (fun _ => zero_le) (fun k => ?_)
  rw [sub_sub_sub_comm]
  exact (VectorMeasure.variation_sub_le) univ

/-- The same `liminf` bound for the difference of two cutoffs, formed before variation. -/
theorem referencePlanar_widthCoefficient_sub_steinerWeight_le_liminf {r q f : ℕ}
    [Nonempty (Fin (r+q))] (w : ℝ) (hw : 0 < w) (M : ℕ) (h : ℤ) (n n' : ℕ) (hh : 0 ≤ h) (hM : h + (n : ℤ) ≤ M)
    (hM' : h + (n' : ℤ) ≤ M) (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (j : Fin f ⊕ Fin q) (κ : ℝ) (hκ : 0 ≤ κ) :
    ∫⁻ y, referencePlanar_steinerWeight κ y
        ∂(referencePlanar_widthCoefficient (r := r) w χ α h n j -
          referencePlanar_widthCoefficient (r := r) w χ α h n' j).variation ≤
      liminf (fun k => ∫⁻ y, referencePlanar_torusSteinerWeight k κ y
        ∂(referenceUV_torusCoefficient (r := r) (w * (referencePlanar_side k / w))
            (mul_pos hw (div_pos (referencePlanar_side_pos k) hw))
            (referencePlanar_widthTorusPotential (referencePlanar_side k / w) w
              (div_pos (referencePlanar_side_pos k) hw) hw) χ α M h n j -
          referenceUV_torusCoefficient (r := r) (w * (referencePlanar_side k / w))
            (mul_pos hw (div_pos (referencePlanar_side_pos k) hw))
            (referencePlanar_widthTorusPotential (referencePlanar_side k / w) w
              (div_pos (referencePlanar_side_pos k) hw) hw) χ α M h n' j).variation)
        atTop := by
  have : Nonempty (Fin f ⊕ Fin q) := ⟨j⟩
  exact referencePlanar_lintegral_variation_le_liminf _ _
    (referencePlanar_widthCoefficient_sub_tendsto (r := r) w hw M h n n' hh hM hM' χ α j) _
    (referencePlanar_steinerWeight_measurable κ) _ _ boxes_measurableSet boxes_mono boxes_cover
    (referencePlanar_steinerWeight_bdd κ) (referencePlanar_steinerWeight_eventually_le κ hκ)

/-- Steiner-weighted variation of the planar shell increment is bounded by
the limit inferior of the grouped torus contractions on their pinned chart.
This keeps the cancellation with the single-input carry inside variation. -/
theorem referencePlanar_widthShellIncrement_steinerWeight_le_liminf
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (w : ℝ) (hw : 0 < w) (M : ℕ) (h : ℤ) (n : ℕ) (hM : h + (n : ℤ) ≤ M)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d)))
    (α : Fin u.card → Bool × Bool) (j : Fin u.card ⊕ Fin q)
    (κ : ℝ) (hκ : 0 ≤ κ) :
    (∫⁻ y, referencePlanar_steinerWeight κ y
      ∂(referencePlanar_widthCoefficient (r := r) w χ α (h-1) (1+n) j -
        referencePlanar_widthCoefficient (r := r) w χ α h n j).variation) ≤
      liminf (fun k =>
        let T := referencePlanar_side k / w
        let hT := div_pos (referencePlanar_side_pos k) hw
        let L := w*T
        let hL := mul_pos hw hT
        letI : Fact (0 < L) := ⟨hL⟩
        let v := referencePlanar_widthTorusPotential T w hT hw
        ∫⁻ y, referencePlanar_torusSteinerWeight k κ y
          ∂((referenceUV_torusShellArityCoefficient (r := r) L hL M (h-1) 1 n 1 v χ u α j -
              referenceUV_torusShellArityCoefficient (r := r) L hL M h 0 n 1 v χ u α j) +
            referenceUV_torusNonlinearShellCoefficient (r := r) L hL M h n v χ u α j).variation)
        atTop := by
  have : Nonempty (Fin u.card ⊕ Fin q) := ⟨j⟩
  exact referencePlanar_lintegral_variation_le_liminf _ _
    (referencePlanar_widthShellIncrement_contractions_tendsto (r := r)
      w hw M h n hM χ u α j) _
    (referencePlanar_steinerWeight_measurable κ) _ _ boxes_measurableSet boxes_mono boxes_cover
    (referencePlanar_steinerWeight_bdd κ) (referencePlanar_steinerWeight_eventually_le κ hκ)

/-- With no coupling vertex and no source there is no planar coefficient with a fermion
leg (the planar copy of `referenceUV_torusCoefficient_zeroCouplingOrder_at_zeroSources`). -/
theorem referencePlanar_widthCoefficient_zeroOrder {f : ℕ} (w : ℝ) (χ : Fin 0 → Bool)
    (α : Fin f → Bool × Bool) (h : ℤ) (n : ℕ) (j : Fin f ⊕ Fin 0) :
    referencePlanar_widthCoefficient (r := 0) w χ α h n j = 0 := by
  have hf : 0 < f := by
    rcases j with i | i
    · exact (Nat.zero_le i.val).trans_lt i.isLt
    · exact Fin.elim0 i
  have : IsEmpty {s // s ∈ referenceUV_bareSelections 0 0 f} := by
    have he := referenceUV_bareSelections_eq_empty (r := 0) (q := 0) (f := f) (by omega)
    exact ⟨fun s => Finset.notMem_empty s.1 (he ▸ s.2)⟩
  simp [referencePlanar_widthCoefficient, referenceUV_symmetrizeCoefficient,
    referencePlanar_widthOrderedCoefficient]

end TiltedIsing.Impl.RG
