-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceOrdinarySectorMass
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! # Zero-transfer norm from the field-pinned marked sector -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The zero-transfer marked kernel costs at most the mass of the
one-source sector with the same degree weight. Dropping the source
coordinate in the spatial diameter only decreases that weight. -/
theorem routeB_zeroTransferKernel_normAt_le_of_sectorMass
    {p : Fin 2 → ℝ × ℝ} (U : SourceWord → Raw) (J : JetKernel p)
    (e : Fin 3) {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hs : 0 < s)
    (hJ : ∀ (n : ℕ) (a : Fin (n+2) → JetLeg) (x : RGAnchoredPositionTuple (n+1)),
      HasSum (fun z : Pt => U [(selectedPatchFourierCoord z, e)] (n+2) a x.val)
        (J.value (n+2) a x.val)) :
    let row := correctionSectorRow U (fun _ : Fin 1 => e) κ ρ s
    Summable row → J.normAt κ ρ s ≤ ENNReal.ofReal (∑' u, row u) := by
  classical
  intro row hMass
  let I := Σ n, CorrectionPositiveWord n 0
  let E : I × Pt ≃ (Σ n, CorrectionPositiveWord n 1) :=
    { toFun := fun u => ⟨u.1.1, (u.1.2.1, fun _ => u.2)⟩
      invFun := fun u => (⟨u.1, (u.2.1, Fin.elim0)⟩, u.2.2 0)
      left_inv := by
        rintro ⟨⟨n, x, v⟩, z⟩
        have hv : (Fin.elim0 : Fin 0 → Pt) = v := Subsingleton.elim _ _
        cases hv
        rfl
      right_inv := by
        rintro ⟨n, x, z⟩
        have hz : (fun _ : Fin 1 => z 0) = z := funext fun i =>
          congrArg z (Subsingleton.elim 0 i)
        simp only [hz] }
  let B (y : I × Pt) := row (E y)
  let C (n : ℕ) := ρ ^ (n+2) * s ^ (((n+2 : ℕ) : ℝ)/2 - 2)
  let W (u : I) := correctionRetainedWordWeight κ s u.2
  let Q : SourceWord → Raw := fun _ => J.value
  let A : I → ℝ := correctionSectorRow Q (fun i : Fin 0 => i.elim0) κ ρ s
  have hB : Summable B := E.summable_iff.mpr hMass
  have hAn (u : I) : 0 ≤ A u := by
    unfold A correctionSectorRow correctionRelativeSourceMass correctionRetainedWordWeight
    positivity
  have hC (n : ℕ) : 0 ≤ C n := by unfold C; positivity
  have hW (u : I) : 0 ≤ W u := by unfold W correctionRetainedWordWeight; positivity
  have hWeight (u : I) (z : Pt) : W u ≤ correctionRetainedWordWeight κ s (E (u,z)).2 := by
    unfold W correctionRetainedWordWeight
    simp only [Set.range_eq_empty, Set.union_empty]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hκ
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_left _ hs.le
    exact Metric.diam_mono Set.subset_union_left
      ((Set.finite_range _).union (Set.finite_range _)).isBounded
  have hLe (u : I) : A u ≤ ∑' z, B (u,z) := by
    let a := Prod.fst ∘ u.2.1.val
    let x : RGAnchoredPositionTuple (u.1+1) := ⟨Prod.snd ∘ u.2.1.val, u.2.1.property⟩
    have hCW : 0 ≤ C u.1 * W u := mul_nonneg (hC u.1) (hW u)
    have h := ((hJ u.1 a x).mul_left (↑(C u.1 * W u) : ℂ)).norm_le_of_bounded
      (hB.prod_factor u).hasSum (fun z => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hCW]
        change (C u.1 * W u) *
            ‖U [(selectedPatchFourierCoord z, e)] (u.1+2) a x.val‖ ≤
          C u.1 * (correctionRetainedWordWeight κ s (E (u,z)).2 *
            ‖U [(selectedPatchFourierCoord z, e)] (u.1+2) a x.val‖)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hWeight u z) (norm_nonneg _)) (hC u.1))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hCW, mul_assoc] at h
    change C u.1 * (W u * ‖J.value (u.1+2) a x.val‖) ≤ _
    exact h
  have hGroup := hB.hasSum.prod_fiberwise fun u => (hB.prod_factor u).hasSum
  have hA : Summable A := hGroup.summable.of_nonneg_of_le hAn hLe
  rw [← routeB_ordinaryCorrectionSector_ofReal_tsum_eq_normAt J Q rfl hρ hs,
    ← ENNReal.ofReal_tsum_of_nonneg hAn hA]
  apply ENNReal.ofReal_le_ofReal
  calc
    (∑' u, A u) ≤ ∑' u, ∑' z, B (u,z) := hA.tsum_le_tsum hLe hGroup.summable
    _ = ∑' y, B y := hGroup.tsum_eq
    _ = ∑' u, row u := E.tsum_eq row

end TiltedIsing.Impl.RG.Packet3
