-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionSectorSum
public import TiltedIsing.Impl.RG.JetKernelNorm
import TiltedIsing.Impl.RG.JetKernelOneStepWeightGluing

/-! # Ordinary raw sector mass of a prepared lattice kernel -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The nonnegative empty-source rows give exactly the ordinary norm,
including when its mass is infinite. The field factorial occurs once
in each degree. -/
theorem routeB_ordinaryCorrectionSector_ofReal_tsum_eq_normAt
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (U : SourceWord → Raw)
    (hU : U [] = K.value) {κ ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : 0 < s) :
    let row := correctionSectorRow U (fun i : Fin 0 => i.elim0) κ ρ s
    (∑' y, ENNReal.ofReal (row y)) = K.normAt κ ρ s := by
  classical
  intro row
  rw [ENNReal.tsum_sigma', JetKernel.normAt]
  apply tsum_congr
  intro n
  let E : CorrectionPositiveWord n 0 ≃ (Fin (n+2) → JetLeg) × RGAnchoredPositionTuple (n+1) :=
    { toFun := fun y => (Prod.fst ∘ y.1.val, ⟨Prod.snd ∘ y.1.val, y.1.property⟩)
      invFun := fun y => (⟨fun i => (y.1 i, y.2.val i), y.2.property⟩, Fin.elim0)
      left_inv := by
        intro y
        exact Prod.ext (Subtype.ext rfl) (Subsingleton.elim _ _)
      right_inv := by
        intro y
        rfl }
  let c := ρ ^ (n+2) * s ^ ((n+2 : ℝ) / 2 - 2)
  let F (a : Fin (n+2) → JetLeg) (x : RGAnchoredPositionTuple (n+1)) :=
    ENNReal.ofReal (‖K.value (n+2) a x.val‖ * (s ^ jetWordOrder a * jetPositionWeight κ s x.val))
  have hF (y : CorrectionPositiveWord n 0) :
      ENNReal.ofReal (row ⟨n,y⟩) =
        (ENNReal.ofReal c * (Nat.factorial (n+2) : ENNReal)⁻¹) * F (E y).1 (E y).2 := by
    unfold row correctionSectorRow correctionRelativeSourceMass correctionRetainedWordWeight F
    simp only [List.ofFn_zero, hU, Set.range_eq_empty, Set.union_empty, Nat.cast_add, Nat.cast_ofNat]
    change ENNReal.ofReal (c * _) = _
    have hDiam : Metric.diam (Set.range (rgIntegerDisplacement ∘ Prod.snd ∘ y.1.val)) =
        (jetPositionDiameter (Prod.snd ∘ y.1.val) : ℝ) :=
      (jetKernelOneStep_diameter_eq_range (Prod.snd ∘ y.1.val)).symm
    rw [hDiam]
    let a := Prod.fst ∘ y.1.val
    let x := Prod.snd ∘ y.1.val
    change ENNReal.ofReal (c *
      (s ^ jetWordOrder a * jetPositionWeight κ s x / ((n+2).factorial : ℝ) *
        ‖K.value (n+2) a x‖)) = _
    have hPos : (0 : ℝ) < ((n+2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n+2)
    rw [show s ^ jetWordOrder a * jetPositionWeight κ s x / ((n+2).factorial : ℝ) *
        ‖K.value (n+2) a x‖ =
        ((n+2).factorial : ℝ)⁻¹ *
        (‖K.value (n+2) a x‖ * (s ^ jetWordOrder a * jetPositionWeight κ s x)) by ring,
      ENNReal.ofReal_mul (show 0 ≤ c by dsimp [c]; positivity),
      ENNReal.ofReal_mul (inv_nonneg.mpr hPos.le),
      ENNReal.ofReal_inv_of_pos hPos, ENNReal.ofReal_natCast, mul_assoc]
    rfl
  have hSector (a : Fin (n+2) → JetLeg) : (∑' x, F a x) = K.sectorNorm κ s (n+1) a := by
    simpa only [F, add_zero] using (K.sectorNorm_eq_at κ s (n+1) a 0).symm
  rw [tsum_congr hF, E.tsum_eq (fun y => _ * F y.1 y.2),
    ENNReal.tsum_mul_left, ENNReal.tsum_prod', JetKernel.degreeNorm, ← mul_assoc]
  simp_rw [hSector]
  rfl

/-- The empty source sector in the scalar displacement estimate has the
ordinary sampled norm, with the same field factorial and diameter. -/
theorem routeB_ordinaryCorrectionSector_mass_of_finiteAt
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (U : SourceWord → Raw)
    (hU : U [] = K.value) {κ ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : 0 < s)
    (hK : K.FiniteAt κ ρ s) :
    let row := correctionSectorRow U (fun i : Fin 0 => i.elim0) κ ρ s
    Summable row ∧ (∑' y, row y) = (K.normAt κ ρ s).toReal := by
  classical
  intro row
  have hNonneg (y) : 0 ≤ row y := by
    unfold row correctionSectorRow correctionRelativeSourceMass correctionRetainedWordWeight
    positivity
  have hMass := routeB_ordinaryCorrectionSector_ofReal_tsum_eq_normAt K U hU hρ hs (κ := κ)
  change (∑' y, ENNReal.ofReal (row y)) = K.normAt κ ρ s at hMass
  refine ⟨?_, ?_⟩
  · have hFinite : (∑' y, ENNReal.ofReal (row y)) ≠ ⊤ := by
      rw [hMass]
      exact hK.ne
    exact (ENNReal.summable_toReal hFinite).congr
      (fun y => ENNReal.toReal_ofReal (hNonneg y))
  · rw [← hMass, ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    exact tsum_congr fun y => (ENNReal.toReal_ofReal (hNonneg y)).symm

end TiltedIsing.Impl.RG.Packet3
