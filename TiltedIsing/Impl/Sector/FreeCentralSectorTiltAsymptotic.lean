-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorGaussianShift

import TiltedIsing.Impl.Sector.FreeCentralSectorGaussianCompletion
import TiltedIsing.Impl.Sector.FreeCentralSectorShapeTilt
import TiltedIsing.Impl.Sector.FreeCentralSectorTiltCompact
import TiltedIsing.Impl.Sector.FreeCentralSectorPressureTilt

/-! # Reduction of the moving tilted comparison to the off-singular product estimate -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Set Matrix TiltedIsing.Impl.Lozenge

noncomputable section

private theorem thetaRealPhase_continuousAt (p : (ℝ × ℝ) × ℂ) (hp : 0 < p.2.im) :
    ContinuousAt (fun q : (ℝ × ℝ) × ℂ => freeSectorThetaRealPhase q.1.1 q.1.2 q.2) p := by
  let z (q : (ℝ × ℝ) × ℂ) := (q.1.1 : ℂ) * q.2 - (q.1.2 : ℂ)
  have hz : Continuous (fun q => (z q, q.2)) := by dsimp [z]; fun_prop
  have hJac : ContinuousAt (fun q : (ℝ × ℝ) × ℂ => jacobiTheta₂ (z q) q.2) p :=
    (continuousAt_jacobiTheta₂ (z p) hp).comp' (f := fun q => (z q, q.2)) hz.continuousAt
  have he : ContinuousAt (fun q : (ℝ × ℝ) × ℂ => ModularForm.eta q.2) p :=
    (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hp).continuousAt.comp continuousAt_snd
  have hExp : Continuous (fun q : (ℝ × ℝ) × ℂ =>
      Complex.exp (Real.pi * Complex.I * q.2 * (q.1.1 : ℂ) ^ 2)) := by fun_prop
  exact ((hJac.mul hExp.continuousAt).div he (ModularForm.eta_ne_zero hp)).norm

private theorem thetaGaussianFactor_continuousAt (p : ℂ × (ℝ × ℝ)) (hp : 0 < p.1.im) :
    ContinuousAt (fun q : ℂ × (ℝ × ℝ) => freeSectorThetaGaussianFactor q.1 q.2) p := by
  unfold freeSectorThetaGaussianFactor
  apply ContinuousAt.div_const
  refine tendsto_finsetSum Finset.univ fun i _ => ?_
  let f (q : ℂ × (ℝ × ℝ)) : (ℝ × ℝ) × ℂ :=
    ((-q.2.2 / 2 + (i.1.1 : ℝ) / 2, q.2.1 / 2 + (i.2.1 : ℝ) / 2), q.1)
  have hf : Continuous f := by dsimp [f]; fun_prop
  exact ((thetaRealPhase_continuousAt (f p) hp).comp hf.continuousAt).pow 2

private def bulkAndShift (p : Matrix (Fin 2) (Fin 2) ℝ × (ℝ × ℝ)) : ℝ × (ℝ × ℝ) :=
  let t : Fin 2 → ℝ := ![p.2.1, p.2.2]
  let v := p.1 *ᵥ t
  (t ⬝ᵥ v / (2 * Real.pi), (v 0 / Real.pi, v 1 / Real.pi))

private theorem bulkAndShift_continuous : Continuous bulkAndShift := by
  have h (i : Fin 2) : Continuous (fun p : Matrix (Fin 2) (Fin 2) ℝ × (ℝ × ℝ) =>
      p.1 i 0 * p.2.1 + p.1 i 1 * p.2.2) :=
    (((continuous_apply_apply i 0).comp continuous_fst).mul continuous_snd.fst).add
      (((continuous_apply_apply i 1).comp continuous_fst).mul continuous_snd.snd)
  unfold bulkAndShift
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact (((continuous_snd.fst.mul (h 0)).add (continuous_snd.snd.mul (h 1))).div_const _).prodMk
    (((h 0).div_const _).prodMk ((h 1).div_const _))

private theorem matchedCenter_integral (T : RGTorusShape) (ρ : OpenDensitySimplex)
    (counts : Fin 3 → ℕ)
    (hk : ∃ M : RGTorusPerfectEdgeMatching T, rgTorusPerfectMatchingOrientationCounts M = counts)
    (hρ : ∀ i, ρ.1 i = (counts i.rev : ℝ) / freeSectorVolume T) :
    ∃ q : HexCoord, freeSectorCenter T ρ = realHex q := by
  obtain ⟨M, hM⟩ := hk
  obtain ⟨q, hq⟩ := freeSectorHomologyStatement.1 T M
  exact ⟨q, (freeSectorHomologyStatement.2.2 T counts ρ hρ).trans (hM ▸ hq)⟩

private theorem thetaPartition_eq_factor_sub_center (T : RGTorusShape) (ρ ρ' : OpenDensitySimplex)
    (q : HexCoord) (hq : freeSectorCenter T ρ = realHex q) :
    (∑ i : TorusParityClass, freeSectorThetaProduct T ρ' (freeSectorParityTwist i)) / 2 =
      freeSectorThetaGaussianFactor (freeSectorConformalShape T ρ')
        (freeSectorCenter T ρ' - freeSectorCenter T ρ) := by
  rw [freeSectorThetaPartition_eq_shiftedGaussian, freeSectorThetaGaussianFactor_eq, hq]
  congr 1
  rw [← freeSectorShiftedGaussianSum_add_int T ρ' (freeSectorCenter T ρ' - realHex q) q,
    sub_add_cancel]

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. The full tilted partition
comparison follows from the off-singular product estimate. The singular
extension and four-term sum, bulk expansion, motion of the Gaussian
parameters, and completion of the square are internal. The multiplier
is the reciprocal of the eta prefactor at the original shape. -/
theorem freeSectorTiltedPartitionAsymptoticStatement_of_offSingular
    (hoff : FreeSectorOffSingularThetaComparisonStatement) :
    FreeSectorTiltedPartitionAsymptoticStatement := by
  intro K hK H
  obtain ⟨S, hS, hSmem, L, hL, hLpos, hLmem, hshape⟩ :=
    freeSectorTiltedShape_compact_comparison K hK H
  let B := Metric.closedBall (0 : ℝ × ℝ) 1
  obtain ⟨D, hD⟩ := (hS.prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn
    (s := S ×ˢ B) bulkAndShift_continuous.continuousOn
  let R := max 1 D + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let A := Icc (-R) R ×ˢ (L ×ˢ Metric.closedBall (0 : ℝ × ℝ) R)
  let F (p : ℝ × (ℂ × (ℝ × ℝ))) := Real.exp p.1 * freeSectorThetaGaussianFactor p.2.1 p.2.2
  have hA : IsCompact A := isCompact_Icc.prod (hL.prod (isCompact_closedBall _ _))
  have hF : ContinuousOn F A := by
    intro p hp
    have hc := (thetaGaussianFactor_continuousAt p.2 (hLpos _ hp.2.1)).comp continuousAt_snd
    exact ((Real.continuous_exp.continuousAt.comp continuousAt_fst).mul hc).continuousWithinAt
  refine ⟨1, one_pos, fun ε hε => ?_⟩
  obtain ⟨r, hr, hFcont⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hA.uniformContinuousOn_of_continuous hF) (ε / 2) (by positivity)
  let d := min 1 r
  have hd : 0 < d := lt_min one_pos hr
  obtain ⟨N₁, hshape₁⟩ := hshape d hd
  obtain ⟨N₂, hcenter⟩ := freeSectorTiltedCenter_approx K hK H hd
  obtain ⟨C, hC, N₃, hpressure⟩ := freeSectorTiltedPressure_centered_error K hK H
  obtain ⟨N₄, hN₄⟩ := exists_nat_gt (C / d)
  let δ := ε / (2 * Real.exp R)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N₅, hZ⟩ := (freeSectorTiltedThetaAssemblyStatement_of_thetaComparison
    (freeSectorThetaComparisonStatement_of_offSingular hoff)) K hK H δ hδ
  let N₀ := max (max N₁ N₂) (max N₃ (max N₄ N₅))
  have h₁ : N₁ ≤ N₀ := by dsimp [N₀]; omega
  have h₂ : N₂ ≤ N₀ := by dsimp [N₀]; omega
  have h₃ : N₃ ≤ N₀ := by dsimp [N₀]; omega
  have h₄ : N₄ ≤ N₀ := by dsimp [N₀]; omega
  have h₅ : N₅ ≤ N₀ := by dsimp [N₀]; omega
  refine ⟨N₀, fun T hN hT counts hk ρ hρ hcounts => ?_⟩
  obtain ⟨q, hq⟩ := matchedCenter_integral T ρ counts hk hcounts
  let τ := freeSectorConformalShape T ρ
  let a := 1 / (‖ModularForm.eta τ‖ ^ 2 * Real.sqrt (2 * τ.im))
  refine ⟨a, fun t ht => ?_⟩
  obtain ⟨ρ', hw, hz⟩ := hZ T (h₅.trans hN) hT ρ hρ t ht
  let τ' := freeSectorConformalShape T ρ'
  let m := freeSectorGaussianTiltCenter T ρ t
  let m' := freeSectorCenter T ρ' - freeSectorCenter T ρ
  let v : Fin 2 → ℝ := ![t.1, t.2]
  let E := (v ⬝ᵥ (freeSectorGaussianScale T ρ *ᵥ v)) / (2 * Real.pi)
  let E' := freeSectorVolume T * (freeSectorPressure ρ' - freeSectorPressure ρ) -
    (t.1 * (freeSectorCenter T ρ).1 + t.2 * (freeSectorCenter T ρ).2)
  let Z := Real.exp (-(freeSectorVolume T * freeSectorPressure ρ')) * freeSectorTiltedPartition T ρ t
  have hm := hcenter T (h₂.trans hN) hT ρ hρ t ht ρ' hw
  have hE : |E' - E| ≤ d := by
    refine (hpressure T (h₃.trans hN) hT ρ hρ t ht ρ' hw).trans ?_
    have hn : 0 < (T.scale : ℝ) := by positivity
    apply (div_le_iff₀ hn).2
    have hN' : (N₄ : ℝ) ≤ (T.scale : ℝ) := Nat.cast_le.mpr (h₄.trans hN)
    simpa only [mul_comm d (T.scale : ℝ)] using ((div_lt_iff₀ hd).1 (hN₄.trans_le hN')).le
  obtain ⟨hτ', hτdist⟩ := hshape₁ T (h₁.trans hN) hT ρ hρ t ht ρ' hw
  have hEt : ‖(E, m)‖ ≤ D := hD (freeSectorGaussianScale T ρ, t)
    ⟨hSmem T hT ρ hρ, Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using ht)⟩
  have hb (x y : ℝ) (hy : |y| ≤ D) (hxy : |x - y| ≤ d) : |x| ≤ R := by
    calc
      _ ≤ |x - y| + |y| := by simpa only [sub_add_cancel] using abs_add_le (x - y) y
      _ ≤ d + D := add_le_add hxy hy
      _ ≤ R := by dsimp [R]; linarith only [min_le_left 1 r, le_max_right 1 D]
  have hE₀ : |E| ≤ D := by simpa only [Real.norm_eq_abs] using (norm_prod_le_iff.mp hEt).1
  have hm₀ : ‖m‖ ≤ D := (norm_prod_le_iff.mp hEt).2
  have hE' := hb E' E hE₀ hE
  have hm' : ‖m'‖ ≤ R := by
    have ht' := norm_add_le (m' - m) m
    rw [sub_add_cancel] at ht'
    exact ht'.trans (by dsimp [R]; linarith only [hm, hm₀, min_le_left 1 r, le_max_right 1 D])
  have hp : (E, (τ, m)) ∈ A :=
    ⟨abs_le.mp (hE₀.trans (by dsimp [R]; linarith [le_max_right 1 D])),
      hLmem T hT ρ hρ, Metric.mem_closedBall.mpr
        (by rw [dist_zero_right]; exact hm₀.trans (by dsimp [R]; linarith [le_max_right 1 D]))⟩
  have hp' : (E', (τ', m')) ∈ A :=
    ⟨abs_le.mp hE', hτ', Metric.mem_closedBall.mpr (by rwa [dist_zero_right])⟩
  have hdist : dist (E', (τ', m')) (E, (τ, m)) ≤ r := by
    rw [Prod.dist_eq, Prod.dist_eq, max_le_iff, max_le_iff, Real.dist_eq, dist_eq_norm m' m]
    exact ⟨hE.trans (min_le_right _ _), hτdist.trans (min_le_right _ _), hm.trans (min_le_right _ _)⟩
  have hf : |F (E', (τ', m')) - F (E, (τ, m))| ≤ ε / 2 :=
    Real.dist_eq _ _ ▸ hFcont _ hp' _ hp hdist
  have hz' : |Z - freeSectorThetaGaussianFactor τ' m'| ≤ δ := by
    rw [thetaPartition_eq_factor_sub_center T ρ ρ' q hq] at hz
    exact hz
  have hZ' : freeSectorCenteredPartition T ρ t = Real.exp E' * Z := by
    unfold freeSectorCenteredPartition
    dsimp [E', Z]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hG : a * freeSectorGaussianSum T ρ t = F (E, (τ, m)) := by
    dsimp only [F]
    rw [freeSectorGaussianSum_eq_exp_mul_shifted, freeSectorThetaGaussianFactor_eq]
    dsimp [a, E, m]
    ring
  have hExp : Real.exp E' ≤ Real.exp R := Real.exp_le_exp.mpr (abs_le.mp hE').2
  rw [hZ', hG]
  calc
    _ = |Real.exp E' * (Z - freeSectorThetaGaussianFactor τ' m') +
      (F (E', (τ', m')) - F (E, (τ, m)))| := by dsimp [F]; congr 1; ring
    _ ≤ Real.exp E' * |Z - freeSectorThetaGaussianFactor τ' m'| + ε / 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      exact add_le_add le_rfl hf
    _ ≤ Real.exp R * δ + ε / 2 :=
      add_le_add (mul_le_mul hExp hz' (abs_nonneg _) (Real.exp_nonneg _)) le_rfl
    _ = ε := by dsimp [δ]; field_simp [(Real.exp_pos R).ne']; ring

/-- The off-singular determinant comparison suffices for the uniform
central-sector probability estimate. -/
theorem freeCentralSectorMassStatement_of_offSingular
    (hoff : FreeSectorOffSingularThetaComparisonStatement) : FreeCentralSectorMassStatement :=
  freeCentralSectorMassStatement_of_tiltedPartition
    (freeSectorTiltedPartitionAsymptoticStatement_of_offSingular hoff)

end

end TiltedIsing.Impl.RG

end
