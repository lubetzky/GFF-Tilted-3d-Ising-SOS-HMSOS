-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitMovingWitness
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2Curvature
import all TiltedIsing.Impl.Transfer.LastModeMovingUniformShellBounds
import Mathlib.Tactic

/-! # Native unselected denominator guards on the physical prefix -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Transfer Weak51

noncomputable section

/-- The native scalar readout can use the curvature reserve of the
supplied member at every positive shell. At shell zero the exact zero
set of the dressed dispersion gives nonvanishing on the active
unselected array. Both conclusions use the same nearest pair. -/
theorem physicalT3_nativeUnselectedGuards_of_zeroSet_and_ratios
    (support : ℝ) (hsupport : 0 < support) :
    ∃ cap > 0, ∀ (W : CoefficientRgCompactLiquidWeightSet)
      (s : {x : ℝ // 0 < x}) (b : ℝ) (P : VacuumPacketOneMember W support s b),
      s.val ≤ cap → ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
      let O := P.O i y
      let A := movingNativeChart O
      let D := rgDressedFourierDispersion (sourceFastSetup (P.fast i) y)
      let p w := rgFourierProjection (A.shell.p w)
      (∀ k, D k = 0 ↔ k = p 0 ∨ k = p 1) →
      ∀ (V : JetKernel A.shell.p)
        (u : (j : ℕ) → KernelState (physicalKernelChart A false) j),
      PhysicalT3ReferenceHistory A V u →
      let z j := KernelChart.z (u j).1
      let Z := criticalComplexCumulativeNormalization z
      (∀ k, ‖z k‖ ≤ 1 / 4) →
      ∀ (H : ℝ), 0 < H →
      ∀ {T : RGTorusShape}, rgTorusShapeNorm T ≤ H →
      ∀ (G : CoefficientRgSampledPhysicalGrid T) (selected : Fin 2 → Fin G.modes) (J : ℕ) (lo hi : ℝ),
      PhysicalT3TerminalGeometry G A u selected J lo hi →
      let q := physicalT3NativeMomentum G A
      let L i := linearDispersion A.shell (G.grid i).1 (q i)
      let R i := localDispersion A.shell (G.grid i).1 (q i) - L i
      let χ j i := nativeAdaptedInfraredCutoff A j (q i)
      (∀ j ≤ J, ∀ i, i ∉ Finset.univ.image selected → χ j i ≠ 0 →
        L i + R i / Z (j-1) ≠ 0 ∧ (1 + z j * (χ j i : ℂ)) * L i + R i / Z (j-1) ≠ 0) ∧
      (∀ j < J, ∀ i, i ∉ Finset.univ.image selected → χ (j+1) i ≠ 0 →
        L i ≠ 0 ∧ ‖R i / (Z j * L i)‖ ≤ 1 / 2) ∧
      (∀ j i, χ (j+1) i ≠ 0 → ‖R i / Z j‖ ≤ ‖L i‖ / 4) := by
  classical
  obtain ⟨cap, hcap, hCurvature⟩ := physicalT2_remainingCurvature_of_member support hsupport
  refine ⟨cap, hcap, ?_⟩
  intro W s b P hs i y O A D p hZero V u hHistory z Z hz H hH T hShape G selected J lo hi
    hGeo q L R χ
  let Dₙ := physicalNativeShellChart A
  have hnear := hGeo.2.2.2.1
  have hq (i : Fin G.modes) (hi : i ∉ Finset.univ.image selected) : 0 < ‖q i‖ := by
    have hne : i ≠ selected (G.grid i).1 := fun he =>
      hi (Finset.mem_image.mpr ⟨(G.grid i).1, Finset.mem_univ _, he.symm⟩)
    refine lt_of_lt_of_le ?_ (hnear.unselected_norm_ge hH hShape i hne)
    positivity
  have hL (i : Fin G.modes) (hi : i ∉ Finset.univ.image selected) : 0 < ‖L i‖ := by
    change 0 < ‖linearDispersion A.shell (G.grid i).1 (q i)‖
    rw [adaptedLinearDispersion_norm]
    refine (norm_pos_iff.mpr ?_).trans_le (momentumProductNorm_le _)
    intro he
    apply (norm_pos_iff.mp (hq i hi))
    exact A.A.injective (by simpa only [map_zero] using he)
  have hCurv (j : ℕ) (k : Fin G.modes) (hχ : χ (j+1) k ≠ 0) :
      ‖R k / Z j‖ ≤ ‖L k‖ / 4 :=
    hCurvature W s b P hs i y z hz j (G.grid k).1 (q k) hχ
  refine ⟨?_, ?_, hCurv⟩
  · intro j hj k hk hχ
    cases j with
    | zero =>
      have hD : A.shell.D (A.shell.p (G.grid k).1 + q k) =
          D (rgFourierProjection (A.shell.p (G.grid k).1 + q k)) := by
        dsimp only [D]
        rw [rgDressedFourierDispersion_projection]
        exact (P.chart i y).2.2.1 _
      have hNe : localDispersion A.shell (G.grid k).1 (q k) ≠ 0 := by
        intro he
        have hDisp : D (rgFourierProjection (A.shell.p (G.grid k).1 + q k)) = 0 :=
          hD.symm.trans he
        have hdist := lastMode_adaptedSupport_nearerCenter Dₙ 0 (G.grid k).1 (q k) hχ
        change min (dist (rgFourierProjection (A.shell.p (G.grid k).1 + q k)) (p 0))
          (dist (rgFourierProjection (A.shell.p (G.grid k).1 + q k)) (p 1)) = ‖q k‖ at hdist
        have hz : ‖q k‖ = 0 := by
          rcases (hZero _).mp hDisp with hp | hp
          · rw [hp, dist_self, min_eq_left dist_nonneg] at hdist
            exact hdist.symm
          · rw [hp, dist_self, min_eq_right dist_nonneg] at hdist
            exact hdist.symm
        exact (hq k hk).ne' hz
      have hz₀ : z 0 = 0 := hHistory.scalar_prefix.1
      have hZ₀ : Z (0-1) = 1 := rfl
      have hlocal : L k + R k = localDispersion A.shell (G.grid k).1 (q k) := by
        dsimp only [R, L]
        abel
      rw [hz₀, zero_mul, add_zero, one_mul, hZ₀, div_one, hlocal]
      exact ⟨hNe, hNe⟩
    | succ j =>
      change L k + R k / Z j ≠ 0 ∧ (1 + z (j+1) * (χ (j+1) k : ℂ)) * L k + R k / Z j ≠ 0
      have hR := hCurv j k hχ
      have hC := lastMode_adaptedCutoff_bounds Dₙ (j+1) (q k)
      have hzχ : ‖z (j+1) * (χ (j+1) k : ℂ)‖ ≤ 1 / 4 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ χ (j+1) k from hC.1)]
        exact (mul_le_of_le_one_right (norm_nonneg _) hC.2.1).trans (hz (j+1))
      have hmain : (3/4 : ℝ) * ‖L k‖ ≤ ‖(1 + z (j+1) * (χ (j+1) k : ℂ)) * L k‖ := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          (by linarith [norm_one_add_ge (x := z (j+1) * (χ (j+1) k : ℂ))]) (norm_nonneg _)
      have hpos := hL k hk
      have hA := norm_sub_le (L k + R k / Z j) (R k / Z j)
      have hB := norm_sub_le ((1 + z (j+1) * (χ (j+1) k : ℂ)) * L k + R k / Z j) (R k / Z j)
      rw [add_sub_cancel_right] at hA hB
      exact ⟨norm_pos_iff.mp (by linarith), norm_pos_iff.mp (by linarith)⟩
  · intro j _ k hk hχ
    have hpos := hL k hk
    refine ⟨norm_pos_iff.mp hpos, ?_⟩
    rw [← div_div, norm_div, div_le_iff₀ hpos]
    linarith [hCurv j k hχ]

end

end TiltedIsing.Impl.RG.Packet3
