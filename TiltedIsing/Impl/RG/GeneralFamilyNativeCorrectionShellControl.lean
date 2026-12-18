-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GeneralFamilyNativeCorrectionGram
import TiltedIsing.Impl.RG.GeneralFamilyNativeCorrectionJets
import TiltedIsing.Impl.RG.InfraredCovarianceLatticeSum
import TiltedIsing.Impl.RG.JetKernelOneStepMultiplierFactors
import Mathlib.Tactic

/-! # Signed tree line and Gram data for the fixed-scale correction

§5.4.1 [`sec:infrared-scales`]. Both estimates use the same correction and the actual
scale of the native chart. The weighted line sum retains both leg orders.
-/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Classical Lozenge Dimers
open scoped BigOperators

/-- Every differentiated line of the fixed-scale correction is summable
with a common positive stretched-exponential reserve, at the actual
native scale of the chart. -/
theorem nativeFirstStepCorrection_jetLineMass
    (w : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hboundary : 4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi)
    (hsep : 6*d < ‖liquidRootPlus w - liquidRootMinus w‖)
    (A : AdaptedInfraredCutoffData) (hD : A.shell.D = kasteleynSymbol w)
    (hp₀ : A.shell.p 0 = liquidRootPlus w) (hp₁ : A.shell.p 1 = liquidRootMinus w)
    (hmargin : 2*A.shell.dStar.val*‖A.A.symm.toContinuousLinearMap‖ ≤ d) :
    let g := sourceRGShellPairing A (nativeFirstStepCorrectionSymbol d A)
    let s := A.shell.dStar.val
    ∃ κ c₁ : ℝ, 0 < κ ∧ 0 < c₁ ∧
      ∀ l m : JetLeg,
        Summable (fun x : ℤ × ℤ => ‖g.value (l,x) (m,0)‖ *
          jetKernelOneStepLineWeight κ s x) ∧
        (∑' x : ℤ × ℤ, ‖g.value (l,x) (m,0)‖ *
          jetKernelOneStepLineWeight κ s x) ≤ c₁ * s^(l.2.order + m.2.order) / s := by
  let f := nativeFirstStepCorrectionSymbol d A
  let g := sourceRGShellPairing A f
  let s := A.shell.dStar.val
  have hs : 0 < s := A.shell.dStar.property
  let I := JetLeg × JetLeg
  let order (j : I) := j.1.2.order + j.2.2.order
  let line (j : I) (x : ℤ × ℤ) := g.value (j.1,x) (j.2,0)
  have hdecay (j : I) : ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ x : ℤ × ℤ,
      ‖line j x‖ ≤ B * s^(1 + order j) *
        Real.exp (-c * Real.sqrt (s * momentumNorm (x.1,x.2))) := by
    obtain ⟨B,c,hB,hc,hpoint⟩ :=
      nativeFirstStepCorrection_spatialDecay w d hd hboundary hsep A hD hp₀ hp₁ hmargin
        (j.1.2.val 0 + j.2.2.val 0) (j.1.2.val 1 + j.2.2.val 1)
    refine ⟨B / s^(1+order j),c,by positivity,hc,?_⟩
    intro x
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hs.ne')]
    change ‖jetKernelOneStepShellPairing
      (jetShellMultiplierJets (fun v => jetShellInverseDensity 1 (f v))) (j.1,x) (j.2,0)‖ ≤ _
    unfold jetKernelOneStepShellPairing
    split_ifs with h
    · let i := infraredLabelFlavor j.1.1
      obtain ⟨hf,hcomp⟩ :=
        nativeFirstStepCorrectionSymbol_regular w d hd hboundary hsep A hD hp₀ hp₁ hmargin i
      rw [sub_zero,jetShellMultiplierJets_eq_multiPartial f 1 i hf hcomp]
      simpa only [one_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,rgIntegerDisplacement] using
        hpoint i ((x.1 : ℝ),(x.2 : ℝ))
    · rw [norm_zero]
      positivity
  choose B c hB hc hdec using hdecay
  let j₀ : I := ((0,JetMultiIndex.zero),(0,JetMultiIndex.zero))
  let cMin := (Finset.univ : Finset I).inf' ⟨j₀,Finset.mem_univ j₀⟩ c
  have hcMin : 0 < cMin := (Finset.lt_inf'_iff _).2 (fun j _ => hc j)
  let BSum := ∑ j : I, B j
  have hBSum (j : I) : B j ≤ BSum :=
    Finset.single_le_sum (fun k _ => (hB k).le) (Finset.mem_univ j)
  have hBSumPos : 0 < BSum := (hB j₀).trans_le (hBSum j₀)
  obtain ⟨K,hK,hL1⟩ := infraredWeightedL1_le_of_decay cMin s hcMin hs
  refine ⟨cMin/2,K*BSum,by positivity,by positivity,?_⟩
  intro l m
  let j : I := (l,m)
  have hrate : cMin ≤ c j := Finset.inf'_le c (Finset.mem_univ j)
  have hpoint (x : ℤ × ℤ) : ‖line j x‖ ≤ BSum * s^(1+order j) *
      Real.exp (-cMin * Real.sqrt (s * momentumNorm (x.1,x.2))) := by
    apply (hdec j x).trans
    gcongr
    exact hBSum j
  have hsum := hL1 s (BSum*s^(1+order j)) hs le_rfl (by positivity) (line j) hpoint
  have hweight (x : ℤ × ℤ) :
      ‖line j x‖ * jetKernelOneStepLineWeight (cMin/2) s x ≤
        Real.exp ((cMin/2) * Real.sqrt (s * momentumNorm (x.1,x.2))) * ‖line j x‖ := by
    rw [mul_comm,jetKernelOneStepLineWeight]
    gcongr
    exact momentumProductNorm_le (rgIntegerDisplacement x)
  have hsum' := hsum.1.of_nonneg_of_le
    (fun x => mul_nonneg (norm_nonneg (line j x)) (Real.exp_nonneg _)) hweight
  refine ⟨hsum',?_⟩
  calc
    _ ≤ infraredWeightedL1 s cMin (line j) := hsum'.tsum_le_tsum hweight hsum.1
    _ ≤ K * (BSum*s^(1+order j)) / s^2 := hsum.2
    _ = _ := by
      change K * (BSum*s^(1+order j)) / s^2 = K*BSum*s^(order j) / s
      rw [pow_add,pow_one]
      field_simp [hs.ne']

/-- The differentiated line mass and the common Gram realization give the
primitive signed tree controls for the actual fixed-scale correction. -/
theorem nativeFirstStepCorrection_treeShellControl
    (w : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hboundary : 4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi)
    (hsep : 6*d < ‖liquidRootPlus w - liquidRootMinus w‖)
    (A : AdaptedInfraredCutoffData) (hD : A.shell.D = kasteleynSymbol w)
    (hp₀ : A.shell.p 0 = liquidRootPlus w) (hp₁ : A.shell.p 1 = liquidRootMinus w)
    (hmargin : 2*A.shell.dStar.val*‖A.A.symm.toContinuousLinearMap‖ ≤ d) :
    ∃ κ c₁ cΓ : ℝ, 0 < κ ∧
      Nonempty (JetKernelTreeShellControl (sourceRGShellPairing A
        (nativeFirstStepCorrectionSymbol d A)) κ A.shell.dStar.val c₁ cΓ) := by
  obtain ⟨κ,c₁,hκ,hc₁,hline⟩ :=
    nativeFirstStepCorrection_jetLineMass w d hd hboundary hsep A hD hp₀ hp₁ hmargin
  obtain ⟨cΓ,hcΓ,L,R,hg,hL,hR⟩ :=
    nativeFirstStepCorrection_jetGram w d hd hboundary hsep A hD hp₀ hp₁ hmargin
  refine ⟨κ,c₁,cΓ,hκ,⟨{
    gramSpace := _
    left := L
    right := R
    kappa_nonneg := hκ.le
    scale_pos := A.shell.dStar.property
    line_pos := hc₁
    gram_pos := hcΓ
    gram := hg
    left_bound := hL
    right_bound := hR
    line_summable := fun l m => (hline l m).1
    line_bound := fun l m => (hline l m).2 }⟩⟩

end TiltedIsing.Impl.RG.Weak51

