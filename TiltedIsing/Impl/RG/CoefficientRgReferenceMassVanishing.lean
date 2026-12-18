-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceInversionStep
public import TiltedIsing.Impl.RG.CriticalFlowMatchingShell
import TiltedIsing.Impl.RG.JetKernelQuadraticDefect
import Mathlib.Tactic

/-! # Exact vanishing of the reference mass in the causal recursion -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped BigOperators

private theorem inversionPhase_quadratic (w : Fin 2) (m : JetMultiIndex) :
    (∏ i, coefficientRgInversionPhase (jetQuadraticWord w m i)) =
      -((-1 : ℂ) ^ m.order) := by
  fin_cases w <;>
    norm_num [Fin.prod_univ_two, coefficientRgInversionPhase, jetQuadraticWord,
      jetBlackLabel, jetWhiteLabel, jetLabelSign, JetMultiIndex.zero, JetMultiIndex.order]

private theorem inversionPhase_quadratic_unit (w e : Fin 2) :
    (∏ i, coefficientRgInversionPhase (jetQuadraticWord w (JetMultiIndex.unit e) i)) = 1 := by
  rw [inversionPhase_quadratic]
  fin_cases e <;> norm_num [JetMultiIndex.order, JetMultiIndex.unit, Fin.sum_univ_two]

private theorem inversionPhase_quartic :
    (∏ i, coefficientRgInversionPhase (jetQuarticWord i)) = 1 := by
  norm_num [Fin.prod_univ_four, coefficientRgInversionPhase, jetQuarticWord,
    jetLabelSign, JetMultiIndex.zero, JetMultiIndex.order]

private theorem onsite_referenceInversion
    (p : Fin 2 → ℝ × ℝ) (d : ℕ) (hd : 2 ≤ d) (he : Even d)
    (b : Fin d → JetLeg) (hb : InfraredBalancedLabels (fun i => (b i).1))
    (hm : jetWordMomentum p b = 0) (c : ℂ)
    (hphase : (∏ i, coefficientRgInversionPhase (b i)) = 1) :
    (JetKernel.onsite p d hd he b hb hm c).HasReferenceInversion := by
  intro n a x
  by_cases hn : n = d
  · subst n
    rw [JetKernel.onsite_value, JetKernel.onsite_value]
    simp only [neg_inj]
    split_ifs
    · by_cases ha : jetWordDelta b a = 0
      · simp [ha]
      · obtain ⟨π, hπ⟩ := jetWordDelta_nonzero b a ha
        have hp : (∏ i, coefficientRgInversionPhase (a i)) = 1 := by
          rw [← hπ] at hphase
          exact (Equiv.prod_comp π (fun i => coefficientRgInversionPhase (a i))).symm.trans hphase
        rw [hp, one_mul]
    · simp
  · simp [JetKernel.onsite, hn]

/-- Inversion forces the actual zero-momentum quadratic coefficient
to vanish in each flavour, including the sum over its white leg
(the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem JetKernel.HasReferenceInversion.localReadout_nu
    {p : Fin 2 → ℝ × ℝ} {V : JetKernel p}
    (hV : V.HasReferenceInversion) {s : ℝ} (hs : 0 < s) (w : Fin 2) :
    (V.localReadout s).nu w = 0 := by
  let a := jetQuadraticWord w JetMultiIndex.zero
  let f (z : ℤ × ℤ) := V.value 2 a ![0, z]
  have hf (z : ℤ × ℤ) : f (-z) = -f z := by
    have h := hV 2 a ![0, z]
    have hx : (fun i : Fin 2 => -(![0, z] : Fin 2 → ℤ × ℤ) i) = ![0, -z] := by
      funext i
      fin_cases i <;> simp
    rw [hx, inversionPhase_quadratic] at h
    simpa [f, a, JetMultiIndex.order, JetMultiIndex.zero] using h
  have hsum : (∑' z, f z) = -(∑' z, f z) := by
    calc
      (∑' z, f z) = ∑' z, f (-z) := ((Equiv.neg (ℤ × ℤ)).tsum_eq f).symm
      _ = -(∑' z, f z) := by simp only [hf, tsum_neg]
  have hz : (∑' z, f z) = 0 := by linear_combination hsum / 2
  have h := V.localReadout_mass_lattice s hs w
  change (s : ℂ) * (V.localReadout s).nu w = ∑' z, f z at h
  exact (mul_eq_zero.mp (h.trans hz)).resolve_left (Complex.ofReal_ne_zero.mpr hs.ne')

private theorem localize_referenceInversion
    (p : Fin 2 → ℝ × ℝ) (s : ℝ) (l : JetLocalCoefficients) (h : ∀ w, l.nu w = 0) :
    (JetKernel.localize p s l).HasReferenceInversion := by
  intro n a x
  have hS (w : Fin 2) (e : Fin 2) :
      (jetLocalQuadratic p w (JetMultiIndex.unit e) (Complex.I * l.slope w e)).HasReferenceInversion :=
    onsite_referenceInversion _ _ _ _ _ _ _ _ (inversionPhase_quadratic_unit w e)
  have hQ : (jetLocalQuartic p l.quartic).HasReferenceInversion :=
    onsite_referenceInversion _ _ _ _ _ _ _ _ inversionPhase_quartic
  have hzero (w : Fin 2) (z : Fin n → ℤ × ℤ) :
      (jetLocalQuadratic p w JetMultiIndex.zero ((s : ℂ) * l.nu w)).value n a z = 0 := by
    simp [h, jetLocalQuadratic, JetKernel.onsite]
  simp only [JetKernel.localize, JetKernel.add, JetKernel.finSum, hzero, Finset.sum_const_zero,
    zero_add, hS _ _ n a x, hQ n a x, Finset.mul_sum, mul_add]

private theorem remainder_referenceInversion
    {p : Fin 2 → ℝ × ℝ} {s : ℝ} (hs : 0 < s) {V : JetKernel p} (hV : V.HasReferenceInversion) :
    (sourceRGRemainder s V).HasReferenceInversion := by
  intro n a x
  have hL := localize_referenceInversion p s (V.localReadout s) (hV.localReadout_nu hs)
  simp only [sourceRGRemainder, JetKernel.add, JetKernel.smul, hV n a x, hL n a x]
  ring

private theorem referenceInput_inversion
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
    (hlocal : ∀ j w, (H.localCoefficients j).nu w = 0)
    (hg : ∀ j w (q : ℝ × ℝ), g j w (-q) = -g j w q) (j : ℕ) :
    ((JetKernel.localize D.shell.p (infraredScale D.shell j) (H.localCoefficients j)).add
      (sourceRGRemainder (infraredScale D.shell j)
        (sourceRGIntegratedKernel D g H (JetKernel.zero D.shell.p) j))).HasReferenceInversion := by
  have hin (k : ℕ) (hU : (sourceRGIntegratedKernel D g H (JetKernel.zero D.shell.p) k).HasReferenceInversion) :
      ((JetKernel.localize D.shell.p (infraredScale D.shell k) (H.localCoefficients k)).add
        (sourceRGRemainder (infraredScale D.shell k)
          (sourceRGIntegratedKernel D g H (JetKernel.zero D.shell.p) k))).HasReferenceInversion := by
    intro n a x
    have hs : 0 < infraredScale D.shell k := div_pos D.shell.dStar.property (by positivity)
    simp only [JetKernel.add, localize_referenceInversion _ _ _ (hlocal k) n a x,
      remainder_referenceInversion hs hU n a x, mul_add]
  apply hin
  induction j with
  | zero => intro n a x; simp [sourceRGIntegratedKernel, JetKernel.zero]
  | succ j ih =>
    have h := sourceRGGaussianStep_referenceInversion_of_odd D j g (hg j) _ (hin j ih)
    intro n a x
    simp only [sourceRGIntegratedKernel, JetKernel.normalize, h n a x]
    ring

private theorem referenceShell_odd (D : AdaptedInfraredCutoffData) (upper : (ℝ × ℝ) → ℝ)
    (hupper : ∀ q, upper (-q) = upper q) (z Z : ℕ → ℝ)
    (j : ℕ) (w : Fin 2) (q : ℝ × ℝ) :
    criticalCausalShells D (criticalMatchingShell D upper true) z Z true j w (-q) =
      -criticalCausalShells D (criticalMatchingShell D upper true) z Z true j w q := by
  have hlin : linearDispersion D.shell w (-q) = -linearDispersion D.shell w q :=
    (D.shell.differential w).map_neg q
  cases j with
  | zero =>
    simp only [criticalCausalShells, criticalMatchingShell, hupper,
      adaptedInfraredCutoff_even, hlin, ite_true, div_neg]
  | succ j =>
    simp only [criticalCausalShells, criticalAbsorbedShell, jetWickAdaptedRunningMultiplier,
      adaptedInfraredShellCutoff, adaptedInfraredCutoff_even, hlin, ite_true, mul_neg, div_neg]

/-- The reference mass vanishes on every shell of the actual
prescribed-quartic recursion. The physical matching cutoff is the
even outer adapted cutoff. The identity holds before the slope
absorption and does not require a comparison with the sampled recursion
(the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]; §5.4.1 [`sec:infrared-scales`]). -/
theorem criticalReferenceOutputAction_mass_eq_zero
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℝ) (j : ℕ) (w : Fin 2) :
    let Dh := criticalHalfCutoff D
    (criticalReferenceOutputAction Dh (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) true)
      l z j).localPart.nu w = 0 := by
  intro Dh
  let upper := adaptedInfraredCutoff D 0
  let g := criticalCausalShells Dh (criticalMatchingShell Dh upper true) z
    (criticalCumulativeNormalization z) true
  let H := criticalPureReferenceHistory l z
  have hg := referenceShell_odd Dh upper (adaptedInfraredCutoff_even D 0) z
    (criticalCumulativeNormalization z)
  have hloc (k : ℕ) (v : Fin 2) : (H.localCoefficients k).nu v = 0 := rfl
  have h := sourceRGGaussianStep_referenceInversion_of_odd Dh j g (hg j) _
    (referenceInput_inversion Dh g H hloc hg j)
  exact h.localReadout_nu (div_pos Dh.shell.dStar.property (by positivity)) w

/-! ## Statement

The reference output is the same unrescaled signed recursion used in
causal normalization (§5.4.1 [`sec:infrared-scales`]). The shell and flavour are
arbitrary. The input consists of quartic and scalar histories on the
given adapted reference chart. Evenness of the matching cutoff and
oddness of every normalized reference covariance supply the symmetry.
The conclusion is the vanishing constant quadratic jet invoked in the proof of Proposition 5.21 [`prop:conditional-beta-comparison`], in the original local readout of the output action.
-/

end TiltedIsing.Impl.RG
