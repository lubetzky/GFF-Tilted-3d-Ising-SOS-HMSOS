-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowMatchingShell
import Mathlib.Tactic

/-! # Outer-chart transport for the recursion

The physical domain of an input is the support of the upper cutoff of
the shell being integrated. The relevant jet changes units when the
iteration is written in this outer chart.
-/

public section
namespace TiltedIsing.Impl.RG

/-- The fixed physical slope and quartic retain their units. The same
constant quadratic term is measured in a scale twice as large. -/
@[expose] noncomputable def criticalOuterHistory (H : JetKernelPrescribedHistory) : JetKernelPrescribedHistory :=
  ⟨fun j => { H.localCoefficients j with nu := fun w => (H.localCoefficients j).nu w / 2 },
    H.normalization⟩

/-- Changing units in the local history leaves its physical kernel unchanged. -/
theorem criticalOuterHistory_localize
    (D : AdaptedInfraredCutoffData) (H : JetKernelPrescribedHistory) (j : ℕ) :
    JetKernel.localize D.shell.p (infraredScale D.shell j) ((criticalOuterHistory H).localCoefficients j) =
      JetKernel.localize D.shell.p (infraredScale (criticalHalfCutoff D).shell j) (H.localCoefficients j) := by
  rw [criticalHalfCutoff_scale, infraredScale_succ]
  unfold JetKernel.localize
  simp only [criticalOuterHistory, Complex.ofReal_div, Complex.ofReal_ofNat]
  have hm (w : Fin 2) : (infraredScale D.shell j : ℂ) * ((H.localCoefficients j).nu w / 2) =
      (infraredScale D.shell j : ℂ) / 2 * (H.localCoefficients j).nu w := by ring
  simp only [hm]

/-- Taylor subtraction is independent of the positive engineering scale
used to encode the constant quadratic jet. -/
theorem sourceRGRemainder_eq_of_scales
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    sourceRGRemainder s K = sourceRGRemainder t K := by
  unfold sourceRGRemainder JetKernel.localize
  simp only [JetKernel.localReadout]
  have hS : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hT : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hm (u b : ℂ) (hu : u ≠ 0) : u * (b / u) = b := by field_simp
  simp only [hm _ _ hS, hm _ _ hT]

set_option backward.isDefEq.respectTransparency false in
/-- The recursion in the chart used by the shell estimates and the 
recursion with its output engineering units give identical kernels. -/
theorem criticalCausalIntegratedKernel_eq_outer
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) (j : ℕ) :
    sourceRGIntegratedKernel D g (criticalOuterHistory H) V j =
      sourceRGIntegratedKernel (criticalHalfCutoff D) g H V j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [sourceRGIntegratedKernel, criticalOuterHistory]
    change (sourceRGGaussianStep D g j
      ((JetKernel.localize D.shell.p (infraredScale D.shell j)
        ((criticalOuterHistory H).localCoefficients j)).add
          (sourceRGRemainder (infraredScale D.shell j)
            (sourceRGIntegratedKernel D g (criticalOuterHistory H) V j)))).normalize (H.normalization j) = _
    rw [criticalOuterHistory_localize, ih]
    have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
    have ht : 0 < infraredScale (criticalHalfCutoff D).shell j :=
      div_pos (criticalHalfCutoff D).shell.dStar.property (by positivity)
    have he := sourceRGRemainder_eq_of_scales
      (sourceRGIntegratedKernel (criticalHalfCutoff D) g H V j) hs.ne' ht.ne'
    exact congrArg (fun K => (sourceRGGaussianStep D g j
      ((JetKernel.localize D.shell.p (infraredScale (criticalHalfCutoff D).shell j)
        (H.localCoefficients j)).add K)).normalize (H.normalization j)) he

/-- The reference and full shell at integration step j are the outer-chart
shells with index j. This also accounts for the otherwise exceptional
initial shell. -/
theorem criticalCausalShells_eq_outer
    (D : AdaptedInfraredCutoffData) (z Z : ℕ → ℝ) (hz : z 0 = 0)
    (hZ : Z 0 = 1) (reference : Bool) (j : ℕ) :
    criticalCausalShells (criticalHalfCutoff D)
      (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) reference)
      z Z reference j =
        fun w => jetWickAdaptedRunningMultiplier D j w
          (fun q => 1 + (z j : ℂ) * (adaptedInfraredCutoff D j q : ℂ))
          (Z (j - 1)) (1 + (z j : ℂ)) reference := by
  funext w q
  cases j with
  | zero =>
    rw [criticalCausalShells, criticalMatchingShell_halfCutoff]
    cases reference <;> simp [jetWickAdaptedRunningMultiplier, hz, hZ]
  | succ j =>
    rw [criticalCausalShells, criticalAbsorbedShell_halfCutoff]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- The unrescaled pure-reference output can be read in the outer
chart, where the input engineering scale is the support scale of the
integrated shell. No normalization factor has yet been applied. -/
theorem criticalReferenceUnrescaled_eq_outer
    (D : AdaptedInfraredCutoffData) (quartics z : ℕ → ℝ) (j : ℕ) :
    let d := criticalHalfCutoff D
    let initial := criticalMatchingShell d (adaptedInfraredCutoff D 0) true
    let g := criticalCausalShells d initial z (criticalCumulativeNormalization z) true
    let A := criticalOuterHistory (criticalPureReferenceHistory quartics z)
    let s := infraredScale D.shell j
    criticalReferenceUnrescaled d initial quartics z j =
      sourceRGGaussianStep D g j
        ((JetKernel.localize D.shell.p s (A.localCoefficients j)).add
          (sourceRGRemainder s (sourceRGIntegratedKernel D g A (JetKernel.zero D.shell.p) j))) := by
  dsimp only
  let H := criticalPureReferenceHistory quartics z
  let d := criticalHalfCutoff D
  let initial := criticalMatchingShell d (adaptedInfraredCutoff D 0) true
  let g := criticalCausalShells d initial z (criticalCumulativeNormalization z) true
  let I := sourceRGIntegratedKernel d g H (JetKernel.zero D.shell.p) j
  have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
  have ht : 0 < infraredScale d.shell j := div_pos d.shell.dStar.property (by positivity)
  have he : sourceRGRemainder (infraredScale d.shell j) I =
      sourceRGRemainder (infraredScale D.shell j) I :=
    sourceRGRemainder_eq_of_scales I ht.ne' hs.ne'
  change sourceRGGaussianStep D g j
      ((JetKernel.localize D.shell.p (infraredScale d.shell j) (H.localCoefficients j)).add
        (sourceRGRemainder (infraredScale d.shell j) I)) = _
  rw [criticalOuterHistory_localize, criticalCausalIntegratedKernel_eq_outer]
  exact congrArg (fun K => sourceRGGaussianStep D g j
    ((JetKernel.localize D.shell.p (infraredScale d.shell j) (H.localCoefficients j)).add K)) he

end TiltedIsing.Impl.RG
