-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowCausalBeta
public import TiltedIsing.Impl.RG.CriticalFlowBallAdmissibility
import TiltedIsing.Impl.RG.JetKernelCanonicalLocal
import Mathlib.Tactic

/-! # The one-endpoint cancellation and the scalar normalization

See the proof of Lemma 5.22 [`lem:reference-history-derivatives`]; the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]. A contracted local endpoint cannot
supply a linear momentum jet. The readout divides by the fixed
nonzero linear dispersion in the first coordinate.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- An on-site zero-jet quadratic kernel has a constant two-leg symbol,
so its slope readout vanishes even before summing contraction data. -/
theorem JetKernel.IsOnsite.slope_eq_zero_of_zeroJets
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} (hsite : K.IsOnsite)
    (hsupp : ∀ a x, K.value 2 a x ≠ 0 → jetWordOrder a = 0)
    (s : ℝ) (w a : Fin 2) : (K.localReadout s).slope w a = 0 := by
  have hsym (q : Fin 2 → ℝ × ℝ) :
      K.symbol 1 (jetQuadraticLabels w) q =
        ∑ m : Fin 2 → JetMultiIndex, K.value 2 (fun i => (jetQuadraticLabels w i, m i)) (fun _ => 0) := by
    rw [hsite.symbol_eq]
    apply Finset.sum_congr rfl
    intro m _
    by_cases h : K.value 2 (fun i => (jetQuadraticLabels w i, m i)) (fun _ => 0) = 0
    · rw [h, zero_mul]
    · have horder := hsupp _ _ h
      have hm (i : Fin 2) : m i = JetMultiIndex.zero := by
        have hi : (m i).order ≤ jetWordOrder (fun i => (jetQuadraticLabels w i, m i)) :=
          Finset.single_le_sum (f := fun k : Fin 2 => (m k).order)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        rw [horder] at hi
        apply Subtype.ext
        funext b
        have hb : (m i).val b ≤ (m i).order :=
          Finset.single_le_sum (f := (m i).val)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
        exact Nat.eq_zero_of_le_zero (hb.trans hi)
      simp [jetWordMultiplier, hm]
  change deriv (fun t : ℝ => K.symbol 1 (jetQuadraticLabels w) (fun _ => t • jetMomentumBasis a)) 0 = 0
  simp only [hsym, deriv_const]

/-- The contracted single-input part, datum by datum in arbitrary field
units, has no scalar kinetic readout. -/
theorem criticalReferenceScalarReadout_oneEndpoint_eq_zero
    (D : AdaptedInfraredCutoffData) (g : JetKernelOneStepPairingData D.shell.p)
    (t : JetKernelOneStepCanonicalSelfIndex) (s : ℝ) (l : JetLocalCoefficients)
    (ζ : ℂ) (j : ℕ) :
    criticalReferenceScalarReadout D j
      ((JetKernel.oneStepCanonicalSelf g t (JetKernel.localize D.shell.p s l)).normalize ζ) = 0 := by
  let K := JetKernel.oneStepCanonicalSelf g t (JetKernel.localize D.shell.p s l)
  obtain ⟨hsite, hsupport⟩ := jetCanonicalSelf_local_support g t s l
  have hN : (K.normalize ζ).IsOnsite := by
    intro n a x hx
    change ζ⁻¹ ^ (n / 2) * K.value n a x = 0
    rw [hsite n a x hx, mul_zero]
  have hsupp a x (h : (K.normalize ζ).value 2 a x ≠ 0) : jetWordOrder a = 0 := by
    apply (hsupport 2 a x ?_).2
    exact (mul_ne_zero_iff.mp h).2
  change (((K.normalize ζ).localReadout (infraredScale D.shell (j + 1))).slope 0 0 /
    linearDispersion D.shell 0 (jetMomentumBasis 0)).re = 0
  rw [hN.slope_eq_zero_of_zeroJets hsupp]
  simp

/-- The scalar readout is bounded by the plus-flavor first jet divided
by the norm of the corresponding linearization vector. -/
theorem criticalReferenceScalarReadout_abs_le
    (D : AdaptedInfraredCutoffData) (j : ℕ) (K : JetKernel D.shell.p) :
    |criticalReferenceScalarReadout D j K| ≤
      ‖(K.localReadout (infraredScale D.shell (j + 1))).slope 0 0‖ /
        ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ := by
  unfold criticalReferenceScalarReadout
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_div])

/-- A bound on the scalar read from the actual unrescaled reference
actions transports directly to the physical ratios. -/
theorem sourceCriticalNormalization_ratio_of_scalarReadout_bound
    (D : AdaptedInfraredCutoffData) (initial : Fin 2 → (ℝ × ℝ) → ℂ)
    (quartics : CriticalQuarticHistory) {b : ℝ} (hb : b < 1)
    (h : let R := sourceCriticalNormalization D initial quartics
      ∀ j, |criticalReferenceScalarReadout D j
        (criticalReferenceUnrescaled D initial quartics R.z j)| ≤ b) :
    let R := sourceCriticalNormalization D initial quartics
    (∀ j, 0 < R.Z j) ∧ (∀ j, R.Z (j + 1) / R.Z j - 1 = R.z (j + 1)) ∧
      ∀ j, |R.Z (j + 1) / R.Z j - 1| ≤ b := by
  let R := sourceCriticalNormalization D initial quartics
  apply criticalReferenceNormalization_ratio_of_jet_bound R hb
  intro j
  have hprefix (u : ℕ → ℝ) (k : ℕ) (hk : k ≤ j) :
      criticalExtendPrefix (fun i : Fin (j + 1) => u i.val) k = u k := by
    simp only [criticalExtendPrefix, dite_eq_left (Nat.lt_succ_of_le hk)]
  rw [(R.step j).1]
  change |criticalReferenceScalarReadout D j
    (criticalReferenceUnrescaled D initial
      (criticalExtendPrefix (fun i : Fin (j + 1) => quartics i.val))
      (criticalExtendPrefix (fun i : Fin (j + 1) => R.z i.val)) j)| ≤ b
  rw [criticalReferenceUnrescaled_congr_prefix D initial j (hprefix quartics) (hprefix R.z)]
  exact h j

end TiltedIsing.Impl.RG
