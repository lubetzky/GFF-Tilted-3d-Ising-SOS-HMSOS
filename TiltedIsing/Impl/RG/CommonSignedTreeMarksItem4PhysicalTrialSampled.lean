-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsReferenceObservation
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalCausalDirection
public import TiltedIsing.Impl.RG.JetKernelReadoutChart
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalReferenceCausal
public import TiltedIsing.Impl.RG.CoefficientRgSampledRecursion
import TiltedIsing.Impl.RG.CriticalFlowCanonicalNormalization
import Mathlib.Tactic

/-! # Trial Taylor histories in the prescribed recursion -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

noncomputable section

/-- The trial residual mass and slope in the sampled engineering units. -/
abbrev Item4TrialQuadratic := (Fin 2 → ℂ) × (Fin 2 → Fin 2 → ℂ)

/-- Store the positive-shell residual quadratic in the old fields. The
endpoint supplies the entire shell-zero input, and its quartic is also
recorded in the history for the beta subtraction. -/
def item4TrialTaylorHistory (q : ℕ → Item4TrialQuadratic) (l z : ℕ → ℂ) :
    ℕ → JetFlowLocalVector × ℂ
  | 0 => ((0, 0, l 0), 0)
  | k + 1 => ((fun w => (1 + z (k + 1)) * (q (k + 1)).1 w,
      fun w a => (1 + z (k + 1)) * (q (k + 1)).2 w a, l (k + 1)), z (k + 1))

/-- The trial locals for the sampled recursion are already in the
fields of their own shell. The outgoing factor acts on the raw output. -/
def item4TrialSampledHistory (q : ℕ → Item4TrialQuadratic) (l z : ℕ → ℂ) :
    JetKernelPrescribedHistory :=
  ⟨fun k => ⟨(q k).1, (q k).2, l k⟩, fun k => 1 + z (k + 1)⟩

/-- The supplied endpoint has the entire trial local polynomial at
shell zero and the trim of the fixed initial kernel. -/
def item4TrialTaylorEndpoint (A : AdaptedInfraredCutoffData) (V₀ : JetKernel A.shell.p)
    (q₀ : Item4TrialQuadratic) (t : ℂ) : JetKernel A.shell.p :=
  let D := physicalNativeShellChart A
  (JetKernel.localize D.shell.p (infraredScale D.shell 0) ⟨q₀.1, q₀.2, t⟩).add
    (@JetKernel.trim (jetF54SamplingKernel D) _ V₀ D.shell 0)

/-- Raw prescribed sampled contraction in the fields of shell j. -/
def item4TrialSampledRaw (A : AdaptedInfraredCutoffData) (V₀ : JetKernel A.shell.p)
    (q : ℕ → Item4TrialQuadratic) (l z : ℕ → ℂ) (j : ℕ) : JetKernel A.shell.p :=
  let D := physicalNativeShellChart A
  let g := criticalComplexShells D z false
  sourceRGGaussianStep D g j
    (sourceRGSampledSourceFreeInput D g (item4TrialSampledHistory q l z) V₀ j)

/-- Identify the trial readout with the existing complex forcing
recursion. Its mass coordinate is twice the sampled dimensionless
mass; the slope and quartic use the same units. -/
theorem item4TrialSampledRaw_eq_complexUnrescaled (A : AdaptedInfraredCutoffData)
    (V₀ : JetKernel A.shell.p) (q : ℕ → Item4TrialQuadratic) (l z : ℕ → ℂ) (j : ℕ) :
    item4TrialSampledRaw A V₀ q l z j =
      criticalComplexCanonicalUnrescaled (physicalNativeShellChart A)
        ⟨fun k => (fun w => 2 * (q k).1 w, (q k).2), l⟩ V₀ z false j := by
  let D := physicalNativeShellChart A
  let g := criticalComplexShells D z false
  let P := item4TrialSampledHistory q l z
  let H : JetKernelPrescribedHistory :=
    ⟨fun k => ⟨fun w => (2 * (q k).1 w) / 2, (q k).2, l k⟩,
      fun k => if k < j then 1 + z (k + 1) else 1⟩
  letI sampler : JetSamplingKernel := jetF54SamplingKernel D
  have hLocal (k : ℕ) : P.localCoefficients k = H.localCoefficients k := by
    simp only [P, H, item4TrialSampledHistory, mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ≠ 0)]
  have hDiv (k : ℕ) (hk : k < j) : P.normalization k = H.normalization k := by
    simp only [P, H, item4TrialSampledHistory, ite_eq_left hk]
  let a k := sourceRGShellPairing D (g k)
  have h := canonicalIrrelevantFlow_congr_prefix D.shell V₀ (g := a) (g' := a)
    (H := P) (H' := H) j (fun _ _ => rfl) (fun k _ => hLocal k) hDiv
  change (jetKernelCanonicalIntegration a).integration j
      ((jetKernelCanonicalIntegration a).flowInput D.shell P V₀ j) =
    (jetKernelCanonicalIntegration a).integration j
      ((jetKernelCanonicalIntegration a).flowInput D.shell H V₀ j)
  unfold JetKernelIntegration.flowInput
  rw [hLocal]
  exact congrArg (fun R => (jetKernelCanonicalIntegration a).integration j
    ((JetKernel.localize D.shell.p (infraredScale D.shell j) (H.localCoefficients j)).add R)) h

private theorem item4Trial_prescribedShell_eq (A : AdaptedInfraredCutoffData)
    (q : ℕ → Item4TrialQuadratic) (l z : ℕ → ℂ) (h₀ : z 0 = 0) (j : ℕ) :
    (physicalKernelChart A false).mult j (fun i => item4TrialTaylorHistory q l z i.val) =
      criticalComplexShells (physicalNativeShellChart A) z false j := by
  let u : Hist j := fun i => item4TrialTaylorHistory q l z i.val
  have hz (k : ℕ) (hk : k ≤ j) : physicalShellRatio u k = z k := by
    cases k with
    | zero => simpa only [u, physicalShellRatio, dite_eq_left hk, item4TrialTaylorHistory] using h₀.symm
    | succ k => simp only [u, physicalShellRatio, dite_eq_left hk, item4TrialTaylorHistory]
  have hZ (k : ℕ) (hk : k ≤ j) :
      criticalComplexCumulativeNormalization (physicalShellRatio u) k =
        criticalComplexCumulativeNormalization z k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [criticalComplexCumulativeNormalization, hz (k + 1) hk, ih (by omega)]
  change criticalComplexShells _ (physicalShellRatio u) false j = _
  funext w p
  unfold criticalComplexShells
  rw [hz j le_rfl, hZ (j - 1) (Nat.sub_le _ _)]

private theorem item4Trial_prepared_succ (A : AdaptedInfraredCutoffData)
    (q : ℕ → Item4TrialQuadratic) (l z : ℕ → ℂ) (j : ℕ) (B : JetKernel A.shell.p)
    (hζ : 1 + z (j + 1) ≠ 0) :
    let D := physicalKernelChart A false
    let h : Hist (j + 1) := fun i => item4TrialTaylorHistory q l z i.val
    D.input h (D.next h B) =
      (JetKernel.localize D.p (infraredScale D.shell (j + 1))
        ((item4TrialSampledHistory q l z).localCoefficients (j + 1))).add
      ((D.rem (j + 1) B).normalize (1 + z (j + 1))) := by
  intro D h
  let ζ := 1 + z (j + 1)
  let R := D.rem (j + 1) B
  have hLast : h (Fin.last (j + 1)) =
      ((fun w => ζ * (q (j + 1)).1 w, fun w a => ζ * (q (j + 1)).2 w a, l (j + 1)), z (j + 1)) := rfl
  have hCancel : ζ⁻¹ * ζ = 1 := inv_mul_cancel₀ hζ
  let localOld : JetLocalCoefficients :=
    ⟨fun w => ζ * (q (j + 1)).1 w, fun w a => ζ * (q (j + 1)).2 w a, 0⟩
  have hPrep : D.input h (D.next h B) =
      (((JetKernel.localize D.p (infraredScale D.shell (j + 1)) localOld).add R).normalize ζ).add
        (jetLocalQuartic D.p (l (j + 1))) := by
    apply JetKernel.ext_value
    funext n a x
    simp only [KernelChart.input, KernelChart.next, KernelChart.oldLocal, KernelChart.z,
      hLast, KernelChart.embed, show D.loc = Loc.taylor from rfl, Nat.succ_ne_zero, ite_false,
      localOld, R, ζ, JetKernel.add, JetKernel.smul, JetKernel.normalize]
    ring
  rw [hPrep]
  apply JetKernel.ext_value
  funext n a x
  simp only [localOld, R, ← show ζ = 1 + z (j + 1) from rfl,
    item4TrialSampledHistory, JetKernel.add, JetKernel.normalize]
  by_cases h2 : n = 2
  · subst n
    have hq (w : Fin 2) (m : JetMultiIndex) (d c : ℂ) :
        ζ⁻¹ * (jetLocalQuadratic D.p w m (d * (ζ * c))).value 2 a x =
          (jetLocalQuadratic D.p w m (d * c)).value 2 a x := by
      simp only [jetLocalQuadratic, JetKernel.onsite_value]
      split_ifs
      · calc
          _ = (ζ⁻¹ * ζ) * (d * c * jetWordDelta _ _) := by ring
          _ = _ := by rw [hCancel, one_mul]
      · rw [mul_zero]
    simp only [show 2 / 2 = (1 : ℕ) by decide, pow_one, JetKernel.localize, JetKernel.add,
      JetKernel.finSum, jetLocalQuartic, JetKernel.onsite, show ¬ (2 : ℕ) = 4 by decide,
      dite_false, add_zero, mul_add, Finset.mul_sum, hq]
  · have hq (w : Fin 2) (m : JetMultiIndex) (c : ℂ) :
        (jetLocalQuadratic D.p w m c).value n a x = 0 := by
      simp [jetLocalQuadratic, JetKernel.onsite, h2]
    have h4 : (jetLocalQuartic D.p 0).value n a x = 0 := by
      simp [jetLocalQuartic, JetKernel.onsite]
    simp only [JetKernel.localize, JetKernel.add, JetKernel.finSum, hq, h4,
      Finset.sum_const_zero, zero_add, add_zero]
    ring

/-- The Taylor chart on independent trial locals and supplied ratios
computes the prescribed sampled recursion as a full kernel. The first
input is the prepared endpoint and each successor uses a single field
division. Taking the causal reference ratios gives the trial evaluation. -/
theorem item4TrialTaylor_raw_eq_sampled (A : AdaptedInfraredCutoffData)
    (V₀ : JetKernel A.shell.p) (q : ℕ → Item4TrialQuadratic) (l z : ℕ → ℂ)
    (h₀ : z 0 = 0) (hζ : ∀ k, 1 + z (k + 1) ≠ 0) (J : ℕ) :
    let D := physicalKernelChart A false
    let E := item4TrialTaylorEndpoint A V₀ (q 0) (l 0)
    let h := item4TrialTaylorHistory q l z
    let x := item4PhysicalHistoryFromPrefix J (fun i => h i.val)
    let g := item4PhysicalHistory x
    D.step (j := J) (fun i => g i.val) (D.prescribed E g J) =
      item4TrialSampledRaw A V₀ q l z J := by
  intro D E h x g
  let F := physicalNativeShellChart A
  let G := criticalComplexShells F z false
  let H := item4TrialSampledHistory q l z
  let U : JetKernel F.shell.p := V₀
  let K := sourceRGSampledSourceFreeInput F G H U
  let B (j : ℕ) := D.step (j := j) (fun i => h i.val) (D.prescribed E h j)
  have hStep (j : ℕ) :
      B j = sourceRGGaussianStep F G j (D.input (j := j) (fun i => h i.val) (D.prescribed E h j)) := by
    unfold B KernelChart.step sourceRGGaussianStep sourceRGIntegration
    apply canonicalIntegration_congr_step
    change D.pair (fun i : Fin (j + 1) => h i.val) = sourceRGShellPairing F (G j)
    unfold KernelChart.pair sourceRGShellPairing
    rw [item4Trial_prescribedShell_eq A q l z h₀ j]
    rfl
  have hRec (j : ℕ) : B j = item4TrialSampledRaw A V₀ q l z j := by
    induction j with
    | zero =>
      rw [hStep]
      change sourceRGGaussianStep F G 0 (D.input (fun _ : Fin 1 => ((0, 0, l 0), 0)) E) = _
      rw [physicalT2_firstInput A E (0, 0, l 0)]
      rfl
    | succ j ih =>
      rw [hStep]
      change sourceRGGaussianStep F G (j + 1) (D.input (j := j + 1) (fun i => h i.val)
        (D.next (j := j) (fun i => h i.val) (B j))) = sourceRGGaussianStep F G (j + 1) (K (j + 1))
      congr 1
      rw [item4Trial_prepared_succ A q l z j _ (hζ j), ih]
      letI sampler : JetSamplingKernel := jetF54SamplingKernel F
      change (JetKernel.localize F.shell.p (infraredScale F.shell (j + 1))
        (H.localCoefficients (j + 1))).add
        (((sourceRGGaussianStep F G j (K j)).trim F.shell (j + 1)).normalize (H.normalization j)) =
        sourceRGSampledSourceFreeInput F G H U (j + 1)
      rw [sourceRGSampledSourceFreeInput_eq_add_trim, coefficientRgSampledIntegratedKernel_succ,
        physicalT2_trim_normalize]
  have hReduced : D.step (j := J) (fun i => g i.val) (D.prescribed E g J) = B J := by
    have hBase (i : ℕ) : g i = if hi : i < J + 1 then h i else 0 := by
      cases i with
      | zero => rfl
      | succ i =>
        by_cases hi : i < J
        · have hs : i + 1 < J + 1 := by omega
          rw [dite_eq_left hs]
          let k : Fin J := ⟨i, hi⟩
          change item4PhysicalHistory (item4PhysicalHistoryFromPrefix J (fun i => h i.val))
            (k.val + 1) = h k.succ.val
          exact item4PhysicalHistoryFromPrefix_apply_pos (fun i => h i.val) k
        · have hs : ¬i + 1 < J + 1 := by omega
          simp only [g, item4PhysicalHistory, Item4Coordinates.history, dite_eq_right hi,
            dite_eq_right hs]
    have hh (k : ℕ) (hk : k ≤ J) :
        (fun i : Fin (k + 1) => g i.val) = fun i => h i.val := by
      funext i
      rw [hBase, dite_eq_left (by omega)]
    have hP (k : ℕ) (hk : k ≤ J) : D.prescribed E g k = D.prescribed E h k := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [KernelChart.prescribed, KernelChart.prescribed, hh (k + 1) hk,
          hh k (by omega), ih (by omega)]
    unfold B
    rw [hh J le_rfl, hP J le_rfl]
  exact hReduced.trans (hRec J)

end
end TiltedIsing.Impl.RG.Packet3
