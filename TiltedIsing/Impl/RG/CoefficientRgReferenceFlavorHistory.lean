-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorSupport
public import TiltedIsing.Impl.RG.CriticalFlowComplexShellInterpolation
import all TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorSupport
import Mathlib.Tactic

/-! # Flavor support after Taylor subtraction and through all prefixes -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The trim only changes spatial positions and derivative
labels in a given ordered word. Restoring the anchor and alternating
retains the charge prohibition (§5.4.1 [`sec:infrared-scales`]). -/
theorem JetKernel.ReferenceFlavorNeutral.trim [JetSamplingKernel]
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} (hK : K.ReferenceFlavorNeutral)
    (D : InfraredShellData) (k : ℕ) :
    (K.trim D k).ReferenceFlavorNeutral := by
  have hq (a : Fin 2 → JetLeg) (y : ℤ × ℤ) (h : (∑ i, referenceFlavorCharge (a i).1) ≠ 0) :
      K.quadraticTrimCoefficient D k a y = 0 := by
    have hz (b : Fin 2 → JetMultiIndex) (z : ℤ × ℤ) :=
      hK 2 (fun i => ((a i).1, b i)) ![0, z] h
    simp [JetKernel.quadraticTrimCoefficient, hz]
  have h₄ (a : Fin 4 → JetLeg) (x : Fin 4 → ℤ × ℤ)
      (h : (∑ i, referenceFlavorCharge (a i).1) ≠ 0) :
      K.quarticTrimCoefficient D k a x = 0 := by
    have hz (z : RGAnchoredPositionTuple 3) :=
      hK 4 (fun i => ((a i).1, JetMultiIndex.zero)) z.val h
    simp [JetKernel.quarticTrimCoefficient, hz]
  have hr (n : ℕ) (a : Fin (n + 1) → JetLeg) (x : RGAnchoredPositionTuple n)
      (h : (∑ i, referenceFlavorCharge (a i).1) ≠ 0) :
      K.trimRelativeCoefficients D k n a x = 0 := by
    rcases n with _ | _ | _ | _ | n
    · rfl
    · simp [JetKernel.trimRelativeCoefficients, hq a (x.val 1) h]
    · rfl
    · simp [JetKernel.trimRelativeCoefficients, h₄ a x.val h]
    · rfl
  unfold JetKernel.trim
  apply referenceFlavorNeutral_add
  · intro n a x h
    simp [JetKernel.retainIrrelevant, hK n a x h]
  · intro n a x h
    change jetAntisymmetrize (jetRestoreRelative p (K.trimRelativeCoefficients D k)) n a x = 0
    have hz (π : Equiv.Perm (Fin n)) :
        jetRestoreRelative p (K.trimRelativeCoefficients D k) n (a ∘ π) (x ∘ π) = 0 := by
      have hp : (∑ i, referenceFlavorCharge ((a ∘ π) i).1) ≠ 0 := by
        simpa only [Function.comp_apply, Equiv.sum_comp π (fun i => referenceFlavorCharge (a i).1)]
          using h
      cases n with
      | zero => rfl
      | succ n => simp [jetRestoreRelative, hr _ _ _ hp]
    simp [jetAntisymmetrize, hz]

/-- All inputs and unrescaled outputs of the pure reference
recursion have separate flavor balance. This is an algebraic
property of the actual coefficients, with arbitrary complex scalar
and quartic histories (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem coefficientRgComplexReferenceFlavorNeutral
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (j : ℕ) :
    let g := criticalComplexShells D z true
    let _ : JetSamplingKernel := jetF54SamplingKernel D
    let G := sourceRGIntegration D g
    let H := criticalComplexCurvatureHistory l z j
    let I := JetKernel.zero D.shell.p
    (∀ k, (G.flowInput D.shell H I k).ReferenceFlavorNeutral) ∧
      (criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory l) I z true j).ReferenceFlavorNeutral := by
  intro g sampling G H I
  let _ : JetSamplingKernel := sampling
  let L k := JetKernel.localize D.shell.p (infraredScale D.shell k) (H.localCoefficients k)
  have hL (k : ℕ) : (L k).ReferenceFlavorNeutral :=
    JetKernel.localize_referenceFlavorNeutral _ _ _
  have hI (k : ℕ) : (G.irrelevantFlow D.shell H I k).ReferenceFlavorNeutral := by
    induction k with
    | zero =>
      have hz : I.ReferenceFlavorNeutral := fun _ _ _ _ => rfl
      exact hz.trim D.shell 0
    | succ k ih =>
      have hV : (G.flowInput D.shell H I k).ReferenceFlavorNeutral :=
        referenceFlavorNeutral_add (hL k) ih
      have hS := sourceRGGaussianStep_referenceFlavorNeutral D g k hV
      have hU : (G.flowOutput D.shell H I k).ReferenceFlavorNeutral := by
        intro n a x h
        change (H.normalization k)⁻¹ ^ (n / 2) *
          (sourceRGGaussianStep D g k (G.flowInput D.shell H I k)).value n a x = 0
        rw [hS n a x h, mul_zero]
      exact hU.trim D.shell (k + 1)
  have hV (k : ℕ) : (G.flowInput D.shell H I k).ReferenceFlavorNeutral :=
    referenceFlavorNeutral_add (hL k) (hI k)
  exact ⟨hV, sourceRGGaussianStep_referenceFlavorNeutral D g j (hV j)⟩

end TiltedIsing.Impl.RG
