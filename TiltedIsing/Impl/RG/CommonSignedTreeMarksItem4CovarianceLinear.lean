-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4OrdinaryReserve

import TiltedIsing.Impl.RG.JetKernelTrimScalar
import Mathlib.Tactic

/-! # Linearity of an addressed covariance birth in its amplitude -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open MeasureTheory
open scoped BigOperators

private theorem wickPrimitiveMarkValue_smul_direction {l k : ℕ}
    (L dL : Fin l → ℂ) (C dC : Matrix (Fin k) (Fin k) ℂ) (c : ℂ)
    (o : WickPrimitiveMark l k) :
    wickPrimitiveMarkValue L (fun i => c * dL i) C (fun i j => c * dC i j) o =
      c * wickPrimitiveMarkValue L dL C dC o := by
  rcases o with i | ⟨i, j⟩
  · simp only [wickPrimitiveMarkValue]
    ring
  · cases k with
    | zero => exact i.elim0
    | succ k =>
      simp only [wickPrimitiveMarkValue, jetGramEntryMark]
      ring

private theorem wickHistoryMarkedOccurrence_smul_direction {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (C dC : Matrix (Fin q) (Fin q) ℂ) (c : ℂ)
    (o : WickPrimitiveMark h.1.val.toList.length (q - h.1.val.toList.length)) :
    wickHistoryMarkedOccurrence d h C (fun i j => c * dC i j) o =
      c * wickHistoryMarkedOccurrence d h C dC o := by
  have he (t : h.1.val → ℝ) : wickHistoryMarkIntegrand d h C (fun i j => c * dC i j) t o =
      c * wickHistoryMarkIntegrand d h C dC t o := by
    unfold wickHistoryMarkIntegrand
    have hm : wickResidualMatrix h.1.val d.blackVertex d.whiteVertex (fun i j => c * dC i j) t h.2.val =
        fun i j => c * wickResidualMatrix h.1.val d.blackVertex d.whiteVertex dC t h.2.val i j := by
      funext i j
      simp only [wickResidualMatrix]
      ring
    rw [hm, wickPrimitiveMarkValue_smul_direction]
  unfold wickHistoryMarkedOccurrence
  simp_rw [he]
  rw [integral_const_mul]
  ring

private theorem wickSineMarkedCompleteCoefficient_smul_direction
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (g dg : JetKernelOneStepPairingData p) (s : ℝ) (c : ℂ)
    (o : WickPrimitiveMark h.1.val.toList.length (q - h.1.val.toList.length))
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (α : Fin (q + q + (n + 1)) → JetLeg)
    (x : RGAnchoredPositionTuple n) :
    wickSineMarkedCompleteCoefficient d h g (rescalePairing dg c) s o mask K α x =
      c * wickSineMarkedCompleteCoefficient d h g dg s o mask K α x := by
  have hc (l m : JetLeg × Pt) :
      jetKernelOneStepJetPairing s (rescalePairing dg c).value l m =
        c * jetKernelOneStepJetPairing s dg.value l m := by
    simp only [jetKernelOneStepJetPairing, rescalePairing]
    ring
  have hrow z : wickSineMarkedCompleteRow d h g (rescalePairing dg c) s o mask K z =
      c * wickSineMarkedCompleteRow d h g dg s o mask K z := by
    let C (G : JetKernelOneStepPairingData p) : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      jetKernelOneStepJetPairing s G.value (z (Fin.castAdd (n + 1) (Fin.castAdd q i)))
        (z (Fin.castAdd (n + 1) (Fin.natAdd q j)))
    have he : C (rescalePairing dg c) = fun i j => c * C dg i j :=
      funext fun i => funext fun j => hc _ _
    let B := jetKernelOneStepInputProduct d (jetKernelOneStepMaskedInput d mask
      (fun i => (K i).rescaleJets s)) z
    change B * wickHistoryMarkedOccurrence d h (C g) (C (rescalePairing dg c)) o =
      c * (B * wickHistoryMarkedOccurrence d h (C g) (C dg) o)
    rw [he, wickHistoryMarkedOccurrence_smul_direction]
    ring
  unfold wickSineMarkedCompleteCoefficient
  rw [← tsum_mul_left]
  apply tsum_congr
  intro u
  dsimp only
  rw [hrow]
  split_ifs <;> simp

/-- Scaling the covariance direction scales each individual signed root.
The argument preserves the selected line or ordered cofactor through the
internal displacement sum and the exterior alternation. -/
theorem wickMarkedRoot_smul_direction {p : Fin 2 → ℝ × ℝ} {r q m : ℕ}
    (g dg : JetKernelOneStepPairingData p) (s : ℝ) (ζ c : ℂ)
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + m))
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (i : WickMarkedRootIndex d) :
    wickMarkedRoot g (rescalePairing dg c) s ζ d mask K i =
      (wickMarkedRoot g dg s ζ d mask K i).smul c := by
  cases m with
  | zero =>
    apply JetKernel.ext_value
    funext k a x
    simp [wickMarkedRoot, JetKernel.zero, JetKernel.smul]
  | succ n =>
    have he := wickSineMarkedCompleteCoefficient_smul_direction d i.1 g dg s c i.2.2 mask K i.2.1
    simp only [wickMarkedRoot, wickMarkedCoefficientKernel, ← JetKernel.ofRelative_smul]
    congr 1
    funext k a x
    by_cases hk : k = n
    · subst k
      simp only [dite_true, he]
      by_cases hj : a = i.2.1 ∘ Fin.natAdd (q + q)
      · rw [ite_eq_left hj, ite_eq_left hj]
        ring
      · rw [ite_eq_right hj, ite_eq_right hj, mul_zero]
    · simp [hk]

theorem item4_rescalePairing_cancel {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (ζ : ℂ) (hζ : ζ ≠ 0) :
    rescalePairing (rescalePairing g ζ) ζ⁻¹ = g := by
  have hvalue : (rescalePairing (rescalePairing g ζ) ζ⁻¹).value = g.value := by
    funext l m
    simp only [rescalePairing, ← mul_assoc, inv_mul_cancel₀ hζ, one_mul]
  generalize rescalePairing (rescalePairing g ζ) ζ⁻¹ = q at hvalue ⊢
  cases q
  cases g
  cases hvalue
  rfl

/-- The actual unary covariance seed uses the same old-unit shell
pencil as the ordinary prefix estimate, with the original child address. -/
theorem Item4Pencil.item4_unaryBirth_eq_of_oldUnits {D : KernelChart} {J : ℕ}
    {Q : JetKernelTreeNormParameters} (P : Item4Pencil D) (x v : Item4EndpointCoordinates D.p Q J)
    (k : ℕ) (i : Item4SeedIx D.loc (k + 1) .unary) :
    let a := x.pencil P.activity P.relativeActivity P.ratio
    let d := v.pencil P.activity P.relativeActivity P.ratio
    let u := P.history + a.history
    let g := D.item4Pair P.history u P.covarianceDirection a.1.covariance
    let gOld := (P.basePair (k + 1)).perturb (P.covarianceDirection (k + 1)) (a.1.covariance (k + 1))
    let H : Hist (k + 1) := fun l => u l.val
    let ζ := 1 + KernelChart.z H
    let R := (D.item4AddressedOut (P.V.add (x.endpoint.smul (P.activity : ℂ))) u g k).map (D.rem (k + 1))
    ζ ≠ 0 →
    (P.seed x v (k + 1) .unary).term i =
      wickFreshSelfRoot gOld (rescalePairing (P.covarianceDirection (k + 1)) (d.1.covariance (k + 1)))
        (infraredScale D.shell (k + 1)) ζ (D.sineFreshSelfInput H R).term i := by
  intro a d u g gOld H ζ R hζ
  have hg : g (k + 1) = rescalePairing gOld ζ := rfl
  change wickFreshSelfRoot (rescalePairing (g (k + 1)) ζ⁻¹) _ _ ζ
    (D.sineFreshSelfInput H R).term i = _
  rw [hg, item4_rescalePairing_cancel gOld ζ hζ]

end TiltedIsing.Impl.RG.Packet3
