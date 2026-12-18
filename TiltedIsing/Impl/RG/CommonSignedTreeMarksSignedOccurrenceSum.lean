-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPinnedConvergence
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSineCoefficientTrim
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksColorDerivative

import TiltedIsing.Impl.RG.CommonSignedTreeMarksWickJetTransport
import TiltedIsing.Impl.RG.CommonSignedTreeMarksSineOccurrenceMass
import Mathlib.Tactic

/-! # Reindexing the signed derivative by distinguished occurrences -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators

/-- The normalized signed complete coefficient splits into the same
distinguished occurrence rows used in the short-memory estimate. A uniform
Gram unit factors out once per contracted pair. -/
theorem wickCompleteSignedMarks_eq_sum_occurrences
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (g dg : JetKernelOneStepPairingData p) (s cΓ : ℝ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (z : Fin (q + q + (n + 1)) → JetLeg × Pt) :
    jetWickCompleteSignedMarks a
        (jetKernelOneStepUnitPairing s cΓ g.value)
        (jetKernelOneStepUnitPairing s cΓ dg.value)
        (jetKernelOneStepMaskedInput a mask (fun i => ((K i).rescaleJets s).smul 1)) z =
      (((cΓ * s : ℝ) : ℂ)⁻¹) ^ q *
        ∑ h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex,
          ∑ o, wickSineMarkedCompleteRow a h g dg s o mask K z := by
  let Histories := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
  let C : Matrix (Fin q) (Fin q) ℂ := fun i j => jetKernelOneStepJetPairing s g.value
    (z (Fin.castAdd (n + 1) (Fin.castAdd q i))) (z (Fin.castAdd (n + 1) (Fin.natAdd q j)))
  let dC : Matrix (Fin q) (Fin q) ℂ := fun i j => jetKernelOneStepJetPairing s dg.value
    (z (Fin.castAdd (n + 1) (Fin.castAdd q i))) (z (Fin.castAdd (n + 1) (Fin.natAdd q j)))
  let c : ℂ := (((cΓ * s : ℝ) : ℂ)⁻¹)
  let U : Matrix (Fin q) (Fin q) ℂ := fun i j => c * C i j
  let dU : Matrix (Fin q) (Fin q) ℂ := fun i j => c * dC i j
  let F := jetKernelOneStepMaskedInput a mask (fun i => (K i).rescaleJets s)
  let Z := jetKernelOneStepInputProduct a F z
  have hOne (L : JetKernel p) : L.smul 1 = L := by
    apply JetKernel.ext_value
    funext n l y
    exact one_mul _
  have hsplit :
      jetWickCompleteSignedMarks a
          (jetKernelOneStepUnitPairing s cΓ g.value)
          (jetKernelOneStepUnitPairing s cΓ dg.value) F z =
      Z * ∑ h : Histories, wickHistoryMarkedChannel a h U dU := by
    have hU : jetKernelOneStepCovariance (jetKernelOneStepUnitPairing s cΓ g.value)
        (fun i : Fin (q + q) => z (Fin.castAdd (n + 1) i)) = U := by
      ext i j
      rfl
    have hdU : jetKernelOneStepCovariance (jetKernelOneStepUnitPairing s cΓ dg.value)
        (fun i : Fin (q + q) => z (Fin.castAdd (n + 1) i)) = dU := by
      ext i j
      rfl
    dsimp only [jetWickCompleteSignedMarks, wickHistoryMarkedChannel]
    rw [hU, hdU]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    change (Z * a.wickSign) * (_ * _) = Z * ((a.wickSign * _) * _)
    ac_rfl
  have hscale (h : Histories) (o : WickPrimitiveMark h.1.val.toList.length (q - h.1.val.toList.length)) :
      wickHistoryMarkedOccurrence a h U dU o =
        c ^ q * wickHistoryMarkedOccurrence a h C dC o := by
    simpa only [U, dU, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      one_pow] using wickHistoryMarkedOccurrence_scale_slots a h (fun _ => c) (fun _ => 1) C dC o
  simp only [hOne]
  rw [hsplit, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [← wickHistoryMarkedOccurrence_sum_eq_channel a h U dU, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o _
  rw [hscale]
  change Z * (c ^ q * wickHistoryMarkedOccurrence a h C dC o) =
    c ^ q * (Z * wickHistoryMarkedOccurrence a h C dC o)
  ac_rfl

/-- For a fixed retained label and pinned retained positions, the finite
line/cofactor choices commute with the full internal sum. The absolute
convergence is obtained on each original pinned row. -/
theorem wickCompleteSignedMarks_tsum_eq_sum_occurrences
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (g dg : JetKernelOneStepPairingData p) (s cΓ κ b c₁ cΓ₀ c₁' cΓ' : ℝ)
    (S : JetKernelTreeShellControl g κ s c₁ cΓ₀)
    (T : JetKernelTreeShellControl dg κ s c₁' cΓ')
    (hb : 0 < b)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (hK : ∀ i, (K i).FiniteAt κ b s)
    (hdeg : ∀ i, 2 ≤ (a.words i).length)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (hpin : (a.words root).get (pivot root) = Fin.natAdd (q + q) (0 : Fin (n + 1)))
    (α : Fin (n + 1) → JetLeg) (x : RGAnchoredPositionTuple n) :
    let Z := fun u : Fin (q + q) → JetLeg × Pt => jetKernelOneStepOccurrences u α x.val
    (∑' u, jetWickCompleteSignedMarks a
        (jetKernelOneStepUnitPairing s cΓ g.value)
        (jetKernelOneStepUnitPairing s cΓ dg.value)
        (jetKernelOneStepMaskedInput a mask (fun i => ((K i).rescaleJets s).smul 1)) (Z u)) =
      (((cΓ * s : ℝ) : ℂ)⁻¹) ^ q *
        ∑ h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex,
          ∑ o, ∑' u, wickSineMarkedCompleteRow a h g dg s o mask K (Z u) := by
  intro Z
  let U := Fin (q + q) → JetLeg × Pt
  let Histories := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
  let e (u : U) : {z : Fin (q + q + (n + 1)) → JetLeg × Pt //
      (z ((a.words root).get (pivot root))).2 = 0} :=
    ⟨Z u, by
      rw [hpin]
      change (Fin.append u (fun j => (α j, x.val j)) (Fin.natAdd (q + q) (0 : Fin (n + 1)))).2 = 0
      rw [Fin.append_right]
      exact x.property⟩
  have he : Function.Injective e := by
    intro u v huv
    funext i
    have hh := congrArg (fun z => z.val (Fin.castAdd (n + 1) i)) huv
    simpa only [e, Z, jetKernelOneStepOccurrences, Fin.append_left] using hh
  have hsum (h : Histories) (o : WickPrimitiveMark h.1.val.toList.length (q - h.1.val.toList.length)) :
      Summable (fun u : U => wickSineMarkedCompleteRow a h g dg s o mask K (Z u)) := by
    have hh := wickSineMarkedCompleteRow_summable_of_finiteAt a h S T o mask K S.kappa_nonneg
      hb hK hdeg root pivot
    change Summable (fun u : U => wickSineMarkedCompleteRow a h g dg s o mask K (e u).val)
    exact hh.comp_injective (i := e) he
  let A (h : Histories) (o : WickPrimitiveMark h.1.val.toList.length (q - h.1.val.toList.length))
      (u : U) := wickSineMarkedCompleteRow a h g dg s o mask K (Z u)
  calc
    _ = ∑' u : U, (((cΓ * s : ℝ) : ℂ)⁻¹) ^ q * ∑ h : Histories, ∑ o, A h o u :=
      tsum_congr (fun u => wickCompleteSignedMarks_eq_sum_occurrences a g dg s cΓ mask K (Z u))
    _ = _ := by
      rw [tsum_mul_left, Summable.tsum_finsetSum (fun h _ => summable_sum (fun o _ => hsum h o))]
      congr 1
      apply Finset.sum_congr rfl
      intro h _
      exact Summable.tsum_finsetSum (fun o _ => hsum h o)

/-- Splitting a signed occurrence sum by complete labels gives exactly
the marked coefficients used as inputs to the fixed trim estimates.
Each internal configuration belongs to exactly one label, including
when different occurrences have coincident spatial positions. -/
theorem wickSineMarkedCompleteCoefficient_sum_eq_of_summable
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (g dg : JetKernelOneStepPairingData p) (s : ℝ)
    (o : WickPrimitiveMark h.1.val.toList.length (q - h.1.val.toList.length))
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (α : Fin (n + 1) → JetLeg) (x : RGAnchoredPositionTuple n) :
    let z (u : Fin (q + q) → JetLeg × Pt) := jetKernelOneStepOccurrences u α x.val
    let A u := wickSineMarkedCompleteRow d h g dg s o mask K (z u)
    Summable A →
    (∑ a : Fin (q + q) → JetLeg,
      wickSineMarkedCompleteCoefficient d h g dg s o mask K (Fin.append a α) x) = ∑' u, A u := by
  intro z A hA
  let U := Fin (q + q) → JetLeg × Pt
  let label (u : U) := fun i => (u i).1
  let F a u := if label u = a then A u else 0
  have hF (a : Fin (q + q) → JetLeg) : Summable (F a) := by
    let S : Set U := {u | label u = a}
    refine (hA.indicator S).congr ?_
    intro u
    by_cases hu : label u = a
    · rw [Set.indicator_of_mem (show u ∈ S from hu)]
      exact (if_pos hu).symm
    · rw [Set.indicator_of_notMem (show u ∉ S from hu)]
      exact (if_neg hu).symm
  have hC a : wickSineMarkedCompleteCoefficient d h g dg s o mask K (Fin.append a α) x =
      ∑' u, F a u := by
    unfold wickSineMarkedCompleteCoefficient
    simp only [Function.comp_def, Fin.append_right]
    apply tsum_congr
    intro u
    have he : (fun i => (z u i).1) = Fin.append (label u) α := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp only [z, jetKernelOneStepOccurrences, Fin.append_left, Fin.append_right, label]
    have hi : (fun i => (z u i).1) = Fin.append a α ↔ label u = a := by
      rw [he]
      constructor
      · intro he
        funext i
        simpa only [Fin.append_left] using congrFun he (Fin.castAdd (n + 1) i)
      · intro he
        rw [he]
    change (if (fun i => (z u i).1) = Fin.append a α then A u else 0) = F a u
    simp only [hi, F]
  simp_rw [hC]
  rw [← Summable.tsum_finsetSum (fun a _ => hF a)]
  apply tsum_congr
  intro u
  simp only [F, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end TiltedIsing.Impl.RG.Packet3
