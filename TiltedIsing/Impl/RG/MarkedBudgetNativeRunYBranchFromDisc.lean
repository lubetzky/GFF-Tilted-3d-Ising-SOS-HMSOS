-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYBranchRoots
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYChildDegreeCaps
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDifferenceEndpoints
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusMarkedBranchingMass
import Mathlib.Tactic

/-! # The fixed-word physical branch mass from the incoming disc -/

public section

namespace TiltedIsing.Impl.RG

open Packet3

/-- The marked masses of the finitely many subwords control the joint
absolute mass of branching roots at one fixed positive word. The
ordinary norm is tested at the same input and scale as the raw contraction. -/
theorem orderedField_branchRoots_discMass_of_incomingDiscMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ ρ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hρ : 0 < ρ)
    (V : JetKernel p) (hV : V.FiniteAt κ ρ s) (U : SourceWord → Raw)
    (hU₀ : U [] = V.value)
    (hU : ∀ v : SourceWord, 0 < v.length → Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U v z.1 z.2.1 z.2.2‖)
    (l : SourceWord) (hl : 0 < l.length) (ζ : ℂ)
    (hSmall : (c₁ / cΓ) / 2 * (V.normAt κ ρ s).toReal < 1)
    (hReserve : Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1) :
    let B := Σ r : ℕ, JetKernelOneStepColorDatum (r + 2)
    let X (i : B) := (Fin i.2.external → JetLeg) × (Fin i.2.external → ℤ × ℤ)
    Summable fun z : Σ i : B, X i =>
      let n := z.1.2.external
      hmsosSampledSourceDiscWeight κ ρ (s / 2) 0 ⟨n, z.2⟩ *
        ‖ζ⁻¹ ^ (n / 2) * orderedFieldRoot g U l (.inr (.inr z.1)) n z.2.1 z.2.2‖ := by
  classical
  let h := G.scale_pos
  let mark := (⟨0, hl⟩ : Fin l.length)
  let E (v : SourceWord) (z : HmsosSampledSourceCoefficient) :=
    hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U v z.1 z.2.1 z.2.2‖
  let word (t : Fin l.length → Bool) :=
    (List.ofFn fun k => (t k, l.get k)).filterMap fun v => if v.1 then some v.2 else none
  let B := ∑ t : Fin l.length → Bool, ∑' z, E (word t) z
  have hE (v z) : 0 ≤ E v z := by
    unfold E hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
    positivity
  have hB : 0 ≤ B := Finset.sum_nonneg fun t _ => tsum_nonneg (hE (word t))
  have hEB {k : ℕ} (o : Fin l.length → Fin k) (i : Fin k) :
      (∑' z, E (subword l o i) z) ≤ B := by
    let t (j : Fin l.length) : Bool := decide (o j = i)
    have he : word t = subword l o i := by
      simp only [word, subword, List.ofFn_eq_map, List.filterMap_map]
      apply congrArg (fun f : Fin l.length → Option CoefficientRgEdge =>
        (List.finRange l.length).filterMap f)
      funext j
      by_cases hj : o j = i <;> simp [t, hj]
    rw [← he]
    exact Finset.single_le_sum (fun t _ => tsum_nonneg (hE (word t))) (Finset.mem_univ t)
  let incoming (r : ℕ) (o : Fin l.length → Fin (r + 2)) (i : Fin (r + 2)) := U (subword l o i)
  let K (r : ℕ) (o : Fin l.length → Fin (r + 2)) (i : Fin (r + 2)) : SourceRGRawKernel :=
    if i = o mark then incoming r o i
    else if i ∈ Finset.univ.image o then fun n => translationEnvelope (incoming r o i n)
    else V.value
  have hLen {k : ℕ} (o : Fin l.length → Fin k) (i : Fin k) :
      i ∈ Finset.univ.image o ↔ 0 < (subword l o i).length := by
    rw [subword_length_eq_card, Fintype.card_pos_iff]
    constructor
    · rintro hi
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
      exact ⟨⟨j,hj⟩⟩
    · rintro ⟨j⟩
      exact Finset.mem_image.mpr ⟨j.val, Finset.mem_univ _, j.property⟩
  have hEmpty (r o i) (hi : i ∉ Finset.univ.image o) : incoming r o i = V.value := by
    have hz : (subword l o i).length = 0 :=
      Nat.eq_zero_of_not_pos (fun h => hi ((hLen o i).mpr h))
    have he := List.length_eq_zero_iff.mp hz
    simp only [incoming, he, hU₀]
  have hTrans (r o i) (hi : i ≠ o mark) (n α x t) :
      ‖K r o i n α (fun j => x j + t)‖ = ‖K r o i n α x‖ := by
    by_cases hm : i ∈ Finset.univ.image o
    · simp only [K, if_neg hi, if_pos hm, translationEnvelope_translate]
    · simp only [K, if_neg hi, if_neg hm, JetKernel.norm_translate]
  have hDom (r o i n α x) (hn : 2 ≤ n) : ‖incoming r o i n α x‖ ≤ ‖K r o i n α x‖ := by
    by_cases hi : i = o mark
    · simp only [K, if_pos hi, le_refl]
    · by_cases hi' : i ∈ Finset.univ.image o
      · simp only [K, if_neg hi, if_pos hi']
        exact sourceRGRawDiscWeight_norm_le_translationEnvelope G.kappa_nonneg hρ h
          (incoming r o i) (hU _ ((hLen o i).mp hi')) (by omega) α x
      · simp only [K, if_neg hi, if_neg hi', hEmpty r o i hi', le_refl]
  let F (r : ℕ) (o : Fin l.length → Fin (r + 2)) (i : Fin (r + 2)) (n : ℕ) :=
    sourceRGChildMassTerm (i = o mark) (0 : Fin (n + 2)) κ s 0 (K r o i)
  let A (r : ℕ) (o : Fin l.length → Fin (r + 2)) (i : Fin (r + 2)) (n : ℕ) :=
    if 2 ≤ n then ((ρ * Real.sqrt s) ^ n / (n.factorial : ℝ)) * ∑' z, F r o i (n - 2) z else 0
  have hBudgets (r o i) : (∀ n, Summable (F r o i n)) ∧ Summable (A r o i) ∧
      (∑' n, A r o i n) ≤ if i ∈ Finset.univ.image o then B else (V.normAt κ ρ s).toReal := by
    by_cases hi : i ∈ Finset.univ.image o
    · have hD := sourceRGChildMassTerm_marked_completeDegreeCaps_of_discMass
        (incoming r o i) G.kappa_nonneg hρ h (hU _ ((hLen o i).mp hi)) (i = o mark)
      have hK : K r o i = if i = o mark then incoming r o i else
          fun n => translationEnvelope (incoming r o i n) := by
        simp only [K, if_pos hi]
      have hF : (∀ n, Summable (F r o i n)) ∧ Summable (A r o i) ∧
          (∑' n, A r o i n) ≤ ∑' z, E (subword l o i) z := by
        simpa only [F, A, hK, incoming, E] using hD
      exact ⟨hF.1, hF.2.1, by simpa only [if_pos hi] using hF.2.2.trans (hEB o i)⟩
    · have hr : i ≠ o mark := fun hEq => hi (Finset.mem_image.mpr ⟨mark, Finset.mem_univ _, hEq.symm⟩)
      have hD := sourceRGChildMassTerm_ordinary_degreeCaps_of_finiteAt V hρ h hV
      simpa only [F, A, K, hr, hi, if_false] using ⟨hD.1, hD.2.1, hD.2.2.le⟩
  let E := Equiv.sigmaAssoc (fun (r : ℕ) (i : JetKernelOneStepColorDatum (r + 2)) =>
    (Fin i.external → JetLeg) × (Fin i.external → ℤ × ℤ))
  have hRows := orderedField_branchRoots_discMass_of_allocatedBranches g U l ζ hρ h
    (sourceRGRawColorContraction_allocatedBranches_summable_of_fixedOrder G hρ hl ζ
    ENNReal.toReal_nonneg hSmall hReserve incoming K hTrans hDom (fun _ => B) (fun _ => hB)
    (fun r o i => (hBudgets r o i).1) (fun r o i => (hBudgets r o i).2.1)
    (fun r o i => (hBudgets r o i).2.2))
  exact E.summable_iff.mpr hRows

end TiltedIsing.Impl.RG
