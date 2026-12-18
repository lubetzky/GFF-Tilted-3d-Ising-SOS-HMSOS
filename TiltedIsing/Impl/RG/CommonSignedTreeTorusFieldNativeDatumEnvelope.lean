-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldNativeDatumMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionDatumMass
import Mathlib.Tactic

/-! # Weighted emitted mass of a native colour datum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

/-- A native colour datum sums its absolute histories on the complete
relative emitted word. The retained-permutation average has cost one.
The child budgets on the right retain their original colour masks. -/
theorem emittedNativeDatumEnvelope_mass_le_of_maskedRelativeChildren
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s Ci Cg Cp : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) κ s Ci Cg Cp)
    (U : SourceWord → Raw)
    (hU : ∀ (t : Pt) w n a x,
      ‖U (w.map (fun f => (f.1 + selectedPatchFourierCoord t,f.2))) n a (fun j => x j+t)‖ =
        ‖U w n a x‖)
    {r m : ℕ} (d : JetKernelOneStepColorDatum (r+1))
    (pin : Fin d.external) (owner : Fin m → Fin (r+1)) (typ : Fin m → Fin 3)
    (count : Fin (r+1) → ℕ) (labels : ∀ i, Fin (count i) ≃ {j : Fin m // owner j = i})
    (start : (i : Fin (r+1)) → Fin (d.family.words i).length) :
    let child (i : Fin (r+1)) (z : CorrectionRetainedWord (start i) (count i)) :=
      if d.mask i (Prod.fst ∘ z.1.val) then
        correctionRelativeSourceMass U (start i) (fun j => typ (labels i j).val) κ s z
      else 0
    (∀ i, Summable (child i)) →
    let K (v : Fin m → Pt) (i : Fin (r+1)) (a : Fin (d.family.words i).length → JetLeg)
        (x : Fin (d.family.words i).length → Pt) :=
      if d.mask i a then U
        (List.ofFn fun j => (selectedPatchFourierCoord (v (labels i j).val), typ (labels i j).val))
        (d.family.words i).length a x else 0
    let row (u : CorrectionRetainedWord pin m) :=
      correctionRetainedWordWeight κ s u * vacuumPlanarCorrectionDatumEnvelope d.family
        g.value (K u.2) (Prod.fst ∘ u.1.val) (Prod.snd ∘ u.1.val)
    let J := JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex
    Summable row ∧ (∑' u, row u) ≤ (Fintype.card J : ℝ) *
      ((Cg*s)^(d.pairs-r) * (Ci*s)^r * (∏ i, ∑' z, child i z) / (s^2)^r) := by
  intro child hChild K row J
  have hs := G.scale_pos
  let C := (Cg*s)^(d.pairs-r) * (Ci*s)^r * (∏ i, ∑' z, child i z) / (s^2)^r
  have hMass (pin' : Fin d.external) :
      let mass := correctionRootedHistoryMass d.family g.value K κ s pin'
      Summable mass ∧ (∑' u, mass u) ≤ (Fintype.card J : ℝ) * C := by
    intro mass
    let k := sourceRetainedBlock d.pairs d.external pin'
    let root := d.family.owner k
    let pivot (i : Fin (r+1)) : Fin (d.family.words i).length :=
      if h : i = root then h.symm ▸ d.family.wordSlot k else start i
    have hPin : (d.family.words root).get (pivot root) = k := by
      simpa only [pivot, dite_true] using d.family.get_wordSlot k
    have hOne (h : J) : Summable (fun u => mass (u,h)) ∧ (∑' u, mass (u,h)) ≤ C := by
      have ht : h.1.val.toList.length = r := by
        have hc := wickSpanningTrees_card h.1.property
        rw [Fintype.card_fin] at hc
        rw [Finset.length_toList]
        omega
      have hbound := emittedNativeHistory_mass_le_of_maskedRelativeChildren G U hU d h
        pin' root pivot hPin owner typ count labels start hChild
      refine ⟨hbound.1, hbound.2.trans_eq ?_⟩
      change (Cg*s)^(d.pairs-h.1.val.toList.length) * (∏ _ : {i : Fin (r+1) // i ≠ root}, Ci*s) *
        (∏ i, ∑' z, child i z) / (s^2)^r = C
      simp only [ht, Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl,
        Fintype.card_subtype_eq, Fintype.card_fin, Nat.add_sub_cancel, C]
    let D := CorrectionCompleteWord d.pairs pin' m
    let f (u : J × D) := mass (u.2,u.1)
    have hf₀ (u : J × D) : 0 ≤ f u := by
      dsimp only [f, mass, correctionRootedHistoryMass, correctionRetainedWordWeight]
      positivity
    have hf : Summable f := (summable_prod_of_nonneg hf₀).mpr
      ⟨fun h => (hOne h).1, Summable.of_finite⟩
    let E : D × J ≃ J × D := Equiv.prodComm _ _
    have hm : Summable mass := E.summable_iff.mpr hf
    refine ⟨hm, ?_⟩
    calc
      (∑' u, mass u) = ∑' u, f u := E.tsum_eq f
      _ = ∑ h : J, ∑' u, mass (u,h) := by rw [hf.tsum_prod, tsum_fintype]; rfl
      _ ≤ ∑ _ : J, C := Finset.sum_le_sum fun h _ => (hOne h).2
      _ = _ := by simp
  exact vacuumPlanarCorrectionDatumEnvelope_mass_le_of_rootedHistories d.family g.value K κ
    hs pin ((Fintype.card J : ℝ) * C) hMass

end TiltedIsing.Impl.RG.Packet3

