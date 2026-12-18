-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryWindow
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveBranchWeight

import Mathlib.Tactic

/-! # The complete unary comparison at one canonical sourced datum -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- Sum the original complete unary window at one fixed canonical datum.
Only the actual allocated predecessor slice enters on the right. This
applies with the same restriction on the marked addresses on both sides. -/
theorem item5_sourceUnaryDatum_le {D : KernelChart} {j : ℕ}
    (d : JetKernelOneStepCanonicalSelfIndex) (e : SourceWord) (he : e ≠ [])
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    {g : JetKernelOneStepPairingData D.p} {κ s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ) (hκ : 0 ≤ κ)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop) :
    let a := d.datum
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let R (slot : Item5RemainderSlot) := (marked slot).cutoffMass F w
    let B := ‖jetKernelOneStepDatumNormalization a.family‖ *
      (cΓ * s) ^ a.pairs * ‖(1 + KernelChart.z H)⁻¹ ^ ((d.1 + 2) / 2)‖
    (∑' l : Fin a.external → JetLeg, ∑' x : Fin a.external → Pt,
      ENNReal.ofReal ((s / 2) ^ jetWordOrder l *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e.get))))) *
      ∑ v ∈ Item5CenteredAddress.window (a := a.family) (e := e)
        ((F.1.lattice j).internalAt x a.pairs) (Item5CenteredState.selection D j),
        (v.addressChildren (D := D) H H Γ Γ a.mask g.value g.value l x old new marked).cutoffMass F w) ≤
      ENNReal.ofReal B * ∑' l : Fin (d.1 + 2) → JetLeg,
        if a.mask 0 (l ∘ Fin.cast (a.length 0)) then
          item5SourceSlice R κ s e (d.1 + 2) l else 0 := by
  intro a w R B
  by_cases h : Nonempty (ChannelIx a.family)
  · let channel := Classical.choice h
    let T (l : Fin a.external → JetLeg) (x : Fin a.external → Pt) :=
      ENNReal.ofReal ((s / 2) ^ jetWordOrder l *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e.get))))) *
        ∑ z ∈ (F.1.lattice j).internalAt x a.pairs,
          ((Item5CenteredAddress.sourceUnaryAt channel e z).addressChildren
            (D := D) H H Γ Γ a.mask g.value g.value l x old new marked).cutoffMass F w
    refine le_trans (b := ∑' l, ∑' x, T l x)
      (ENNReal.tsum_le_tsum (fun l => ENNReal.tsum_le_tsum fun x => ?_)) ?_
    · exact mul_le_mul_right
        (Item5CenteredAddress.sum_cutoffMass_positiveUnary_le (D := D) he H Γ a.mask g.value l x
          old new marked ((F.1.lattice j).internalAt x a.pairs) F τ keep channel) _
    · let N := (a.family.words 0).length
      let B' := ‖jetKernelOneStepDatumNormalization a.family‖ *
          (cΓ * s) ^ a.pairs * ‖(1 + KernelChart.z H)⁻¹ ^ (N / 2)‖
      have hB : B' = B :=
        congrArg (fun n : ℕ => ‖jetKernelOneStepDatumNormalization a.family‖ *
          (cΓ * s) ^ a.pairs * ‖(1 + KernelChart.z H)⁻¹ ^ (n / 2)‖) (a.length 0)
      refine (item5_sourceUnary_window_le (e := e) a.family channel H Γ a.mask S hκ
        old new marked F w (fun x => (F.1.lattice j).internalAt x a.pairs)).trans_eq ?_
      change ENNReal.ofReal B' * _ = _
      rw [hB]
      congr 1
      have hn : N = d.1 + 2 := a.length 0
      let L : (Fin N → JetLeg) ≃ (Fin (d.1 + 2) → JetLeg) :=
        Equiv.arrowCongr (finCongr hn) (Equiv.refl _)
      let A (l : Fin (d.1 + 2) → JetLeg) :=
        if a.mask 0 (l ∘ Fin.cast hn) then item5SourceSlice R κ s e (d.1 + 2) l else 0
      have hA (l : Fin N → JetLeg) :
          A (L l) = if a.mask 0 l then item5SourceSlice R κ s e N l else 0 := by
        have hc : L l ∘ Fin.cast hn = l := by
          funext i
          simp [L, Function.comp_def]
        have hsliceCast (n k : ℕ) (h : n = k) (v : Fin n → JetLeg) :
            item5SourceSlice R κ s e k (v ∘ Fin.cast h.symm) =
              item5SourceSlice R κ s e n v := by
          subst k
          simp
        have hslice : item5SourceSlice R κ s e (d.1 + 2) (L l) =
            item5SourceSlice R κ s e N l := hsliceCast N _ hn l
        unfold A
        rw [hc, hslice]
      change (∑' l : Fin N → JetLeg, _) = ∑' l, A l
      calc
        _ = ∑' l, A (L l) := tsum_congr fun l => (hA l).symm
        _ = _ := L.tsum_eq A
  · have hz (l : Fin a.external → JetLeg) (x : Fin a.external → Pt) :
      (∑ v ∈ Item5CenteredAddress.window (a := a.family) (e := e)
        ((F.1.lattice j).internalAt x a.pairs) (Item5CenteredState.selection D j),
        (v.addressChildren (D := D) H H Γ Γ a.mask g.value g.value l x old new marked).cutoffMass F w) = 0 := by
      apply Finset.sum_eq_zero
      intro v _
      exact (h ⟨v.2.1⟩).elim
    simp only [hz, mul_zero, tsum_zero, zero_le]

end TiltedIsing.Impl.RG.Packet3
