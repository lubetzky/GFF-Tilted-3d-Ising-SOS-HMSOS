-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryMixedColumnProjection
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryColumnWeight

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryStep

/-! # Compare a translated unary Wick occurrence with its forward row -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5RelativeSourceSlot

open Item5CenteredAddress Item5RemainderSlot

private theorem unaryMixedFactor_query_eq {D : KernelChart} {j : ℕ}
    (d : JetKernelOneStepCanonicalSelfIndex) (h : ChannelIx d.datum.family)
    {e e' : SourceWord} (he : e = e') (z : Fin (d.datum.pairs + d.datum.pairs) → JetLeg × Pt)
    (H K : Hist j) (hh : H (Fin.last j) = K (Fin.last j))
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (g : JetKernelOneStepPairingData D.p) (l : Fin d.datum.external → JetLeg)
    (x : Fin d.datum.external → Pt) :
    (sourceUnaryAt h e z).wickFactor (D := D) H K Γ Γ d.datum.mask g.value g.value l x =
    (sourceUnaryAt h e' z).wickFactor (D := D) H H Γ Γ d.datum.mask g.value g.value l x := by
  subst e'
  unfold wickFactor
  simp only [Item5CenteredAddress.localComponent_eq_last (D := D) H K hh Γ]

/-- At fixed canonical color, exterior permutation and relative
center, the original transported occurrence has exactly its forward
column weight for adjacent comparison histories sharing the current data.
The original child indices retain both earlier histories. -/
theorem exists_unaryForwardFiber_of_current {D : KernelChart} {j m : ℕ}
    (r : Item5RelativeSourceSlot m) (d : JetKernelOneStepCanonicalSelfIndex)
    (hd : d.datum.external = r.1 + 2) (π : Equiv.Perm (Fin (r.1 + 2)))
    (h : ChannelIx d.datum.family) (z : Fin (d.datum.pairs + d.datum.pairs) → JetLeg × Pt)
    (H K : Hist j) (hh : H (Fin.last j) = K (Fin.last j))
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (g : JetKernelOneStepPairingData D.p)
    (old new marked : Item5RemainderSlot → Item5AddressFamily) :
    let q := r.unaryInput d hd π z
    let e := (r.atAnchor 0).word
    let addr := sourceUnaryAt h e z
    let l := r.2.2 ∘ π ∘ Fin.cast hd
    let x := r.2.1.1 ∘ π ∘ Fin.cast hd
    let B := addr.addressChildren (D := D) H K Γ Γ d.datum.mask g.value g.value l x old new marked
    ∃ out : B.Ix → Option (marked (q.atAnchor 0)).Ix,
      (∀ i, ∃! v, out v = some i) ∧
      ∀ (u : Pt) (ho : Item5SlotTransport old u) (hn : Item5SlotTransport new u)
        (hm : Item5SlotTransport marked u)
        (pull : Item5RelativeOccurrenceTransport marked)
        (hpull : ∀ s : Item5RelativeSourceSlot m, pull m u s = (hm (s.atAnchor 0)).trans
          (Equiv.cast (congrArg (fun p => (marked p).Ix) (s.atAnchor_eq_translate_zero u).symm)))
        (v : B.Ix) (F : Item5Cutoff)
        (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (κ b s : ℝ),
        let x' := fun k => x k + u
        let addr' := translateWord u addr
        let C := addr'.addressChildren (D := D) H K Γ Γ d.datum.mask g.value g.value l x' old new marked
        let moved := addr.translateChildAddresses (D := D) u H K Γ Γ d.datum.mask
          g.value g.value l x ho hn hm v
        trimOccurrenceMass C F w (r.weight κ b s (s / 2) u) moved =
          (out v).elim 0 (fun i =>
            Item5PositiveUnaryColumnIndex.row H Γ g (pull m) F w κ b s u ⟨d, q.2.1, q.2.2, i⟩) := by
  intro q e addr l x B
  obtain ⟨out, hunique, heq⟩ := r.exists_unaryColumn_projection_of_current d hd π h z H K hh Γ g.value old new marked
  refine ⟨out, hunique, ?_⟩
  intro u ho hn hm pull hpull v F w κ b s x' addr' C moved
  have hmass := heq u ho hn hm v F w (r.weight κ b s (s / 2) u)
  dsimp only at hmass
  rw [hmass]
  cases out v with
  | none => rfl
  | some i =>
    simp only [Option.elim]
    let child := q.atAnchor u
    let ret := item5PositiveUnaryRetained d child.legs child.positions
    let a := item5PositiveUnaryAddress d h child.word child.legs child.positions
    let α := item5TranslateCenters _ u z
    have hqword : child.word = (r.atAnchor u).word := rfl
    have hword : child.word = e.map (item5TranslateSource u) :=
      hqword.trans (congrArg Item5RemainderSlot.word (r.atAnchor_eq_translate_zero u))
    have hret := r.unaryInput_complete_atAnchor d hd π u z
    have hlabel : a = sourceUnaryAt h child.word α := by
      change sourceUnaryAt h child.word
        (item5PositiveUnaryComplete d child.legs child.positions ∘ Fin.castAdd d.datum.external) = _
      refine congrArg (sourceUnaryAt h child.word) ?_
      funext k
      change item5PositiveUnaryComplete d child.legs child.positions (Fin.castAdd _ k) = _
      rw [hret]
      exact Fin.append_left α (fun i => (l i, x' i)) k
    have hlx : ret = fun i => (l i, x' i) := by
      funext k
      change item5PositiveUnaryComplete d child.legs child.positions (Fin.natAdd _ k) = _
      rw [hret]
      exact Fin.append_right α (fun i => (l i, x' i)) k
    have hfactor : addr'.wickFactor (D := D) H K Γ Γ d.datum.mask g.value g.value l x' =
        a.wickFactor (D := D) H H Γ Γ d.datum.mask g.value g.value (Prod.fst ∘ ret) (Prod.snd ∘ ret) := by
      rw [hlabel, hlx]
      change (sourceUnaryAt h _ α).wickFactor (D := D) H K Γ Γ d.datum.mask g.value g.value l x' =
        (sourceUnaryAt h child.word α).wickFactor (D := D) H H Γ Γ d.datum.mask g.value g.value l x'
      exact unaryMixedFactor_query_eq d h hword.symm α H K hh Γ g l x'
    have hw := r.weight_eq_unaryExterior d hd π z κ b s (s / 2) u
    have hchannel : Nonempty (ChannelIx d.datum.family) := ⟨h⟩
    have hChannelEq : Classical.choice hchannel = h := (unaryChannel_subsingleton _).allEq _ _
    let ok := d.datum.mask 0 (child.legs ∘ Fin.cast (d.datum.length 0))
    let T := (hm (q.atAnchor 0)).trans
      (Equiv.cast (congrArg (fun p => (marked p).Ix) (q.atAnchor_eq_translate_zero u).symm))
    let W := ENNReal.ofReal
      ((b ^ d.datum.external *
        (s / 2) ^ (-engineeringDimension d.datum.external child.word.length) / d.datum.external.factorial) *
        ((s / 2) ^ jetWordOrder (Prod.fst ∘ ret) *
          Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append (Prod.snd ∘ ret)
            (anchor ∘ child.word.get))))))
    let factor (c : ChannelIx d.datum.family) :=
      ‖(item5PositiveUnaryAddress d c child.word child.legs child.positions).wickFactor
        (D := D) H H Γ Γ d.datum.mask g.value g.value (Prod.fst ∘ ret) (Prod.snd ∘ ret)‖ₑ
    let ζ := (1 + KernelChart.z H)⁻¹ ^ (child.degree / 2)
    have hmove : T i = pull m u q i := Equiv.congr_fun (hpull q).symm i
    have hrow :
        Item5PositiveUnaryColumnIndex.row H Γ g (pull m) F w κ b s u
          (⟨d, q.2.1, q.2.2, i⟩ : Item5PositiveUnaryColumnIndex m marked) =
        if ok then
          if h' : Nonempty (ChannelIx d.datum.family) then
            factor (Classical.choice h') * ‖ζ‖ₑ * trimOccurrenceMass (marked child) F w W (pull m u q i)
          else 0
        else 0 := rfl
    change ‖addr'.wickFactor (D := D) H K Γ Γ d.datum.mask g.value g.value l x'‖ₑ *
      (‖(if ok then ζ else 0 : ℂ)‖ₑ * trimOccurrenceMass (marked child) F w
        (r.weight κ b s (s / 2) u) (T i)) = _
    rw [hrow]
    by_cases hok : ok
    · rw [ite_eq_left hok, ite_eq_left hok, dite_eq_left hchannel, hChannelEq, hmove]
      have hW : r.weight κ b s (s / 2) u = W := hw
      have hK : ‖addr'.wickFactor (D := D) H K Γ Γ d.datum.mask g.value g.value l x'‖ₑ = factor h :=
        congrArg enorm hfactor
      rw [hW, hK, mul_assoc]
    · rw [ite_eq_right hok, ite_eq_right hok, enorm_zero, zero_mul, mul_zero]

end TiltedIsing.Impl.RG.Packet3.Item5RelativeSourceSlot
