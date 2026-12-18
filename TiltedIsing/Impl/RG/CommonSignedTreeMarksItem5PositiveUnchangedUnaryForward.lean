-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedUnaryTransport

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryColumnProjection
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryColumnWeight
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryProjectedMass
import Mathlib.Tactic

/-! # Forward mass at the original untouched unary child -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5RelativeSourceSlot

open Item5RemainderSlot
open Item5CenteredUnmarkedAddress

private theorem wickFactor_word_congr {D : KernelChart} {j : ℕ}
    (d : JetKernelOneStepCanonicalSelfIndex) (h : ChannelIx d.datum.family)
    {e f : SourceWord} (he : e = f) (z : Fin (d.datum.pairs + d.datum.pairs) → JetLeg × Pt)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (g : JetKernelOneStepPairingData D.p) (l : Fin d.datum.external → JetLeg)
    (x : Fin d.datum.external → Pt) :
    (unaryAt h e z).wickFactor (D := D) H Γ d.datum.mask g.value l x =
      (unaryAt h f z).wickFactor (D := D) H Γ d.datum.mask g.value l x := by
  subst f
  rfl

private theorem unaryForwardRow_eq_of_predecessor {D : KernelChart} {j m : ℕ}
    {A : Item5RemainderSlot → Item5AddressFamily}
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (g : JetKernelOneStepPairingData D.p)
    (pull : ∀ (u : Pt) (q : Item5RelativeSourceSlot m), (A (q.atAnchor 0)).Ix ≃ (A (q.atAnchor u)).Ix)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s : ℝ) (u : Pt) (d : JetKernelOneStepCanonicalSelfIndex)
    (pos : Item5SourcePlacement (d.1 + 2) m 0) (legs : Fin (d.1 + 2) → JetLeg) :
    let q : Item5RelativeSourceSlot m := ⟨d.1, pos, legs⟩
    ∀ i : (A (q.atAnchor 0)).Ix,
    let col : Item5PositiveUnaryColumnIndex m A := ⟨d, pos, legs, i⟩
    let child := q.atAnchor u
    let ret := item5PositiveUnaryRetained d child.legs child.positions
    let price := ENNReal.ofReal ((b ^ d.datum.external *
      (s / 2) ^ (-engineeringDimension d.datum.external child.word.length) / d.datum.external.factorial) *
      ((s / 2) ^ jetWordOrder (Prod.fst ∘ ret) *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append (Prod.snd ∘ ret)
          (anchor ∘ child.word.get))))))
    Item5PositiveUnaryColumnIndex.row H Γ g pull F w κ b s u col =
      if d.datum.mask 0 (child.legs ∘ Fin.cast (d.datum.length 0)) then
        if h' : Nonempty (ChannelIx d.datum.family) then
          ‖(item5PositiveUnaryAddress d (Classical.choice h') child.word child.legs child.positions).wickFactor
            (D := D) H H Γ Γ d.datum.mask g.value g.value (Prod.fst ∘ ret) (Prod.snd ∘ ret)‖ₑ *
              ‖(1 + KernelChart.z H)⁻¹ ^ (child.degree / 2)‖ₑ *
              trimOccurrenceMass (A child) F w price (pull u q i)
        else 0
      else 0 := by
  intro q i col child ret price
  rfl

private theorem untouchedUnary_column_eq {D : KernelChart} {j m : ℕ}
    (r : Item5RelativeSourceSlot m) (d : JetKernelOneStepCanonicalSelfIndex)
    (hd : d.datum.external = r.1 + 2) (π : Equiv.Perm (Fin (r.1 + 2)))
    (h : ChannelIx d.datum.family) (z : Fin (d.datum.pairs + d.datum.pairs) → JetLeg × Pt)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (g : JetKernelOneStepPairingData D.p) (A : Item5RemainderSlot → Item5AddressFamily)
    (pull : ∀ (u : Pt) (t : Item5RelativeSourceSlot m),
      (A (t.atAnchor 0)).Ix ≃ (A (t.atAnchor u)).Ix)
    (u : Pt) (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s : ℝ) :
    let q := r.unaryInput d hd π z
    let e := (r.atAnchor 0).word
    let e' := e.map (item5TranslateSource u)
    let z' := item5TranslateCenters _ u z
    let a' := unaryAt h e' z'
    let l := r.2.2 ∘ π ∘ Fin.cast hd
    let x' := fun i => r.2.1.1 (π (Fin.cast hd i)) + u
    let s₁ := a'.childSlot l x' 0
    let ζ := if d.datum.mask 0 s₁.legs then (1 + KernelChart.z H)⁻¹ ^ (s₁.degree / 2) else 0
    ∀ (i : (A (q.atAnchor 0)).Ix) (p : (A s₁).Ix), HEq p (pull u q i) →
      ‖a'.wickFactor (D := D) H Γ d.datum.mask g.value l x'‖ₑ *
          (‖ζ‖ₑ * trimOccurrenceMass (A s₁) F w (r.weight κ b s (s / 2) u) p) =
        Item5PositiveUnaryColumnIndex.row H Γ g pull F w κ b s u ⟨d, q.2.1, q.2.2, i⟩ := by
  intro q e e' z' a' l x' s₁ ζ i p hp
  let W := r.weight κ b s (s / 2) u
  have h₁ : q.atAnchor u = s₁ := r.unaryInput_atAnchor d hd π u h z
  let child := q.atAnchor u
  let ret := item5PositiveUnaryRetained d child.legs child.positions
  let addr := item5PositiveUnaryAddress d h child.word child.legs child.positions
  let ok := d.datum.mask 0 (child.legs ∘ Fin.cast (d.datum.length 0))
  have hret : ret = fun k => (l k, x' k) := by
    have hr := (r.unaryInput_recovers_label d hd π u h z).2
    refine hr.trans (funext fun k => ?_)
    have hx (i : Fin (r.1 + 2)) : (r.atAnchor u).positions i = r.2.1.1 i + u := by
      change r.2.1.1 i + (u - 0) = _
      rw [sub_zero]
    exact congrArg (Prod.mk (l k)) (hx (π (Fin.cast hd k)))
  have hlabel : addr = Item5CenteredAddress.sourceUnaryAt h child.word z' :=
    (r.unaryInput_recovers_label d hd π u h z).1
  have hword : child.word = e' := congrArg Item5RemainderSlot.word (r.atAnchor_eq_translate_zero u)
  let L := Item5CenteredAddress.sourceUnaryAt h child.word z'
  let factor (a : Item5CenteredAddress d.datum.family child.word) (ret : Fin d.datum.external → JetLeg × Pt) :=
    a.wickFactor (D := D) H H Γ Γ d.datum.mask g.value g.value (Prod.fst ∘ ret) (Prod.snd ∘ ret)
  have hfactor : a'.wickFactor (D := D) H Γ d.datum.mask g.value l x' = factor addr ret := by
    calc
      _ = (unaryAt h child.word z').wickFactor (D := D) H Γ d.datum.mask g.value l x' :=
        wickFactor_word_congr d h hword.symm z' H Γ g l x'
      _ = factor L (fun k => (l k, x' k)) := unaryAt_wickFactor h z' H Γ d.datum.mask g.value l x'
      _ = factor L ret := congrArg (factor L) hret.symm
      _ = factor addr ret := congrArg (fun a => factor a ret) hlabel.symm
  have hw := r.weight_eq_unaryExterior d hd π z κ b s (s / 2) u
  have hmass' := Item5CenteredAddress.trimOccurrenceMass_eq_of_heq (congrArg A h₁.symm) F w W hp
  have hζ : ζ = if ok then (1 + KernelChart.z H)⁻¹ ^ (child.degree / 2) else 0 := by
    have hl : s₁.legs = child.legs ∘ Fin.cast (d.datum.length 0) :=
      legs_eq_cast h₁.symm
    change (if d.datum.mask 0 s₁.legs then (1 + KernelChart.z H)⁻¹ ^ (s₁.degree / 2)
      else 0) = _
    rw [hl, show s₁.degree = child.degree from d.datum.length 0]
  have hch : Nonempty (ChannelIx d.datum.family) := ⟨h⟩
  have hch' : Classical.choice hch = h := (unaryChannel_subsingleton _).allEq _ _
  let K (c : ChannelIx d.datum.family) :=
    ‖(item5PositiveUnaryAddress d c child.word child.legs child.positions).wickFactor
      (D := D) H H Γ Γ d.datum.mask g.value g.value (Prod.fst ∘ ret) (Prod.snd ∘ ret)‖ₑ
  let Z := (1 + KernelChart.z H)⁻¹ ^ (child.degree / 2)
  let price := ENNReal.ofReal ((b ^ d.datum.external *
      (s / 2) ^ (-engineeringDimension d.datum.external child.word.length) / d.datum.external.factorial) *
      ((s / 2) ^ jetWordOrder (Prod.fst ∘ ret) *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append (Prod.snd ∘ ret)
          (anchor ∘ child.word.get))))))
  have hW : W = price := hw
  let col : Item5PositiveUnaryColumnIndex m A := ⟨d, q.2.1, q.2.2, i⟩
  have hrow := unaryForwardRow_eq_of_predecessor H Γ g pull F w κ b s u d q.2.1 q.2.2 i
  change Item5PositiveUnaryColumnIndex.row H Γ g pull F w κ b s u col =
    if ok then
      if h' : Nonempty (ChannelIx d.datum.family) then
        K (Classical.choice h') * ‖Z‖ₑ * trimOccurrenceMass (A child) F w price (pull u q i)
      else 0
    else 0 at hrow
  have hK : ‖a'.wickFactor (D := D) H Γ d.datum.mask g.value l x'‖ₑ = K h :=
    congrArg enorm hfactor
  have hmass : trimOccurrenceMass (A s₁) F w W p =
      trimOccurrenceMass (A child) F w price (pull u q i) :=
    hmass'.trans (congrArg (fun w₀ => trimOccurrenceMass (A child) F w w₀ (pull u q i)) hW)
  by_cases hok : ok
  · have hnorm : ‖ζ‖ₑ = ‖Z‖ₑ := congrArg enorm (hζ.trans (ite_eq_left hok))
    have hright := hrow.trans (by rw [ite_eq_left hok, dite_eq_left hch, hch'])
    have join {a b c a' b' c' v : ENNReal} (h₁ : a = a') (h₂ : b = b') (h₃ : c = c')
        (h₄ : v = a' * b' * c') : a * (b * c) = v := by rw [h₁, h₂, h₃, h₄, mul_assoc]
    with_reducible exact join hK hnorm hmass hright
  · have hnorm : ‖ζ‖ₑ = 0 := (congrArg enorm (hζ.trans (ite_eq_right hok))).trans enorm_zero
    have hright := hrow.trans (ite_eq_right hok)
    have join {a b c v : ENNReal} (h₁ : b = 0) (h₂ : v = 0) : a * (b * c) = v := by
      rw [h₁, h₂, zero_mul, mul_zero]
    with_reducible exact join hnorm hright

/-- A nonzero untouched canonical unary row determines its relative
predecessor, with mass bounded by the forward column at the same cutoff. -/
theorem exists_untouchedUnary_forward {D : KernelChart} {j m : ℕ}
    (r : Item5RelativeSourceSlot m) (d : JetKernelOneStepCanonicalSelfIndex)
    (hd : d.datum.external = r.1 + 2) (π : Equiv.Perm (Fin (r.1 + 2)))
    (h : ChannelIx d.datum.family) (z : Fin (d.datum.pairs + d.datum.pairs) → JetLeg × Pt)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (g : JetKernelOneStepPairingData D.p)
    (A : Item5RemainderSlot → Item5AddressFamily) :
    let q := r.unaryInput d hd π z
    let e := (r.atAnchor 0).word
    let a := unaryAt h e z
    let l := r.2.2 ∘ π ∘ Fin.cast hd
    let x := r.2.1.1 ∘ π ∘ Fin.cast hd
    let B := a.addressChildren (D := D) H Γ d.datum.mask g.value l x A
    ∃ embed : (A (q.atAnchor 0)).Ix → B.Ix,
      ∀ (u : Pt) (T : Item5SlotTransport A u)
        (pull : ∀ (u : Pt) (t : Item5RelativeSourceSlot m),
          (A (t.atAnchor 0)).Ix ≃ (A (t.atAnchor u)).Ix)
        (_hpull : ∀ t, pull u t = (T (t.atAnchor 0)).trans
          (Equiv.cast (congrArg (fun p => (A p).Ix) (t.atAnchor_eq_translate_zero u).symm)))
        (v : B.Ix) (F : Item5Cutoff)
        (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (κ b s : ℝ),
        let a' := translateWord u a
        let moved := a.translateChildAddresses (D := D) u H Γ d.datum.mask g.value l x T v
        let C := a'.addressChildren (D := D) H Γ d.datum.mask g.value l (fun i => x i + u) A
        let mass := trimOccurrenceMass C F w (r.weight κ b s (s / 2) u) moved
        mass = 0 ∨ ∃ i, v = embed i ∧
          mass ≤ Item5PositiveUnaryColumnIndex.row H Γ g pull F w κ b s u
            ⟨d, q.2.1, q.2.2, i⟩ := by
  intro q e a l x B
  have he : e ≠ [] := by
    change (r.atAnchor 0).word ≠ []
    rw [r.atAnchor_zero]
    exact List.cons_ne_nil _ _
  let s₀ := a.childSlot l x 0
  have h₀ : q.atAnchor 0 = s₀ := r.unaryInput_atAnchor_zero d hd π h z
  let R := fun p : Item5RemainderSlot => (A p).Ix
  let E := unaryAt_childEquiv (D := D) he d h z H Γ g.value l x A
  let embed (i : R (q.atAnchor 0)) : B.Ix := E.symm ⟨1, Equiv.cast (congrArg R h₀) i⟩
  refine ⟨embed, ?_⟩
  intro u T pull hpull v F w κ b s a' moved C mass
  let e' := e.map (item5TranslateSource u)
  have he' : e' ≠ [] := fun hz => he (List.map_eq_nil_iff.mp hz)
  let z' := item5TranslateCenters _ u z
  let x' := fun i => x i + u
  let s₁ := a'.childSlot l x' 0
  let W := r.weight κ b s (s / 2) u
  let E' := unaryAt_childEquiv (D := D) he' d h z' H Γ g.value l x' A
  let M := a.translateChildAddresses (D := D) u H Γ d.datum.mask g.value l x T
  have hs : s₁ = s₀.translateSources u := a.childSlot_translateWord u l x 0
  have h₁ : q.atAnchor u = s₁ := r.unaryInput_atAnchor d hd π u h z
  let ζ := if d.datum.mask 0 s₁.legs then (1 + KernelChart.z H)⁻¹ ^ (s₁.degree / 2) else 0
  have hcases := unaryAt_childMass_cases (D := D) he' d h z' H Γ g.value l x' A F w W moved
  rcases hcases with hz | ⟨p, hp, hmass⟩
  · exact Or.inl hz
  right
  let move := (T s₀).trans (Equiv.cast (congrArg R hs.symm))
  let p₀ := move.symm p
  let i := Equiv.cast (congrArg R h₀.symm) p₀
  have hi : Equiv.cast (congrArg R h₀) i = p₀ :=
    (Equiv.cast (congrArg R h₀)).apply_symm_apply p₀
  have hm := unaryAt_translate_old (D := D) he d h z H Γ g.value l x u T p₀
  have hm' : E' (M (embed i)) = ⟨1, p⟩ := by
    change E' (M (E.symm ⟨1, Equiv.cast (congrArg R h₀) i⟩)) = _
    rw [hi, hm]
    exact congrArg (Sigma.mk (1 : Fin 2)) (move.apply_symm_apply p)
  have hv : v = embed i := M.injective (E'.injective (hp.trans hm'.symm))
  refine ⟨i, hv, ?_⟩
  have hpull' : Equiv.cast (congrArg R h₁.symm) p = pull u q i := by
    have hh := r.unaryInput_transport d hd π u h z A T p₀
    have hp' := move.apply_symm_apply p
    change Equiv.cast (congrArg R hs.symm) (T s₀ p₀) = p at hp'
    rw [hpull q]
    exact (congrArg (Equiv.cast (congrArg R h₁.symm)) hp').symm.trans hh
  have hp' : HEq p (pull u q i) :=
    (cast_heq (congrArg R h₁.symm) p).symm.trans (heq_of_eq hpull')
  have hcolumn := untouchedUnary_column_eq r d hd π h z H Γ g A pull u F w κ b s i p hp'
  change mass = ‖a'.wickFactor (D := D) H Γ d.datum.mask g.value l x'‖ₑ *
    (‖ζ‖ₑ * trimOccurrenceMass (A s₁) F w W p) at hmass
  have join {a b c : ENNReal} (h₁ : a = b) (h₂ : b = c) : a ≤ c := (h₁.trans h₂).le
  exact join hmass hcolumn

end TiltedIsing.Impl.RG.Packet3.Item5RelativeSourceSlot
