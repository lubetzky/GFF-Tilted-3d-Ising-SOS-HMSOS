-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnary
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourcePivot

import Mathlib.Tactic

/-! # Complete position sums of a selected inherited unary Wick row -/

@[expose] public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- Complete label and position slice on a fixed source word. A further
sum over words pins the first labeled source occurrence. -/
noncomputable def item5SourceSlice (R : Item5RemainderSlot → ENNReal) (κ s : ℝ)
    (e : SourceWord) (n : ℕ) (l : Fin n → JetLeg) : ENNReal :=
  ∑' x : Fin n → Pt, ENNReal.ofReal (s ^ jetWordOrder l *
    Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e.get))))) *
    R ⟨e, n, l, x⟩

namespace Item5CenteredAddress

/-- The selected inherited unary mark, with the original parent word and
complete center. The one-child allocation retains all source occurrences. -/
noncomputable def sourceUnaryAt {q n : ℕ} {a : GaussianOccurrenceFamily (Fin 1) (q + q + n)}
    (h : ChannelIx a) (e : SourceWord) (z : Fin (q + q) → JetLeg × Pt) :
    Item5CenteredAddress a e :=
  ⟨fun _ => 0, h, z, fun _ _ => .regular, .inl 0⟩

end Item5CenteredAddress

/-- Drop the finite restriction on the centers only after forming the
absolute mass of the signed Wick address. Reindex all complete labels
and positions by the original child word. This is valid at each fixed
source position, so no translation covariance of the source schedule
is needed for the unary sum. -/
theorem item5_sourceUnary_window_le
    {D : KernelChart} {q n j : ℕ} {e : SourceWord}
    (a : GaussianOccurrenceFamily (Fin 1) (q + q + n)) (h : ChannelIx a)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    {g : JetKernelOneStepPairingData D.p} {κ s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ) (hκ : 0 ≤ κ)
    (old new marked : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (Z : (Fin n → Pt) → Finset (Fin (q + q) → JetLeg × Pt)) :
    let N := (a.words 0).length
    let R (slot : Item5RemainderSlot) := (marked slot).cutoffMass F w
    let B := ‖jetKernelOneStepDatumNormalization a‖ *
      (cΓ * s) ^ q * ‖(1 + KernelChart.z H)⁻¹ ^ (N / 2)‖
    (∑' l : Fin n → JetLeg, ∑' x : Fin n → Pt,
      ENNReal.ofReal ((s / 2) ^ jetWordOrder l *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e.get))))) *
      ∑ z ∈ Z x, ((Item5CenteredAddress.sourceUnaryAt h e z).addressChildren
        (D := D) H H Γ Γ mask g.value g.value l x old new marked).cutoffMass F w) ≤
      ENNReal.ofReal B * ∑' l : Fin N → JetLeg,
        if mask 0 l then item5SourceSlice R κ s e N l else 0 := by
  intro N R B
  let C (z : Fin (q + q + n) → JetLeg × Pt) : Fin N → JetLeg × Pt :=
    z ∘ item5UnarySlots a
  let V (z : Fin N → JetLeg × Pt) : ENNReal :=
    let l := Prod.fst ∘ z
    let x := Prod.snd ∘ z
    if mask 0 l then ENNReal.ofReal (s ^ jetWordOrder l *
      Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e.get))))) *
      R ⟨e, N, l, x⟩ else 0
  have hpoint (l : Fin n → JetLeg) (x : Fin n → Pt) (z : Fin (q + q) → JetLeg × Pt) :
      let v := Item5CenteredAddress.sourceUnaryAt h e z
      ENNReal.ofReal ((s / 2) ^ jetWordOrder l *
          Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e.get))))) *
        (v.addressChildren (D := D) H H Γ Γ mask g.value g.value l x old new marked).cutoffMass F w ≤
        ENNReal.ofReal B * V (C (jetKernelOneStepOccurrences z l x)) := by
    intro v
    have hw : subword e v.1 (0 : Fin 1) = e := by simp [v, Item5CenteredAddress.sourceUnaryAt, subword]
    have hle := v.cutoffMass_positiveUnary_le H Γ mask S hκ l x old new marked F w rfl rfl
    dsimp only at hle
    dsimp only [Item5CenteredAddress.childSlot] at hle
    have hcover (u v : SourceWord) (huv : u = v) (x : Fin N → Pt) :
        wickSpatialSites s (Fin.append x (anchor ∘ u.get)) =
          wickSpatialSites s (Fin.append x (anchor ∘ v.get)) := by
      subst v
      rfl
    rw [hcover _ _ hw] at hle
    have hw₀ : subword e (fun _ => (0 : Fin 1)) 0 = e := by simp [subword]
    have hslot (k : Fin N) : item5UnarySlots a k = (a.words 0).get k := rfl
    simpa only [hw₀, B, V, C, R, v, Item5CenteredAddress.sourceUnaryAt,
      Function.comp_def, hslot, N] using hle
  let E : ((Fin n → JetLeg) × (Fin n → Pt)) × (Fin (q + q) → JetLeg × Pt) ≃
      (Fin (q + q + n) → JetLeg × Pt) :=
    { toFun := fun p => jetKernelOneStepOccurrences p.2 p.1.1 p.1.2
      invFun := fun v => ⟨⟨Prod.fst ∘ v ∘ Fin.natAdd (q + q),
        Prod.snd ∘ v ∘ Fin.natAdd (q + q)⟩, v ∘ Fin.castAdd n⟩
      left_inv := by
        rintro ⟨⟨l, x⟩, z⟩
        simp [jetKernelOneStepOccurrences, Function.comp_def]
      right_inv := by
        intro z
        funext i
        exact Fin.addCases (fun _ => by simp [jetKernelOneStepOccurrences])
          (fun _ => by simp [jetKernelOneStepOccurrences]) i }
  let E' : (Fin (q + q + n) → JetLeg × Pt) ≃ (Fin N → JetLeg × Pt) :=
    Equiv.arrowCongr (item5UnarySlots a).symm (Equiv.refl _)
  let E'' : ((Fin N → JetLeg) × (Fin N → Pt)) ≃ (Fin N → JetLeg × Pt) :=
    (Equiv.arrowProdEquivProdArrow _ _ _).symm
  calc
    _ ≤ ∑' l : Fin n → JetLeg, ∑' x : Fin n → Pt, ∑' z : Fin (q + q) → JetLeg × Pt,
        ENNReal.ofReal B * V (C (jetKernelOneStepOccurrences z l x)) := by
      refine ENNReal.tsum_le_tsum (fun l => ENNReal.tsum_le_tsum fun x => ?_)
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum (fun z _ => hpoint l x z)).trans
        (ENNReal.sum_le_tsum (Z x))
    _ = _ := by
      have hE : (∑' z, V (E' (E z))) = ∑' z, V z := (E.trans E').tsum_eq V
      have hE'' : (∑' z, V z) = ∑' p : (Fin N → JetLeg) × (Fin N → Pt), V (E'' p) :=
        (E''.tsum_eq V).symm
      simp only [ENNReal.tsum_prod'] at hE hE''
      calc
        _ = ENNReal.ofReal B * (∑' l, ∑' x, ∑' z, V (E' (E ((l, x), z)))) := by
          simp only [ENNReal.tsum_mul_left]
          rfl
        _ = _ := ?_
      rw [hE, hE'']
      congr 1
      apply tsum_congr
      intro l
      by_cases hl : mask 0 l
      · simp [V, E'', hl, item5SourceSlice, Function.comp_def]
      · simp [V, E'', hl, Function.comp_def]

/-- The unary engineering factor at source order `m` is the
ordinary factor times `2⁻ᵐ`, with no depth-dependent constant.
The field factorial and the paired field-unit conversion are kept. -/
theorem item5_sourceUnary_datum_engineering (d : JetKernelOneStepCanonicalSelfIndex)
    (ζ : ℂ) (hζ : ζ ≠ 0) {b s cΓ : ℝ} (hb : 0 < b) (hs : 0 < s) (hΓ : 0 < cΓ)
    (m : ℕ) :
    let n := d.datum.external
    let q := d.datum.pairs
    let f := d.1
    let c := d.2.1.val
    (b ^ n * (s / 2) ^ (-engineeringDimension n m) / (n.factorial : ℝ)) *
        (‖jetKernelOneStepDatumNormalization d.datum.family‖ *
          (‖ζ‖ * cΓ * s) ^ q * ‖ζ⁻¹ ^ ((f + 2) / 2)‖) =
      ((2 : ℝ)⁻¹ ^ m * 4 * (1 / Real.sqrt (2 * ‖ζ‖)) ^ (f - c) *
          (Real.sqrt cΓ / b) ^ (c + 2)) *
        (b ^ (f + 2) * s ^ (-engineeringDimension (f + 2) m) /
          ((f + 2).factorial : ℝ)) := by
  intro n q f c
  have hS : -(engineeringDimension n m) = (n : ℝ) / 2 - 2 + m := by
    unfold engineeringDimension
    ring
  have hT : -(engineeringDimension (f + 2) m) = ((f + 2 : ℕ) : ℝ) / 2 - 2 + m := by
    unfold engineeringDimension
    ring
  rw [hS, hT, Real.rpow_add (by positivity : 0 < s / 2), Real.rpow_add hs,
    Real.rpow_natCast, Real.rpow_natCast]
  have hfactor := item5_unary_datum_engineering d ζ hζ hb hs hΓ
  dsimp only at hfactor
  calc
    _ = (s / 2) ^ m * ((b ^ n * (s / 2) ^ ((n : ℝ) / 2 - 2) / (n.factorial : ℝ)) *
        (‖jetKernelOneStepDatumNormalization d.datum.family‖ *
          (‖ζ‖ * cΓ * s) ^ q * ‖ζ⁻¹ ^ ((f + 2) / 2)‖)) := by ring
    _ = _ := by
      rw [hfactor, div_pow]
      rw [div_eq_mul_inv, ← inv_pow]
      dsimp only [f, c]
      ring

end TiltedIsing.Impl.RG.Packet3
