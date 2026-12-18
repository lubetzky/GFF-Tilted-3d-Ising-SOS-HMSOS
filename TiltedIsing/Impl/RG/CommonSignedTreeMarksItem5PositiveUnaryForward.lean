-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryPlacement
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimCanonical
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5EndpointEnvelope

import Mathlib.Tactic

/-! # The inherited unary row in predecessor coordinates -/

@[expose] public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open Item5RemainderSlot (trimOccurrenceMass)

namespace Item5PositiveUnaryColumnIndex

variable {m : ℕ} {A : Item5RemainderSlot → Item5AddressFamily}

/-- Drop the canonical color while retaining the original predecessor
query and occurrence. -/
def predecessor (o : Item5PositiveUnaryColumnIndex m A) :
    Σ r : Item5RelativeSourceSlot m, (A (r.atAnchor 0)).Ix :=
  ⟨⟨o.1.1, o.2.1, o.2.2.1⟩, o.2.2.2⟩

/-- A forward unary row at a fixed anchor. It evaluates the complete
Wick coefficient at the reconstructed label, then multiplies its
absolute value by the selected marked request. The predecessor is read
with its original endpoint tags and scale-labelled links. -/
noncomputable def row {D : KernelChart} {j : ℕ}
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (g : JetKernelOneStepPairingData D.p)
    (pull : ∀ (u : Pt) (r : Item5RelativeSourceSlot m),
      (A (r.atAnchor 0)).Ix ≃ (A (r.atAnchor u)).Ix)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s : ℝ) (u : Pt) (o : Item5PositiveUnaryColumnIndex m A) : ENNReal :=
  open Classical in
  let d := o.1
  let r := o.predecessor.1
  let child := r.atAnchor u
  if d.datum.mask 0 (o.2.2.1 ∘ Fin.cast (d.datum.length 0)) then
    if h : Nonempty (ChannelIx d.datum.family) then
      let addr := item5PositiveUnaryAddress d (Classical.choice h) child.word child.legs child.positions
      let ret := item5PositiveUnaryRetained d child.legs child.positions
      let l := Prod.fst ∘ ret
      let x := Prod.snd ∘ ret
      let n := d.datum.external
      let W := ENNReal.ofReal ((b ^ n * (s / 2) ^ (-engineeringDimension n child.word.length) / n.factorial) *
        ((s / 2) ^ jetWordOrder l *
          Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ child.word.get))))))
      let scale := ‖(1 + KernelChart.z H)⁻¹ ^ (child.degree / 2)‖ₑ
      ‖addr.wickFactor (D := D) H H Γ Γ d.datum.mask g.value g.value l x‖ₑ * scale *
        trimOccurrenceMass (A child) F w W (pull u r o.predecessor.2)
    else 0
  else 0

/-- The one-child normalized weight at its actual source anchor agrees
with the engineering and cover weight on the reconstructed query. -/
private theorem weight_atAnchor_eq (r : Item5RelativeSourceSlot m)
    (κ b s : ℝ) (u : Pt) :
    let child := r.atAnchor u
    r.weight κ b s s u =
      ENNReal.ofReal ((b ^ (r.1 + 2) * s ^ (-engineeringDimension (r.1 + 2) child.word.length) /
        (r.1 + 2).factorial) * (s ^ jetWordOrder child.legs *
          Real.exp (κ * wickSpatialLength
            (wickSpatialSites s (Fin.append child.positions (anchor ∘ child.word.get)))))) := by
  intro child
  let p := item5TranslateSourcePlacement (r.1 + 2) m 0 u r.2.1
  have hn : child.word.length = m + 1 := List.length_ofFn
  have hEdge (k : Fin child.word.length) : child.word.get k = p.2.val (Fin.cast hn k) :=
    List.get_ofFn p.2.val k
  have hcover : wickSpatialSites s (Fin.append child.positions (anchor ∘ child.word.get)) =
      wickSpatialSites s (Fin.append p.1 (anchor ∘ p.2.val)) := by
    classical
    ext v
    simp only [wickSpatialSites, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · refine ⟨Fin.castAdd _ k, ?_⟩
        rw [Fin.append_left (v := anchor ∘ child.word.get)]
        exact congrArg (fun p : Pt => s • rgIntegerDisplacement p)
          (Fin.append_left p.1 (anchor ∘ p.2.val) k)
      · refine ⟨Fin.natAdd _ (Fin.cast hn k), ?_⟩
        simp only [Fin.append_right, Function.comp_apply]
        rw [hEdge]
    · rintro ⟨i, rfl⟩
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · refine ⟨Fin.castAdd _ k, ?_⟩
        rw [Fin.append_left (v := anchor ∘ p.2.val)]
        exact congrArg (fun p : Pt => s • rgIntegerDisplacement p)
          (Fin.append_left child.positions (anchor ∘ child.word.get) k)
      · refine ⟨Fin.natAdd _ (Fin.cast hn.symm k), ?_⟩
        simp only [Fin.append_right, Function.comp_apply]
        have hf : Fin.cast hn (Fin.cast hn.symm k) = k := Fin.ext rfl
        rw [hEdge, hf]
  rw [hcover, hn]
  unfold Item5RelativeSourceSlot.weight
  change ENNReal.ofReal _ = ENNReal.ofReal _
  congr 1
  change b ^ (r.1 + 2) / (r.1 + 2).factorial * _ * s ^ jetWordOrder r.2.2 * _ =
    (b ^ (r.1 + 2) * _ / (r.1 + 2).factorial) * (s ^ jetWordOrder r.2.2 * _)
  ring

/-- The forward row is bounded pointwise in the absolute anchor by the
canonical column weight and its original predecessor occurrence. -/
theorem row_le {D : KernelChart} {j : ℕ} (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    {g : JetKernelOneStepPairingData D.p} {κ b s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ (‖1 + KernelChart.z H‖ * cΓ))
    (hκ : 0 ≤ κ) (hb : 0 < b) (hζ : 1 + KernelChart.z H ≠ 0)
    (pull : ∀ (u : Pt) (r : Item5RelativeSourceSlot m),
      (A (r.atAnchor 0)).Ix ≃ (A (r.atAnchor u)).Ix)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (u : Pt) (o : Item5PositiveUnaryColumnIndex m A) :
    row H Γ g pull F w κ b s u o ≤
      if o.1.datum.mask 0 (o.2.2.1 ∘ Fin.cast (o.1.datum.length 0)) then
        item5PositiveUnaryColumnWeight o.1 (m + 1) (1 + KernelChart.z H) b cΓ *
          item5RelativeOccurrenceRow A pull F w κ b s s u o.predecessor
      else 0 := by
  classical
  unfold row
  dsimp only
  split_ifs with hMask hChannel
  · let d := o.1
    let r := o.predecessor.1
    let child := r.atAnchor u
    let addr := item5PositiveUnaryAddress d (Classical.choice hChannel) child.word child.legs child.positions
    let ret := item5PositiveUnaryRetained d child.legs child.positions
    let l := Prod.fst ∘ ret
    let x := Prod.snd ∘ ret
    let v := pull u r o.predecessor.2
    let wn := r.weight κ b s s u
    let cn := item5PositiveUnaryColumnWeight d (m + 1) (1 + KernelChart.z H) b cΓ
    let O := ENNReal.ofReal ((b ^ d.datum.external *
        (s / 2) ^ (-engineeringDimension d.datum.external child.word.length) / d.datum.external.factorial) *
      ((s / 2) ^ jetWordOrder l *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ child.word.get))))))
    let k := ‖addr.wickFactor (D := D) H H Γ Γ d.datum.mask g.value g.value l x‖ₑ *
      ‖(1 + KernelChart.z H)⁻¹ ^ (child.degree / 2)‖ₑ
    have hchild : addr.childSlot l x 0 = child :=
      item5PositiveUnaryAddress_childSlot d (Classical.choice hChannel) child.word child.legs child.positions
    have h := addr.weighted_wickFactor_positiveUnary_column_le d H Γ S hκ hb hζ l x rfl rfl
    dsimp only at h
    rw [hchild] at h
    have hw := weight_atAnchor_eq r κ b s u
    change wn = ENNReal.ofReal
      ((b ^ (d.1 + 2) * s ^ (-engineeringDimension (d.1 + 2) child.word.length) /
        (d.1 + 2).factorial) * (s ^ jetWordOrder child.legs *
          Real.exp (κ * wickSpatialLength
            (wickSpatialSites s (Fin.append child.positions (anchor ∘ child.word.get)))))) at hw
    rw [← hw] at h
    have hm : child.word.length = m + 1 := List.length_ofFn
    change O * k ≤ _ at h
    rw [hm] at h
    change k * trimOccurrenceMass (A child) F w O v ≤
      cn * trimOccurrenceMass (A child) F w wn v
    unfold trimOccurrenceMass
    by_cases hs : v ∈ (A child).select F
    · simp only [ite_eq_left hs]
      let M := ‖(A child).coefficient v‖ₑ *
        w ((A child).ordinaryEndpoints v) ((A child).wickLinks v) ((A child).endpointLinks v)
      change k * (O * M) ≤ cn * (wn * M)
      calc
        _ = (O * k) * M := by ac_rfl
        _ ≤ (cn * wn) * M := mul_le_mul_left h M
        _ = _ := mul_assoc _ _ _
    · simp only [ite_eq_right hs, mul_zero, le_refl]
  · exact zero_le
  · exact le_rfl

/-- The complete forward unary envelope with the source dimensional
gain, using only the preceding marked occurrence envelope. The
same estimate applies to every ordinary tag predicate. -/
theorem env_of_predecessor {D : KernelChart} {j : ℕ} (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    {g : JetKernelOneStepPairingData D.p} {κ b s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ (‖1 + KernelChart.z H‖ * cΓ))
    (hκ : 0 ≤ κ) (hb : 0 < b) (hζ : 1 + KernelChart.z H ≠ 0)
    (hreserve : 1 / Real.sqrt (2 * ‖1 + KernelChart.z H‖) + Real.sqrt cΓ / b ≤ 4 / 5)
    (pull : ∀ (u : Pt) (r : Item5RelativeSourceSlot m),
      (A (r.atAnchor 0)).Ix ≃ (A (r.atAnchor u)).Ix)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    {cap : ENNReal} (h : Env (item5RelativeOccurrenceRow A pull F w κ b s s) cap) :
    Env (row H Γ g pull F w κ b s) (ENNReal.ofReal
      ((2 : ℝ)⁻¹ ^ (m + 1) * (4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2)) * cap) := by
  have hΓ : 0 < cΓ := pos_of_mul_pos_right S.gram_pos (norm_nonneg _)
  exact item5_positiveUnaryColumn_env_of_le h _ hb hΓ.le hreserve (row_le H Γ S hκ hb hζ pull F w)

end Item5PositiveUnaryColumnIndex

end TiltedIsing.Impl.RG.Packet3
