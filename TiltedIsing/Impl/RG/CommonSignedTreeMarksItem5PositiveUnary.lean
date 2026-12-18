-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnarySum
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnaryWick
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnaryScaling

import Mathlib.Tactic

/-! # The allocated source-pinned unary row at positive shells -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem subword_unary (e : SourceWord) (owner : Fin e.length → Fin 1) :
    subword e owner 0 = e := by
  have ho (i : Fin e.length) : owner i = 0 := Subsingleton.elim _ _
  simp [subword, ho]

private theorem unary_jetOrder {q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin 1) (q + q + n)) (h : ChannelIx a)
    (z : Fin (q + q + n) → JetLeg × Pt) :
    let w (i : Fin (q + q + n)) := (z i).1.2.order
    let b (i : Fin q) := w (Fin.castAdd n (Fin.castAdd q i))
    let c (i : Fin q) := w (Fin.castAdd n (Fin.natAdd q i))
    (∑ i, b (contractionResidualBlack h.2.val i)) +
      (∑ i, c (contractionResidualWhite h.2.val i)) +
      (∑ i : Fin n, w (Fin.natAdd (q + q) i)) = ∑ i, w i := by
  intro w b c
  have hlen : h.1.val.toList.length = 0 :=
    (renormalizedVertexBBF_residual_degree h.1.property h.2.val).1
  have he (v : Fin (q - h.1.val.toList.length) ↪ Fin q) (f : Fin q → ℕ) :
      (∑ i, f (v i)) = ∑ i, f i := by
    apply (Equiv.ofBijective v _).sum_comp f
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨v.injective, by simp only [Fintype.card_fin, hlen, Nat.sub_zero]⟩
  rw [he _ b, he _ c, Fin.sum_univ_add]
  congr 1
  exact (Fin.sum_univ_add (fun i : Fin (q + q) => w (Fin.castAdd n i))).symm

/-- At a complete inherited unary label the ordinary Gram minor pays
the contracted jet orders. Its retained fields and source positions are
contained in the predecessor cover. -/
theorem Item5CenteredAddress.weighted_wickFactor_positiveUnary_le
    {D : KernelChart} {q n j : ℕ} {e : SourceWord}
    {a : GaussianOccurrenceFamily (Fin 1) (q + q + n)}
    (addr : Item5CenteredAddress a e) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    {g : JetKernelOneStepPairingData D.p} {κ s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ) (hκ : 0 ≤ κ)
    (l : Fin n → JetLeg) (x : Fin n → Pt)
    (hm : addr.2.2.2.2 = .inl 0) (hc : addr.2.2.2.1 0 (Finset.mem_univ 0) = .regular) :
    let slot := addr.childSlot l x 0
    let B := ‖jetKernelOneStepDatumNormalization a‖ *
      (cΓ * s) ^ q * ‖(1 + KernelChart.z H)⁻¹ ^ (slot.degree / 2)‖
    (s / 2) ^ jetWordOrder l *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e.get)))) *
      (‖addr.wickFactor (D := D) H H Γ Γ mask g.value g.value l x‖ *
        ‖(1 + KernelChart.z H)⁻¹ ^ (slot.degree / 2)‖) ≤
      B * (s ^ jetWordOrder slot.legs *
        Real.exp (κ * wickSpatialLength
          (wickSpatialSites s (Fin.append slot.positions (anchor ∘ slot.word.get))))) := by
  intro slot B
  let z := jetKernelOneStepOccurrences addr.2.2.1 l x
  let h := addr.2.1
  let b (i : Fin q) := z (Fin.castAdd n (Fin.castAdd q i))
  let c (i : Fin q) := z (Fin.castAdd n (Fin.natAdd q i))
  let J := (∏ i, s ^ (b (contractionResidualBlack h.2.val i)).1.2.order) *
    ∏ i, s ^ (c (contractionResidualWhite h.2.val i)).1.2.order
  let V := ‖(1 + KernelChart.z H)⁻¹ ^ (slot.degree / 2)‖
  let W := ‖addr.wickFactor (D := D) H H Γ Γ mask g.value g.value l x‖
  let O := (s / 2) ^ jetWordOrder l *
    Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e.get))))
  let I := s ^ jetWordOrder slot.legs * Real.exp (κ * wickSpatialLength
    (wickSpatialSites s (Fin.append slot.positions (anchor ∘ slot.word.get))))
  have hcover : wickSpatialSites s (Fin.append x (anchor ∘ e.get)) ⊆
      wickSpatialSites s (Fin.append slot.positions (anchor ∘ slot.word.get)) := by
    have he : slot.word = e := subword_unary e addr.1
    have hd : slot.degree = (a.words 0).length := rfl
    have hget (u v : SourceWord) (huv : u = v) (i : Fin v.length) :
        u.get (Fin.cast (congrArg List.length huv.symm) i) = v.get i := by
      subst v
      rfl
    have hpos (i : Fin n) : z (Fin.natAdd (q + q) i) = (l i, x i) := by
      simp only [z, jetKernelOneStepOccurrences, Fin.append_right]
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    cases i using Fin.addCases with
    | left i =>
      let k := (item5UnarySlots a).symm (Fin.natAdd (q + q) i)
      refine Finset.mem_image.mpr ⟨Fin.castAdd slot.word.length (Fin.cast hd.symm k),
        Finset.mem_univ _, ?_⟩
      rw [Fin.append_left, Fin.append_left]
      change s • rgIntegerDisplacement (z ((item5UnarySlots a) k)).2 = _
      rw [Equiv.apply_symm_apply, hpos]
    | right i =>
      rw [Fin.append_right]
      refine Finset.mem_image.mpr ⟨Fin.natAdd slot.degree (Fin.cast (congrArg List.length he.symm) i),
        Finset.mem_univ _, ?_⟩
      rw [Fin.append_right]
      exact congrArg (fun u => s • rgIntegerDisplacement (anchor u))
        (hget _ _ he i)
  have hJ : s ^ jetWordOrder l * J = s ^ jetWordOrder slot.legs := by
    have hf (i : Fin n) : (z (Fin.natAdd (q + q) i)).1 = l i := by
      simp only [z, jetKernelOneStepOccurrences, Fin.append_right]
    have hsum := unary_jetOrder a h z
    dsimp only at hsum
    simp only [hf] at hsum
    simp only [J, Finset.prod_pow_eq_pow_sum, ← pow_add, jetWordOrder]
    congr 1
    rw [add_comm, hsum]
    exact ((item5UnarySlots a).sum_comp (fun i => (z i).1.2.order)).symm
  have hJ₁ : (s / 2) ^ jetWordOrder l * J ≤ s ^ jetWordOrder slot.legs := by
    rw [← hJ]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity [S.scale_pos]) (by linarith [S.scale_pos]) _)
      (by dsimp only [J]; positivity [S.scale_pos])
  have hW : W ≤ ‖jetKernelOneStepDatumNormalization a‖ * ((cΓ * s) ^ q * J) :=
    addr.norm_wickFactor_inheritedUnary_le H Γ mask S l x hm hc
  have hB : 0 ≤ B := by dsimp only [B]; positivity [S.scale_pos, S.gram_pos]
  have hweight : O * (W * V) ≤ B * I := by
    calc
      _ ≤ O * (‖jetKernelOneStepDatumNormalization a‖ * ((cΓ * s) ^ q * J) * V) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW (norm_nonneg _)) (by dsimp only [O]; positivity [S.scale_pos])
      _ = B * (((s / 2) ^ jetWordOrder l * J) *
            Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e.get))))) := by
        dsimp only [O, B, V]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul hJ₁ (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (wickSpatialLength_mono hcover) hκ))
          (Real.exp_nonneg _) (pow_nonneg S.scale_pos.le _)) hB
  exact hweight

/-- For a fixed complete unary label, use the actual inherited child on the
same cutoff. The retained fields and every source occurrence lie in the
child cover. There is no parent displacement or difference Gram bound. -/
theorem Item5CenteredAddress.cutoffMass_positiveUnary_le
    {D : KernelChart} {q n j : ℕ} {e : SourceWord}
    {a : GaussianOccurrenceFamily (Fin 1) (q + q + n)}
    (addr : Item5CenteredAddress a e) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    {g : JetKernelOneStepPairingData D.p} {κ s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ) (hκ : 0 ≤ κ)
    (l : Fin n → JetLeg) (x : Fin n → Pt)
    (old new marked : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (hm : addr.2.2.2.2 = .inl 0) (hc : addr.2.2.2.1 0 (Finset.mem_univ 0) = .regular) :
    let slot := addr.childSlot l x 0
    let B := ‖jetKernelOneStepDatumNormalization a‖ *
      (cΓ * s) ^ q * ‖(1 + KernelChart.z H)⁻¹ ^ (slot.degree / 2)‖
    ENNReal.ofReal ((s / 2) ^ jetWordOrder l *
      Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e.get))))) *
      (addr.addressChildren (D := D) H H Γ Γ mask g.value g.value l x old new marked).cutoffMass F w ≤
      ENNReal.ofReal B *
        (if mask 0 slot.legs then ENNReal.ofReal (s ^ jetWordOrder slot.legs *
          Real.exp (κ * wickSpatialLength
            (wickSpatialSites s (Fin.append slot.positions (anchor ∘ slot.word.get))))) *
              (marked slot).cutoffMass F w else 0) := by
  intro slot B
  rw [addr.cutoffMass_inheritedUnary H Γ mask g.value l x old new marked F w hm hc]
  change ENNReal.ofReal _ * (‖addr.wickFactor (D := D) H H Γ Γ mask g.value g.value l x‖ₑ *
    (if mask 0 slot.legs then ‖(1 + KernelChart.z H)⁻¹ ^ (slot.degree / 2)‖ₑ *
      (marked slot).cutoffMass F w else 0)) ≤ _
  by_cases hMask : mask 0 slot.legs
  · simp only [hMask, ite_true, ← ofReal_norm]
    let V := ‖(1 + KernelChart.z H)⁻¹ ^ (slot.degree / 2)‖
    let W := ‖addr.wickFactor (D := D) H H Γ Γ mask g.value g.value l x‖
    let O := (s / 2) ^ jetWordOrder l *
      Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e.get))))
    let I := s ^ jetWordOrder slot.legs * Real.exp (κ * wickSpatialLength
      (wickSpatialSites s (Fin.append slot.positions (anchor ∘ slot.word.get))))
    let R := (marked slot).cutoffMass F w
    have hO : 0 ≤ O := by dsimp only [O]; positivity [S.scale_pos]
    have hB : 0 ≤ B := by dsimp only [B]; positivity [S.scale_pos, S.gram_pos]
    have hweight : O * (W * V) ≤ B * I :=
      addr.weighted_wickFactor_positiveUnary_le H Γ mask S hκ l x hm hc
    change ENNReal.ofReal O * (ENNReal.ofReal W * (ENNReal.ofReal V * R)) ≤
      ENNReal.ofReal B * (ENNReal.ofReal I * R)
    calc
      _ = ENNReal.ofReal (O * (W * V)) * R := by
        rw [ENNReal.ofReal_mul hO, ENNReal.ofReal_mul (norm_nonneg _)]
        dsimp only [W]
        ac_rfl
      _ ≤ ENNReal.ofReal (B * I) * R := mul_le_mul_left (ENNReal.ofReal_le_ofReal hweight) _
      _ = _ := by rw [ENNReal.ofReal_mul hB, mul_assoc]
  · simp only [hMask, ite_false, mul_zero, le_refl]

end TiltedIsing.Impl.RG.Packet3
