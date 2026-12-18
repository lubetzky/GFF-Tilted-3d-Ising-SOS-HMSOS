-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnarySum
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnaryWick

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkGeometry
import Mathlib.Tactic

/-! # Absolute mass at a fixed inherited unary Wick datum -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem unaryResidual_jetOrder {q n : ℕ}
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
    refine (Equiv.ofBijective v ?_).sum_comp f
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨v.injective, ?_⟩
    simp only [Fintype.card_fin, hlen, Nat.sub_zero]
  rw [he _ b, he _ c, Fin.sum_univ_add]
  congr 1
  exact (Fin.sum_univ_add (fun i : Fin (q + q) => w (Fin.castAdd n i))).symm

private theorem unarySlot_cast {m n : ℕ} (h : m = n)
    (l : Fin m → JetLeg) (x : Fin m → Pt) :
    Item5RemainderSlot.mk [] m l x =
      ⟨[], n, l ∘ Fin.cast h.symm, x ∘ Fin.cast h.symm⟩ := by
  cases h
  rfl

/-- The full pinned position and complete label sum of an actual
inherited unary mark is controlled by its allocated predecessor
slices. This is before enumerating canonical colors and field
selections. The entire absolute mass is on the common cutoff. -/
theorem Item5PrimitivePrefix.addressRemainderChange_unary_wickMass
    {D : KernelChart} (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (F : Item5Cutoff) {κ s c₁ cΓ : ℝ} (hκ : 0 ≤ κ) (τ : ℝ)
    (keep : List (Option ℕ) → Prop)
    {q n d : ℕ} (a : GaussianOccurrenceFamily (Fin 1) (q + q + n))
    (hd : (a.words 0).length = d + 1) (h : ChannelIx a) (pin : Fin n)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    {g : JetKernelOneStepPairingData D.p} (S : JetKernelTreeShellControl g κ s c₁ cΓ) :
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let A (r : Item5OrdinaryRow) := (X.addressRemainderChange Y j r.slot).cutoffMass F w
    let adj (z : Fin (q + q + n) → JetLeg × Pt) : Item5CenteredAddress a [] :=
      ⟨fun i => i.elim0, h, fun i => z (Fin.castAdd n i), fun _ _ => .regular, .inl 0⟩
    let B := ‖jetKernelOneStepDatumNormalization a‖ *
      (cΓ * s) ^ q * ‖(1 + KernelChart.z H)⁻¹ ^ ((d + 1) / 2)‖
    (∑' z : {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) pin)).2 = 0},
      let l := fun i : Fin n => (z.val (Fin.natAdd (q + q) i)).1
      let x := fun i : Fin n => (z.val (Fin.natAdd (q + q) i)).2
      ENNReal.ofReal ((s / 2) ^ jetWordOrder l *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s x))) *
        ((adj z.val).addressChildren (D := D) H H Γ Γ mask g.value g.value l x
          (X.addressRemainder j) (Y.addressRemainder j)
          (X.addressRemainderChange Y j)).cutoffMass F w) ≤
      ENNReal.ofReal B * ∑' l : Fin (d + 1) → JetLeg,
        if mask 0 (l ∘ Fin.cast hd) then Item5OrdinaryRow.slice A κ s l else 0 := by
  classical
  intro w A adj B
  let e := (Fin.castOrderIso hd.symm).toEquiv.trans (item5UnarySlots a)
  rw [← X.addressRemainderChange_unary_positions Y j F κ s τ keep a hd pin
    (fun l => mask 0 (l ∘ Fin.cast hd)), ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro z
  let l := fun i : Fin n => (z.val (Fin.natAdd (q + q) i)).1
  let x := fun i : Fin n => (z.val (Fin.natAdd (q + q) i)).2
  let L := fun i => (z.val (e i)).1
  let P := fun i => (z.val (e i)).2
  let addr := adj z.val
  let u := Item5RemainderSlot.mk [] (a.words 0).length
    (fun i => (z.val ((a.words 0).get i)).1) (fun i => (z.val ((a.words 0).get i)).2)
  have hz : jetKernelOneStepOccurrences addr.2.2.1 l x = z.val := by
    funext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · rw [jetKernelOneStepOccurrences, Fin.append_left]
    · rw [jetKernelOneStepOccurrences, Fin.append_right]
  have he (i : Fin (a.words 0).length) : e (Fin.cast hd i) = (a.words 0).get i := by
    change (item5UnarySlots a) (Fin.cast hd.symm (Fin.cast hd i)) = _
    rw [Fin.cast_cast, Fin.cast_eq_self]
    rfl
  have hslot : addr.childSlot l x 0 = u := by
    unfold Item5CenteredAddress.childSlot
    rw [hz]
    rfl
  have hleg : u.legs = L ∘ Fin.cast hd := by
    change (fun i : Fin (a.words 0).length => (z.val ((a.words 0).get i)).1) = _
    funext i
    exact congrArg (fun t => (z.val t).1) (he i).symm
  have hu : u = ⟨[], d + 1, L, P⟩ := by
    exact unarySlot_cast hd _ _
  have hm : addr.2.2.2.2 = .inl 0 := rfl
  have hc : addr.2.2.2.1 0 (Finset.mem_univ 0) = .regular := rfl
  change ENNReal.ofReal ((s / 2) ^ jetWordOrder l *
    Real.exp (κ * wickSpatialLength (wickSpatialSites s x))) * _ ≤ _
  have hMask :
      mask 0 (addr.childSlot l x 0).legs ↔ mask 0 (L ∘ Fin.cast hd) := by
    change mask 0 (fun i => (jetKernelOneStepOccurrences addr.2.2.1 l x ((a.words 0).get i)).1) ↔ _
    rw [hz]
    exact iff_of_eq (congrArg (mask 0) hleg)
  rw [addr.cutoffMass_inheritedUnary H Γ mask g.value l x _ _ _ F w hm hc, hMask]
  change _ ≤ ENNReal.ofReal B * (if mask 0 (L ∘ Fin.cast hd) then _ else 0)
  by_cases hm₀ : mask 0 (L ∘ Fin.cast hd)
  · simp only [hm₀, ite_true]
    rw [hslot, hu]
    have hspace : Real.exp (κ * wickSpatialLength (wickSpatialSites s x)) ≤
        Real.exp (κ * wickSpatialLength (wickSpatialSites s P)) := by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ hκ
      apply wickSpatialLength_mono
      intro y hy
      obtain ⟨i, _, he⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨e.symm (Fin.natAdd (q + q) i), Finset.mem_univ _, by
        simpa only [P, x, e.apply_symm_apply] using he⟩
    let b (i : Fin q) := z.val (Fin.castAdd n (Fin.castAdd q i))
    let c (i : Fin q) := z.val (Fin.castAdd n (Fin.natAdd q i))
    let Js := (∏ i, s ^ (b (contractionResidualBlack h.2.val i)).1.2.order) *
      ∏ i, s ^ (c (contractionResidualWhite h.2.val i)).1.2.order
    have hJ : s ^ jetWordOrder l * Js = s ^ jetWordOrder L := by
      have hsum := unaryResidual_jetOrder a h z.val
      dsimp only at hsum
      simp only [Js, Finset.prod_pow_eq_pow_sum, ← pow_add, jetWordOrder]
      congr 1
      rw [add_comm, hsum]
      exact (e.sum_comp (fun i => (z.val i).1.2.order)).symm
    have hW := addr.norm_wickFactor_inheritedUnary_le H Γ mask S l x hm hc
    dsimp only at hW
    rw [hz] at hW
    have hJ₁ : (s / 2) ^ jetWordOrder l * Js ≤ s ^ jetWordOrder L := by
      rw [← hJ]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity [S.scale_pos]) (by linarith [S.scale_pos]) _)
        (by dsimp only [Js]; positivity [S.scale_pos])
    let O := (s / 2) ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x))
    let I := s ^ jetWordOrder L * Real.exp (κ * wickSpatialLength (wickSpatialSites s P))
    let W := ‖addr.wickFactor (D := D) H H Γ Γ mask g.value g.value l x‖
    let V := ‖(1 + KernelChart.z H)⁻¹ ^ ((d + 1) / 2)‖
    let R := (X.addressRemainderChange Y j ⟨[], d + 1, L, P⟩).cutoffMass F w
    have hO : 0 ≤ O := mul_nonneg (pow_nonneg (by positivity [S.scale_pos]) _) (Real.exp_nonneg _)
    have hB : 0 ≤ B := by dsimp only [B]; positivity [S.scale_pos, S.gram_pos]
    have hr : O * (W * V) ≤ B * I := by
      calc
        _ ≤ O * (‖jetKernelOneStepDatumNormalization a‖ * ((cΓ * s) ^ q * Js) * V) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW (norm_nonneg _)) hO
        _ = B * (((s / 2) ^ jetWordOrder l * Js) *
            Real.exp (κ * wickSpatialLength (wickSpatialSites s x))) := by
          dsimp only [O, B, V]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hJ₁ hspace
          (Real.exp_nonneg _) (by positivity [S.scale_pos])) hB
    simp only [← ofReal_norm]
    change ENNReal.ofReal O * (ENNReal.ofReal W * (ENNReal.ofReal V * R)) ≤
      ENNReal.ofReal B * (ENNReal.ofReal I * R)
    calc
      _ = ENNReal.ofReal (O * (W * V)) * R := by
        rw [ENNReal.ofReal_mul hO, ENNReal.ofReal_mul (norm_nonneg _)]
        dsimp only [W]
        ac_rfl
      _ ≤ ENNReal.ofReal (B * I) * R := mul_le_mul_left (ENNReal.ofReal_le_ofReal hr) _
      _ = _ := by rw [ENNReal.ofReal_mul hB, mul_assoc]
  · simp only [hm₀, ite_false, mul_zero, le_refl]

end TiltedIsing.Impl.RG.Packet3
