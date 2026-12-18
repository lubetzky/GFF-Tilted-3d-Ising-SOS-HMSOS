-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryCovarianceWeightedProbe
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryCovarianceFibre

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryCovarianceFibre
import Mathlib.Tactic

/-! # The positive-source unary covariance envelope on the original cutoff -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

variable {D : KernelChart}

private theorem Env.comp_embedding {P I J : Type} {row : P → J → ENNReal} {cap : ENNReal}
    (h : Env row cap) (e : I ↪ J) : Env (fun u i => row u (e i)) cap := by
  obtain ⟨B, hB, hsum⟩ := h
  exact ⟨B ∘ e, fun u i => hB u (e i), (ENNReal.tsum_comp_le_tsum_of_injective e.injective B).trans hsum⟩

/-- The original cofactor rows on a common cutoff are dominated by their
new-side predecessor envelope. The same weight is evaluated on the
original tag and segment data at all anchors. -/
theorem sourceWickUnary_covariance_env_of_budget
    (X Y : Item5PrescribedExpansion D) (j m : ℕ) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    {κ b c₁ cΓ M d U activity : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b)
    (hX : D.item5ShellControl j (X.oldPair j) κ c₁ cΓ M)
    (hY : D.item5ShellControl j (Y.oldPair j) κ c₁ cΓ M)
    (hXY : X.RelativePairing Y j κ c₁ cΓ M d)
    (hζX : 1 + (X.history j).2 ≠ 0) (hζY : 1 + (Y.history j).2 ≠ 0)
    (hd : 0 ≤ d) (hM : 0 ≤ M) (hΓ : 0 < cΓ) (hU : 1 ≤ U)
    (hUX : ‖1 + (X.history j).2‖ ≤ U) (hUY : ‖1 + (Y.history j).2‖ ≤ U)
    (hact : ‖1 + (Y.history j).2‖ * d + ‖(Y.history j).2 - (X.history j).2‖ ≤ activity)
    (hr : 1 / Real.sqrt (2 * ‖1 + (Y.history j).2‖) +
      Real.sqrt (4 * (U * cΓ / ‖1 + (Y.history j).2‖)) / b ≤ 4 / 5)
    {cap : ENNReal} :
    open Classical in
    let P := X.toPrimitive
    let Q := Y.toPrimitive
    let R := Q.addressRemainder j
    let A := P.sourceWickAddresses Q j true
    let T := D.item5PositiveAddressTransport
    let s := infraredScale D.shell j
    let ζ := 1 + (Y.history j).2
    let c := U * cΓ / ‖ζ‖
    Env (item5RelativeOccurrenceRow R (T.remainder Q j m) F w κ b s s) cap →
    Env (fun u (v : Σ r : Item5RelativeSourceSlot m, (A (r.atAnchor 0)).Ix) =>
      if P.sourceWickMarkKind Q j true (v.1.atAnchor 0) v.2 ≠ .child then
        item5RelativeOccurrenceRow A (T.wick P Q j true m)
          F w κ b s (infraredScale D.shell (j + 1)) u v else 0)
      (ENNReal.ofReal activity * ENNReal.ofReal
        ((2 : ℝ)⁻¹ ^ (m + 1) * (4 * jetKernelOneStepSelfConstant * (4 * c) / b ^ 2)) * cap) := by
  classical
  intro P Q R A T s ζ c h
  let B := Item5UnaryCofactorProbeLabel D m
  let L := Item5UnaryCofactorExteriorLabel m
  let I := Item5UnaryCofactorRelativeIndex m R
  let J := Item5PrimitivePrefix.UnaryCofactorCutoffColumn P Q j m
  let G := Item5UnaryCofactorProbeLabel.exteriorEquiv D m
  let C (l : L) := (R (l.1.predecessor.atAnchor 0)).Ix
  let B' (k : B) := P.fieldMarksChildIx Q j (P.addressRemainder j) R
    (P.addressRemainderChange Q j) ((k.1.atAnchor 0).exteriorProbe D k.2.1).slot k.2.2.address
  choose E hE using fun k : B =>
    X.exists_unaryCofactor_cutoffColumn_le_of_budget Y j m hκ hb hX hY hXY
      hζX hζY hd hM hΓ hU hUX hUY hact k
  let E₁ : J ≃ Σ k : B, (B' k) :=
    ⟨fun v => ⟨⟨v.1, v.2.1, v.2.2.1⟩, v.2.2.2⟩, fun v => ⟨v.1.1, v.1.2.1, v.1.2.2, v.2⟩,
      fun ⟨_, _, _, _⟩ => rfl, fun ⟨⟨_, _, _⟩, _⟩ => rfl⟩
  let E₃ : I ≃ Σ l : L, C l :=
    ⟨fun v => ⟨⟨v.1.1, v.2⟩, v.1.2⟩, fun v => ⟨⟨v.1.1, v.2⟩, v.1.2⟩,
      fun ⟨⟨_, _⟩, _, _⟩ => rfl, fun ⟨⟨_, _, _⟩, _⟩ => rfl⟩
  obtain ⟨f₀, hf₀, hfp⟩ := Item5PrimitivePrefix.sigma_recursive_embedding G (B := B') (C := C) E
  let f : I ↪ J := (E₃.toEmbedding.trans f₀).trans E₁.symm.toEmbedding
  let row (u : Pt) (v : J) :=
    item5RelativeOccurrenceRow A (T.wick P Q j true m) F w κ b s (s / 2) u v.original
  let bound (u : Pt) (o : Item5PositiveUnaryColumnIndex m R) :=
    if o.1.datum.mask 0 (o.2.2.1 ∘ Fin.cast (o.1.datum.length 0)) then
      ENNReal.ofReal activity * item5PositiveUnaryColumnWeight o.1 (m + 1) ζ b c *
        item5RelativeOccurrenceRow R (T.remainder Q j m) F w κ b s s u o.predecessor else 0
  let out (u : Pt) (v : Item5UnaryCofactorColumn m R) := bound u v.1
  have hc : 0 ≤ c := by unfold c; positivity
  have hen := item5_unaryCofactorExterior_env
    (item5_unaryCofactorColumn_env_of_le (out := out) h ζ hb hc hr (fun _ _ => le_rfl))
  let embed : I ↪ Item5UnaryCofactorExteriorIndex m R :=
    ⟨Item5UnaryCofactorRelativeIndex.exterior, Item5UnaryCofactorRelativeIndex.exterior_injective⟩
  let total := ENNReal.ofReal activity * ENNReal.ofReal
    ((2 : ℝ)⁻¹ ^ (m + 1) * (4 * jetKernelOneStepSelfConstant * (4 * c) / b ^ 2)) * cap
  have H : Env (fun u v => row u (f v)) total := by
    refine (Env.comp_embedding hen embed).of_le ?_ le_rfl
    let pack : (Σ k : B, C (G k)) ≃ I :=
      (Equiv.sigmaCongr G (fun _ => Equiv.refl _)).trans E₃.symm
    intro u v
    obtain ⟨⟨k, i⟩, rfl⟩ := pack.surjective v
    have he : E₃ (pack ⟨k, i⟩) = ⟨G k, i⟩ := E₃.apply_symm_apply _
    have hv : f (pack ⟨k, i⟩) = E₁.symm ⟨k, E k (.inr i)⟩ :=
      congrArg E₁.symm ((congrArg f₀ he).trans (hfp k i))
    have hm := hE k u F w (.inr i)
    let o := ((G k).1.column (A := R) i).1
    let mask := o.1.datum.mask 0 (o.2.2.1 ∘ Fin.cast (o.1.datum.length 0))
    let price := ENNReal.ofReal activity * item5PositiveUnaryColumnWeight o.1 (m + 1) ζ b c
    let child := item5RelativeOccurrenceRow R (T.remainder Q j m) F w κ b s s u o.predecessor
    let fac : ENNReal := (o.1.datum.external.factorial : ENNReal)⁻¹
    have hraw : row u (E₁.symm ⟨k, E k (.inr i)⟩) ≤ fac * ((if mask then price else 0) * child) := hm
    have hm' : row u (E₁.symm ⟨k, E k (.inr i)⟩) ≤ fac * bound u o :=
      hraw.trans_eq (congrArg (fac * ·) (by rw [ite_mul, zero_mul]))
    let t := embed (pack ⟨k, i⟩)
    have ho : t.1.1 = o := rfl
    refine (congrArg (row u) hv).le.trans (hm'.trans_eq ?_)
    change (o.1.datum.external.factorial : ENNReal)⁻¹ * bound u o =
      (t.1.1.1.datum.external.factorial : ENNReal)⁻¹ * bound u t.1.1
    rw [ho]
  have hJ : Env row total := H.fiber f (fun u v => Item5PrimitivePrefix.row_le_recursive_fibre f (row u) v (by
    rcases hf₀ (E₁ v) with ⟨k, i, hv⟩ | ⟨i, hv⟩
    · left
      have hv' := (E₁.symm_apply_apply v).symm.trans (congrArg E₁.symm hv)
      have hzero := hE k u F w (Sum.inl i)
      have of_local {a c : ENNReal} {α : Type} {f : α → ENNReal}
          (hf : a ≤ c * (Sum.elim (fun _ : Unit => 0) f (.inl i))) : a = 0 := by
        have hz : a ≤ 0 := by simpa only [Sum.elim_inl, mul_zero] using hf
        exact le_antisymm hz zero_le
      have hz : row u (E₁.symm ⟨k, E k (.inl i)⟩) = 0 := by
        with_reducible exact of_local hzero
      exact (congrArg (row u) hv').trans hz
    · right
      refine ⟨E₃.symm i, E₁.injective ?_⟩
      have he : E₁ (f (E₃.symm i)) = f₀ (E₃ (E₃.symm i)) := E₁.apply_symm_apply _
      exact (he.trans (congrArg f₀ (E₃.apply_symm_apply i))).trans hv))
  rw [infraredScale_succ]
  exact P.sourceWickUnary_covariance_env_of_cutoff Q j m F w κ b s (s / 2) _ hJ

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
