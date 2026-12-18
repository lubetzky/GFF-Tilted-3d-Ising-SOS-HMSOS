-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFDatum
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellImageReindex
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellQuotientPins
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellSourceImageMass
import Mathlib.Tactic

/-! # Reading the source-image estimate in common lifted coordinates -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- On the nonprincipal part of the signed common-lift history, a
marked child is evaluated at the absolute lift before its tree period
is added. The tree is evaluated after adding every period, and the
outgoing quotient remains fixed. This also transports the absolute
mass, so the pinned source-image estimate can be used on the original
signed row (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_sourceImage_readout
    {V : Type*} [Fintype V] [LinearOrder V] (Γ : AddSubgroup (ℤ × ℤ))
    (pins : Finset V) (root : V) (hroot : root ∈ pins)
    {n : ℕ} (a : GaussianOccurrenceFamily V n) (y : Fin n → ℤ × ℤ)
    (U S : (i : V) → (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (hU : ∀ i z t, U i (fun j => z j + t) = U i z) (coeff : ℂ)
    (tree : (Fin n → ℤ × ℤ) → ℂ) (quotient : (V → Q[Γ]) → ℂ)
    (weight : (Fin n → Q[Γ]) → ℝ) :
    let endpoint (x : Fin n → ℤ × ℤ) := coeff * ∏ i,
      (if i ∈ pins then S i else U i) (fun j => x ((a.words i).get j))
    let X := V → ℤ × ℤ
    let P := Σ u : pins → ℤ × ℤ, {x : V → Q[Γ] // ∀ v : pins, x v.val = u v}
    let I := {η : V → Γ // η root = 0}
    let D := {δ : V → Γ // δ root = 0 ∧ ∀ i ∉ pins, δ i = 0}
    let base (p : P) (i : V) :=
      if hi : i ∈ pins then p.1 ⟨i, hi⟩ else infraredTorusImageEquiv Γ (p.2.val i, 0)
    let lifted (x : X) (j : Fin n) := y j + x (a.owner j)
    let eval (z : X × D) :=
      if ∃ i ∈ pins, z.2.val i ≠ 0 then
        endpoint (fun j => lifted z.1 j - (z.2.val (a.owner j)).val) *
          tree (lifted z.1) * quotient (fun i => (z.1 i : Q[Γ]))
      else 0
    let row (p : P × I) :=
      if ∃ i ∈ pins, p.2.val i ≠ 0 then
        endpoint (lifted (base p.1)) *
          tree (fun j => lifted (base p.1) j + (p.2.val (a.owner j)).val) * quotient p.1.2.val
      else 0
    (∑' p, row p) = ∑' z, eval z ∧
      (let onPinned (p : P × I) := weight (fun j => (lifted (base p.1) j : Q[Γ])) * ‖row p‖
       let onLift (z : X × D) := weight (fun j => (lifted z.1 j : Q[Γ])) * ‖eval z‖
       (Summable onPinned ↔ Summable onLift) ∧ (∑' p, onPinned p) = ∑' z, onLift z) := by
  classical
  intro endpoint X P I D base lifted eval row
  let E := hmsosSampledShell_outgoingImageAnchorsEquiv Γ pins root hroot
  have hpos (p : P × I) (i : V) :
      (E p).1 i = base p.1 i + (p.2.val i).val := rfl
  have himage (p : P × I) (i : V) :
      (E p).2.val i = if i ∈ pins then p.2.val i else 0 := rfl
  have hbase (p : P) (i : V) : (base p i : Q[Γ]) = p.2.val i := by
    by_cases h : i ∈ pins
    · simpa only [base, dite_eq_left h] using (p.2.property ⟨i, h⟩).symm
    · rw [show base p i = infraredTorusImageEquiv Γ (p.2.val i, 0) by simp only [base, dite_eq_right h]]
      exact infraredTorusImageEquiv_quotient Γ _ _
  have hq (p : P × I) (i : V) : ((E p).1 i : Q[Γ]) = p.1.2.val i := by
    rw [hpos, QuotientAddGroup.mk_add, hbase, (QuotientAddGroup.eq_zero_iff _).2
      (p.2.val i).property, add_zero]
  have hflag (p : P × I) :
      (∃ i ∈ pins, (E p).2.val i ≠ 0) ↔ ∃ i ∈ pins, p.2.val i ≠ 0 := by
    constructor <;> rintro ⟨i, hi, h⟩ <;> refine ⟨i, hi, ?_⟩
    · simpa only [himage, ite_eq_left hi] using h
    · simpa only [himage, ite_eq_left hi] using h
  have htree (p : P × I) (j : Fin n) :
      lifted (E p).1 j = lifted (base p.1) j + (p.2.val (a.owner j)).val := by
    simp only [lifted, hpos, add_assoc]
  have hendpoint (p : P × I) :
      endpoint (fun j => lifted (E p).1 j - ((E p).2.val (a.owner j)).val) =
        endpoint (lifted (base p.1)) := by
    dsimp only [endpoint]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    have ho (j : Fin (a.words i).length) :
        a.owner ((a.words i).get j) = i := a.support i _ (List.get_mem _ _)
    simp_rw [htree, ho, himage]
    by_cases hi : i ∈ pins
    · simp only [ite_eq_left hi, add_sub_cancel_right]
    · simpa only [ite_eq_right hi, ZeroMemClass.coe_zero, sub_zero] using
        hU i (fun j => lifted (base p.1) ((a.words i).get j)) (p.2.val i).val
  have he (p : P × I) : eval (E p) = row p := by
    dsimp only [eval, row]
    by_cases hb : ∃ i ∈ pins, p.2.val i ≠ 0
    · rw [ite_eq_left ((hflag p).2 hb), ite_eq_left hb, hendpoint, funext (htree p), funext (hq p)]
    · rw [ite_eq_right (fun h => hb ((hflag p).1 h)), ite_eq_right hb]
  have hw (p : P × I) :
      (fun j => (lifted (E p).1 j : Q[Γ])) =
        fun j => (lifted (base p.1) j : Q[Γ]) := by
    funext j
    rw [htree, QuotientAddGroup.mk_add,
      (QuotientAddGroup.eq_zero_iff _).2 (p.2.val (a.owner j)).property, add_zero]
  refine ⟨(tsum_congr (fun p => (he p).symm)).trans (E.tsum_eq eval), ?_⟩
  intro onPinned onLift
  have hmass (p : P × I) : onPinned p = onLift (E p) := by
    dsimp only [onPinned, onLift]
    rw [he, hw]
  refine ⟨?_, (tsum_congr hmass).trans (E.tsum_eq onLift)⟩
  have hcomp : onPinned = onLift ∘ E := funext hmass
  rw [hcomp]
  exact E.summable_iff

end TiltedIsing.Impl.Transfer

end
