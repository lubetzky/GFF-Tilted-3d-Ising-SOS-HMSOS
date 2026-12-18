-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletResidualPin
import TiltedIsing.Impl.RG.InfraredTorusDistance

/-! # The common output chart for the weighted moving ultraviolet error -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical

/-- For fixed exterior colours and with the period of slot zero pinned,
the ordered physical assignments and lifts embed in the all-output
chart. The root quotient position and lifted tail recover every label,
so the sum over assignments charges each chart point at most once
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingSlotChart_weightedMass_le
    (Γ : AddSubgroup HexCoord) {d k m : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex Γ) (hout : Function.Injective out)
    (colour : Fin (k + 1) → Bool)
    (weight : (HexCoord ⧸ Γ) × (Fin k → (HexCoord ⧸ Γ)) → ℝ)
    (hw : ∀ p, 0 ≤ weight p)
    (error : ((Fin m → Γ) × (HexCoord ⧸ Γ)) × (Fin k → HexCoord) → ℂ) :
    let Q := HexCoord ⧸ Γ
    let P := {v : Fin (k + 1) → Fin (2 * d) // ∀ i, (out (v i)).2 = colour i}
    let I := (Fin m → Γ) × {δ : Fin (k + 1) → Γ // δ 0 = 0}
    let pos (v : P) := ((out (v.val 0)).1, fun i => (out (v.val i.succ)).1)
    let chart (p : P × I) : ((Fin m → Γ) × Q) × (Fin k → HexCoord) :=
      ((p.2.1, (pos p.1).1), fun i =>
        infraredTorusImageEquiv Γ ((pos p.1).2 i, 0) + (p.2.2.val i.succ).val)
    let W (x : ((Fin m → Γ) × Q) × (Fin k → HexCoord)) := weight (x.1.2, fun i => ↑(x.2 i))
    Summable (fun x => W x * ‖error x‖) →
    Summable (fun p => weight (pos p.1) * ‖error (chart p)‖) ∧
    (∑' p, weight (pos p.1) * ‖error (chart p)‖) ≤ ∑' x, W x * ‖error x‖ := by
  intro Q P I pos chart W hs
  have hco (p : P × I) (i : Fin k) : (↑((chart p).2 i) : Q) = (pos p.1).2 i := by
    change (↑(infraredTorusImageEquiv Γ ((pos p.1).2 i, 0) + (p.2.2.val i.succ).val) : Q) =
      (pos p.1).2 i
    rw [QuotientAddGroup.mk_add, infraredTorusImageEquiv_quotient,
      (QuotientAddGroup.eq_zero_iff _).mpr (p.2.2.val i.succ).property, add_zero]
  have hW (p : P × I) : W (chart p) = weight (pos p.1) := by
    change weight ((pos p.1).1, fun i => ↑((chart p).2 i)) = _
    rw [show (fun i => (↑((chart p).2 i) : Q)) = (pos p.1).2 from funext (hco p)]
  have hchart : Function.Injective chart := by
    intro p p' he
    have hroot : (pos p.1).1 = (pos p'.1).1 := congrArg (fun z => z.1.2) he
    have htail (i : Fin k) : (pos p.1).2 i = (pos p'.1).2 i := by
      rw [← hco p i, he, hco p' i]
    have hlabel : p.1 = p'.1 := by
      apply Subtype.ext
      funext i
      apply hout
      apply Prod.ext
      · refine Fin.cases hroot (fun j => htail j) i
      · exact (p.1.property i).trans (p'.1.property i).symm
    apply Prod.ext hlabel
    have hinput : p.2.1 = p'.2.1 := congrArg (fun z => z.1.1) he
    apply Prod.ext hinput
    apply Subtype.ext
    funext i
    refine Fin.cases (p.2.2.property.trans p'.2.2.property.symm) (fun j => ?_) i
    apply Subtype.ext
    have htailLift := congrArg (fun z => z.2 j) he
    change infraredTorusImageEquiv Γ ((pos p.1).2 j, 0) + (p.2.2.val j.succ).val =
      infraredTorusImageEquiv Γ ((pos p'.1).2 j, 0) + (p'.2.2.val j.succ).val at htailLift
    rw [htail j] at htailLift
    exact add_left_cancel htailLift
  have hweight : (fun p : P × I => weight (pos p.1) * ‖error (chart p)‖) =
      (fun x => W x * ‖error x‖) ∘ chart :=
    funext (fun p => congrArg (fun w => w * ‖error (chart p)‖) (hW p).symm)
  rw [hweight]
  exact ⟨hs.comp_injective hchart,
    tsum_comp_le_tsum_of_inj hs (fun x => mul_nonneg (hw _) (norm_nonneg _)) hchart⟩

end TiltedIsing.Impl.Transfer
