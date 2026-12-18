-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTransferStatement
import Mathlib.Tactic

/-! # Coefficient extraction from the corrected mass -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Lozenge Packet3 Weak51
open scoped ENNReal NNReal

namespace Packet8NativeTrajectoryAt

variable {F : Weak51.Family} {β x y : ℝ}
  {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
  {w : LiquidHoneycombWeights} {d : ℝ}
variable (T : Packet8NativeTrajectoryAt hb hx w d)

/-- One supported coefficient of the corrected source is bounded by the
corresponding summand the rooted mass. -/
theorem correctedSource_massTerm_le_of_P188
    {a c K : P188.Pos} {r ρ : ℝ≥0}
    (h : P188.Corrected T a c K r) (hρ : ρ ≤ r)
    {n m : ℕ} (hn : 0 < n) (z : Fin n → JetLeg × Pt)
    (e : Fin m → CoefficientRgEdge) (root : FieldOccurrence)
    (hroot : root ∈ firstBulkSourceMarkedSupport
      (Finset.univ.image
        (initialEndpoint_originalTuple (fun i => (z i).1.1) (fun i => -(z i).2)))
      (P188.counts e)) :
    ENNReal.ofReal
        (‖T.correctedSource (List.ofFn e) n (fun i => (z i).1) (fun i => (z i).2)‖ *
          c.val ^ n / n.factorial * (ρ : ℝ) ^ m *
          Real.exp (a.val * anchoredTreeLength
            (firstBulkSourceMarkedSupport
              (Finset.univ.image
                (initialEndpoint_originalTuple (fun i => (z i).1.1) (fun i => -(z i).2)))
              (P188.counts e)))) ≤
      ENNReal.ofReal (K.val * (d + (ρ : ℝ))) := by
  classical
  let S := firstBulkSourceMarkedSupport
    (Finset.univ.image
      (initialEndpoint_originalTuple (fun i => (z i).1.1) (fun i => -(z i).2)))
    (P188.counts e)
  let term (n' m' : ℕ) (z' : Fin n' → JetLeg × Pt)
      (e' : Fin m' → CoefficientRgEdge) : ℝ≥0∞ :=
    let S' := firstBulkSourceMarkedSupport
      (Finset.univ.image
        (initialEndpoint_originalTuple (fun i => (z' i).1.1) (fun i => -(z' i).2)))
      (P188.counts e')
    let v := if n' = 0 then P188.uv T e' else
      T.correctedSource (List.ofFn e') n' (fun i => (z' i).1) (fun i => (z' i).2)
    if root ∈ S' then ENNReal.ofReal
      (‖v‖ * c.val ^ n' / n'.factorial * (ρ : ℝ) ^ m' *
        Real.exp (a.val * anchoredTreeLength S')) else 0
  have hterm :
      ENNReal.ofReal (‖T.correctedSource (List.ofFn e) n
          (fun i => (z i).1) (fun i => (z i).2)‖ *
          c.val ^ n / n.factorial * (ρ : ℝ) ^ m *
          Real.exp (a.val * anchoredTreeLength S)) ≤
        P188.mass T a c ρ := by
    unfold P188.mass
    refine le_iSup_of_le root ?_
    have h₁ := ENNReal.le_tsum (f := fun n' =>
      ∑' m', ∑' z' : Fin n' → JetLeg × Pt, ∑' e' : Fin m' → CoefficientRgEdge,
        term n' m' z' e') n
    have h₂ := ENNReal.le_tsum (f := fun m' =>
      ∑' z' : Fin n → JetLeg × Pt, ∑' e' : Fin m' → CoefficientRgEdge,
        term n m' z' e') m
    have h₃ := ENNReal.le_tsum (f := fun z' =>
      ∑' e' : Fin m → CoefficientRgEdge, term n m z' e') z
    have h₄ := ENNReal.le_tsum (f := fun e' : Fin m → CoefficientRgEdge =>
      term n m z e') e
    have hsum := h₄.trans (h₃.trans (h₂.trans h₁))
    simpa [term, S, hn.ne', hroot] using hsum
  simpa only [S] using hterm.trans (h.1 ρ hρ)

/-- The full based UV coefficient, including the connected correction, is
bounded by its rooted summand the corrected mass. -/
theorem uv_massTerm_le_of_P188
    {a c K : P188.Pos} {r ρ : ℝ≥0}
    (h : P188.Corrected T a c K r) (hρ : ρ ≤ r)
    {m : ℕ} (e : Fin m → CoefficientRgEdge) (root : FieldOccurrence)
    (hroot : root ∈ firstBulkSourceMarkedSupport ∅ (P188.counts e)) :
    ENNReal.ofReal
        (‖P188.uv T e‖ * (ρ : ℝ) ^ m *
          Real.exp (a.val * anchoredTreeLength
            (firstBulkSourceMarkedSupport ∅ (P188.counts e)))) ≤
      ENNReal.ofReal (K.val * (d + (ρ : ℝ))) := by
  classical
  let S := firstBulkSourceMarkedSupport ∅ (P188.counts e)
  let term (n' m' : ℕ) (z' : Fin n' → JetLeg × Pt)
      (e' : Fin m' → CoefficientRgEdge) : ℝ≥0∞ :=
    let S' := firstBulkSourceMarkedSupport
      (Finset.univ.image
        (initialEndpoint_originalTuple (fun i => (z' i).1.1) (fun i => -(z' i).2)))
      (P188.counts e')
    let v := if n' = 0 then P188.uv T e' else
      T.correctedSource (List.ofFn e') n' (fun i => (z' i).1) (fun i => (z' i).2)
    if root ∈ S' then ENNReal.ofReal
      (‖v‖ * c.val ^ n' / n'.factorial * (ρ : ℝ) ^ m' *
        Real.exp (a.val * anchoredTreeLength S')) else 0
  let z₀ : Fin 0 → JetLeg × Pt := fun i => i.elim0
  have hterm :
      ENNReal.ofReal (‖P188.uv T e‖ * c.val ^ 0 / (0).factorial *
          (ρ : ℝ) ^ m * Real.exp (a.val * anchoredTreeLength S)) ≤
        P188.mass T a c ρ := by
    unfold P188.mass
    refine le_iSup_of_le root ?_
    have h₁ := ENNReal.le_tsum (f := fun n' =>
      ∑' m', ∑' z' : Fin n' → JetLeg × Pt, ∑' e' : Fin m' → CoefficientRgEdge,
        term n' m' z' e') 0
    have h₂ := ENNReal.le_tsum (f := fun m' =>
      ∑' z' : Fin 0 → JetLeg × Pt, ∑' e' : Fin m' → CoefficientRgEdge,
        term 0 m' z' e') m
    have h₃ := ENNReal.le_tsum (f := fun z' =>
      ∑' e' : Fin m → CoefficientRgEdge, term 0 m z' e') z₀
    have h₄ := ENNReal.le_tsum (f := fun e' : Fin m → CoefficientRgEdge =>
      term 0 m z₀ e') e
    have hsum := h₄.trans (h₃.trans (h₂.trans h₁))
    simpa [term, S, z₀, hroot] using hsum
  simpa only [S, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, one_mul] using
    hterm.trans (h.1 ρ hρ)

end Packet8NativeTrajectoryAt

end TiltedIsing.Impl.RG
