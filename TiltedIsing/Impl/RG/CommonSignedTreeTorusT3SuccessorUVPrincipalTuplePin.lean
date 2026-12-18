-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeTupleHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVRootedTupleHistory
import Mathlib.Tactic

/-! # Rooted summation with the principal covariance on the native forest -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer Weak51
open scoped ENNReal

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- Sum the principal quartet prices at a chosen raw outgoing occurrence
of each history. The covariance is evaluated on the native selected
slots. It may be a section-dressed plane covariance, with its own
residual determinant and patch included in the per-history price. -/
theorem uvPrincipalTuple_quartetPinnedMass_le_of_historyPrices
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)}
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    (α : ℝ) (activity : TorusFirstTreesInput T J → ℝ≥0∞)
    {s K u : ℝ} (hs : 0 ≤ s) (hK : 1 ≤ K) (hu : 0 < u)
    (δ G B : ℝ≥0∞)
    (leg : QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞) :
    let H k (P : Fin (k+1) → TorusFirstTreesInput T J) :=
      {h : UVNativeTupleHistory P // h.degree = 4}
    let A (p : TorusFirstTreesInput T J) :=
      ENNReal.ofReal (Real.exp ((s*K) * (physicalTorusOuterWords (fun _ : Fin 1 => p) 0).length)) *
        activity p
    let line x y := ENNReal.ofReal K * (2 * vacuumTorusSelectedSupportLine T α C x y)
    (∀ x, (∑' y, line x y) ≤ G) →
    (∀ x, (∑' p, if x ∈ torusFirstTreesInputSupport p then
      A p * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (torusFirstTreesInputSupport p)
      else 0) ≤ δ) →
    ∀ (slot : ∀ k P, (h : H k P) → Fin h.val.degree)
      (row : ∀ k P, H k P → ℝ≥0∞),
      (∀ k P h, row k P h ≤ B *
        ((h.val.selectedMass α C * (ENNReal.ofReal (K^(k+2)) * ∏ i, activity (P i))) /
          ((k+1).factorial : ℝ≥0∞))) →
      (∑' k, ∑' P, ∑' h, ENNReal.ofReal (s^4) * row k P h * leg (h.val.emitter (slot k P h)).2) ≤
        B * ((δ / (1-4*(G*δ/ENNReal.ofReal u))) * ∑' x, leg x) := by
  intro H A line hline hactivity slot row hrow
  let price (k : ℕ) (P : Fin (k+1) → TorusFirstTreesInput T J) (h : UVNativeTupleHistory P) :=
    h.selectedMass α C * (ENNReal.ofReal (K^(h.degree/2+k)) * ∏ i, activity (P i))
  let fullPrice (k : ℕ) (P : Fin (k+1) → TorusFirstTreesInput T J) (h : H k P) := ENNReal.ofReal (s^4) * price k P h.val
  have hsum (k : ℕ) (P : Fin (k+1) → TorusFirstTreesInput T J) : (∑' h : H k P, fullPrice k P h) ≤
      firstTreePatternTupleWeight torusFirstTreesInputSupport A line P := by
    let F (h : UVNativeTupleHistory P) := ENNReal.ofReal (s^h.degree) * price k P h
    have hF : fullPrice k P = F ∘ Subtype.val := by
      funext h
      simp only [fullPrice, F, Function.comp_apply, h.property]
    rw [hF]
    refine (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective F).trans ?_
    rw [tsum_fintype]
    simpa only [F, A, line] using UVNativeTupleHistory.mass_sum_le_of_historyBounds
      α C (price k P) activity hs hK (fun _ => le_rfl)
  have hcap := uvRootedTupleHistory_mass_le_of_supportTrees torusFirstTreesInputSupport A line
    (fun x y => by simp only [line, vacuumTorusSelectedSupportLine, add_comm])
    H fullPrice (fun k P h => (h.val.emitter (slot k P h)).1)
    (fun k P h => (h.val.emitter (slot k P h)).2)
    (fun k P h => h.val.emitter_mem (slot k P h)) hsum leg hu G δ hline (by
      intro x
      convert hactivity x using 1
      apply tsum_congr
      intro p
      by_cases hp : x ∈ torusFirstTreesInputSupport p
      · simp only [ite_eq_left hp]
      · simp only [ite_eq_right hp])
  calc
    _ ≤ ∑' k, ∑' P, ∑' h : H k P, B *
        ((fullPrice k P h * leg (h.val.emitter (slot k P h)).2) / ((k+1).factorial : ℝ≥0∞)) := by
      refine ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum fun P => ENNReal.tsum_le_tsum fun h => ?_
      refine (mul_le_mul' (mul_le_mul' le_rfl (hrow k P h)) le_rfl).trans_eq ?_
      have hd : h.val.degree / 2 + k = k+2 := by rw [h.property]; omega
      simp only [fullPrice, price, hd, div_eq_mul_inv]
      ac_rfl
    _ = _ := by
      simp only [ENNReal.tsum_mul_left, div_eq_mul_inv, ENNReal.tsum_mul_right]
    _ ≤ _ := mul_le_mul' le_rfl hcap

end TiltedIsing.Impl.RG.Packet3

