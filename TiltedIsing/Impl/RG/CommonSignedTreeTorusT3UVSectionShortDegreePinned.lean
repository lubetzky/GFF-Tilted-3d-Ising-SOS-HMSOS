-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVShortTupleSelected
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVRootedTupleHistory
import Mathlib.Tactic

/-! # Rooted summation of positive-degree short native prices -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer Weak51
open scoped ENNReal

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- Sum an absolute short price at one chosen outgoing occurrence
of every lower history. The selected-line mass is the positive quotient
mass, so the same bound applies to any restrictions of the short
histories, column marks, and lower windows. The hypothesis prices rows
before summing histories, with the original connected factorial. -/
theorem uvNativeTuple_positiveDegreePinnedMass_le_of_historyPrices
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)}
    (mass : HexCoord → ℝ) (hm₀ : ∀ z, 0 ≤ mass z) (hm : Summable mass)
    (activity : TorusFirstTreesInput T J → ℝ≥0∞)
    {s K u : ℝ} (hs : 0 ≤ s) (hK : 1 ≤ K) (hu : 0 < u)
    (δ B : ℝ≥0∞)
    (leg : QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞) :
    let H k (P : Fin (k+1) → TorusFirstTreesInput T J) :=
      {h : UVNativeTupleHistory P // 0 < h.degree}
    let C (i l : Fin (Fintype.card X[T])) :=
      (vacuumShortQuotientLine T mass (rgBerezinCoordinateIndex T i) (rgBerezinCoordinateIndex T l) : ℂ)
    let A (p : TorusFirstTreesInput T J) :=
      ENNReal.ofReal (Real.exp ((s*K) * (physicalTorusOuterWords (fun _ : Fin 1 => p) 0).length)) *
        activity p
    let G := ENNReal.ofReal K * (2 * ENNReal.ofReal (4 * ∑' z, mass z))
    (∀ x, (∑' p, if x ∈ torusFirstTreesInputSupport p then
      A p * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (torusFirstTreesInputSupport p)
      else 0) ≤ δ) →
    ∀ (slot : ∀ k P, (h : H k P) → Fin h.val.degree)
      (row : ∀ k P, H k P → ℝ≥0∞),
      (∀ k P h, row k P h ≤ B *
        ((h.val.selectedMass 0 C * (ENNReal.ofReal (K^(k+h.val.degree/2)) * ∏ i, activity (P i))) /
          ((k+1).factorial : ℝ≥0∞))) →
    (∑' k, ∑' P, ∑' h, ENNReal.ofReal (s^h.val.degree) * row k P h * leg (h.val.emitter (slot k P h)).2) ≤
        B * ((δ / (1-4*(G*δ/ENNReal.ofReal u))) * ∑' x, leg x) := by
  intro H C A G hactivity slot row hrow
  let line x y := ENNReal.ofReal K * (2 * vacuumShortSupportLine T mass x y)
  let price (k : ℕ) (P : Fin (k+1) → TorusFirstTreesInput T J) (h : UVNativeTupleHistory P) :=
    h.selectedMass 0 C * (ENNReal.ofReal (K^(h.degree/2+k)) * ∏ i, activity (P i))
  let fullPrice (k : ℕ) (P : Fin (k+1) → TorusFirstTreesInput T J) (h : H k P) :=
    ENNReal.ofReal (s^h.val.degree) * price k P h.val
  have hline (x y) : vacuumTorusSelectedSupportLine T 0 C x y = vacuumShortSupportLine T mass x y := by
    have hq (a b : X[T]) : 0 ≤ vacuumShortQuotientLine T mass a b := tsum_nonneg fun _ => hm₀ _
    simp only [vacuumTorusSelectedSupportLine, vacuumTorusSelectedLineMass, firstIntegrationSpatialWeight,
      zero_mul, Real.exp_zero, one_mul, C, Equiv.apply_symm_apply, Complex.norm_real,
      Real.norm_of_nonneg (hq _ _), vacuumShortSupportLine]
  have hsum (k : ℕ) (P : Fin (k+1) → TorusFirstTreesInput T J) : (∑' h : H k P, fullPrice k P h) ≤
      firstTreePatternTupleWeight torusFirstTreesInputSupport A line P := by
    let F (h : UVNativeTupleHistory P) := ENNReal.ofReal (s^h.degree) * price k P h
    have hF : fullPrice k P = F ∘ Subtype.val := by
      funext h
      simp only [fullPrice, F, Function.comp_apply]
    rw [hF]
    refine (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective F).trans ?_
    rw [tsum_fintype]
    simpa only [hline, F, A, line] using UVNativeTupleHistory.mass_sum_le_of_historyBounds
      0 C (price k P) activity hs hK (fun _ => le_rfl)
  have hcap := uvRootedTupleHistory_mass_le_of_supportTrees torusFirstTreesInputSupport A line
    (fun x y => by simp only [line, vacuumShortSupportLine, add_comm])
    H fullPrice (fun k P h => (h.val.emitter (slot k P h)).1)
    (fun k P h => (h.val.emitter (slot k P h)).2)
    (fun k P h => h.val.emitter_mem (slot k P h)) hsum leg hu G δ (by
      intro x
      simp only [line, ENNReal.tsum_mul_left]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (vacuumShortSupportLine_row_le T mass hm₀ hm x))) (by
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
      have hd : h.val.degree / 2 + k = k + h.val.degree / 2 := by omega
      simp only [fullPrice, price, hd, div_eq_mul_inv]
      ac_rfl
    _ = _ := by
      simp only [ENNReal.tsum_mul_left, div_eq_mul_inv, ENNReal.tsum_mul_right]
    _ ≤ _ := mul_le_mul' le_rfl hcap

end TiltedIsing.Impl.RG.Packet3
