-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedGerms
public import TiltedIsing.External.Defs.GMT17PrintedWrapMomentum
public import TiltedIsing.External.Defs.GMT17PrintedTorusConservingMomenta
public import TiltedIsing.External.Defs.GMT17PrintedTorusPairing
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Tactic

/-! # The conserving delta on the relative momentum torus -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators

private theorem period_pos : 0 < 2 * Real.pi := by positivity

/-- Central fundamental cell of the torus in (6.17), p. 49. -/
def centralCell : Set Momentum :=
  (Ioc (-Real.pi) Real.pi).prod (Ioc (-Real.pi) Real.pi)

theorem wrapMomentum_eq_of_mem {p : Momentum} (hp : p ∈ centralCell) :
    wrapMomentum p = p := by
  have hb : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have h (x : ℝ) (hx : x ∈ Ioc (-Real.pi) Real.pi) :
      toIocMod period_pos (-Real.pi) x = x :=
    (toIocMod_eq_self period_pos).mpr (by rwa [hb])
  exact Prod.ext (h p.1 hp.1) (h p.2 hp.2)

/-- On the central cell the active test modes are exactly the nonzero
modes of the periodic cutoff used in (2.35)–(2.37), pp. 17–18. -/
theorem mem_allowedModes_iff_of_mem_centralCell (j : ℕ) {p : Momentum}
    (hp : p ∈ centralCell) : p ∈ allowedModes j ↔ GMT17Native.cutoff j p ≠ 0 := by
  have hb (t : ℝ) (ht : t ∈ Ioc (-Real.pi) Real.pi) : |t| < 7 * Real.pi / 6 :=
    abs_lt.mpr ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩
  change GMT17Native.cutoffLift j p ≠ 0 ↔ GMT17Native.cutoff j p ≠ 0
  rw [GMT17Native.cutoff_eq_cutoffLift j (hb _ hp.1) (hb _ hp.2)]

theorem wrapMomentum_add_shift (p : Momentum) (m : ℤ × ℤ) :
    wrapMomentum (p + GMT17Native.momentumShift m) = wrapMomentum p := by
  apply Prod.ext <;>
    simp [wrapMomentum, GMT17Native.momentumShift, mul_comm (2 * Real.pi),
      toIocMod_add_intCast_mul]

theorem sum_fermiPoint_diagonal :
    ∑ i : Fin 2, GMT17Native.fermiPoint ((fun _ : Fin 2 => (0 : Fin 4)) i) =
      GMT17Native.momentumShift 0 := by
  simp [GMT17Native.fermiPoint, GMT17Native.momentumShift]

theorem sum_fermiPoint_quartic :
    ∑ i : Fin 4, GMT17Native.fermiPoint i = GMT17Native.momentumShift (1, 1) := by
  apply Prod.ext <;>
    simp [Fin.sum_univ_four, GMT17Native.fermiPoint, GMT17Native.momentumShift] <;> ring

private theorem continuous_conservingTuple {n : ℕ} :
    Continuous (conservingMomenta : FreeMomenta n → Fin (n + 1) → Momentum) :=
  continuous_pi continuous_conservingMomenta

private theorem centralCell_mem_nhds_zero : centralCell ∈ 𝓝 (0 : Momentum) := by
  apply prod_mem_nhds
  all_goals
    exact mem_of_superset (Ioo_mem_nhds (neg_neg_of_pos Real.pi_pos) Real.pi_pos) Ioo_subset_Ioc_self

private theorem torusConservingMomenta_eq_of_mem {n : ℕ}
    {color : Fin (n + 1) → Fin 4} {m : ℤ × ℤ}
    (hc : ∑ i, GMT17Native.fermiPoint (color i) = GMT17Native.momentumShift m)
    {p : FreeMomenta n} (hp : conservingMomenta p 0 ∈ centralCell) :
    torusConservingMomenta color p = conservingMomenta p := by
  have he : (GMT17Native.momentumShift m - ∑ i, p i) =
      -(∑ i, p i) + GMT17Native.momentumShift m := sub_eq_neg_add _ _
  simp [torusConservingMomenta, conservingMomenta, hc, he, wrapMomentum_add_shift,
    wrapMomentum_eq_of_mem (show -(∑ i, p i) ∈ centralCell from hp)]

/-- In a sector whose Fermi sum is reciprocal, the torus pairing of a
continuous density gives its conserving germ near zero relative momentum.
This is the local chart of the delta in GMT17 (6.17), p. 49. -/
theorem hasConservingGerm_torusPairing_of_color {j n : ℕ}
    {color : Fin (n + 1) → Fin 4} {m : ℤ × ℤ}
    (hc : ∑ i, GMT17Native.fermiPoint (color i) = GMT17Native.momentumShift m)
    {F : (Fin (n + 1) → Momentum) → ℂ} (hF : Continuous F)
    {V : Probe j (n + 1) → ℂ}
    (hV : ∀ q, q.color = color → V q = torusPairing q F) :
    HasConservingGerm V color (F ∘ conservingMomenta) := by
  have hU : {p : FreeMomenta n | conservingMomenta p 0 ∈ centralCell} ∈ 𝓝 0 := by
    apply (continuous_conservingMomenta 0).continuousAt
    change centralCell ∈ 𝓝 (conservingMomenta (0 : FreeMomenta n) 0)
    rw [conservingMomenta_zero n, Pi.zero_apply]
    exact centralCell_mem_nhds_zero
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨r, hr, (hF.comp continuous_conservingTuple).continuousOn, fun q hq hs => ?_⟩
  rw [hV q hq, torusPairing, conservingPairing]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with p
  by_cases hp : p ∈ ball 0 r
  · rw [torusConservingMomenta_eq_of_mem (hq.symm ▸ hc) (hsub hp)]
    rfl
  · have hn : ¬ ‖p‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hp
    obtain ⟨i, hi⟩ := not_forall.mp (fun h => hn ((pi_norm_lt_iff hr).mpr h))
    have hz : (q.packet i.succ).density (p i) = 0 := by
      by_contra hne
      have hm := hs i.succ (subset_closure hne)
      exact hi (by simpa [Metric.mem_ball, dist_zero_right] using hm)
    have h₁ : (∏ k, (q.packet k).density (torusConservingMomenta q.color p k)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i.succ) hz
    have h₂ : conservingWeight q p = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i.succ) hz
    simp [h₁, h₂]

end TiltedIsing.Impl.Reference.GMT17Printed
