-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPatternSeries
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPlacedLine
import Mathlib.Tactic

/-! # The summable pattern bound on the selected physical scale -/

public section

namespace TiltedIsing.Impl.RG.P188

open Classical Packet3 Weak51
open scoped ENNReal NNReal BigOperators

/-- The physical pointwise estimate gives
one symmetric line majorant and one positive radius for all members. -/
theorem correctionSelectedPattern_bound_of_packet4
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support κF κG Ci Cg Co D : Pos}
    (S : Selection F W support) {R : ℝ≥0} (hR : 0 < R) (hP : Packet4 S κF R)
    (hD : 2 * D.val * Real.exp 1 ≤ 16 / S.ε.val) (hs : S.s.val ≤ 1)
    (hPair : Along S fun _ T =>
      let s := infraredScale T.outer.shell 0
      Nonempty (JetKernelTreeShellControl (pairing T) κG.val s Ci.val Cg.val) ∧
        ∀ b w : JetLeg × Pt, ‖(pairing T).value b w‖ *
          jetKernelOneStepLineWeight κG.val s (b.2 - w.2) ≤
          Co.val * s^(1 + (b.1.2.order + w.1.2.order))) :
    ∃ (a A : Pos) (r : ℝ≥0) (k : FieldOccurrence → FieldOccurrence → ℝ≥0∞),
      a.val < S.a.val ∧ 0 < r ∧ r ≤ R ∧ (∀ u v, k u v = k v u) ∧
      Along S fun d T =>
        (∀ b w : JetLeg × Pt, ENNReal.ofReal (‖(pairing T).value b w‖ *
          Real.exp (2*a.val*occurrenceEdgeCost (correctionSite b).1 (correctionSite w).1)) ≤
          k (correctionSite b).1 (correctionSite w).1) ∧
        ∀ ρ : ℝ≥0, ρ ≤ r → ∀ root : FieldOccurrence,
          letI : DecidableEq FieldOccurrence := Classical.decEq _
          (∑' q : ℕ, (∑' p : Fin (q+1) → CorrectionPattern,
            if root ∈ Finset.univ.biUnion (correctionPatternSupport ∘ p) then
              firstTreePatternTupleWeight correctionPatternSupport
                (correctionPatternActivity T ⟨2*a.val, by positivity [a.property]⟩ D ρ)
                (fun u v => (Fintype.card JetLeg : ℝ≥0∞)^2 * (2*k u v)) p else 0) /
                  ((q+1).factorial : ℝ≥0∞)) ≤ ENNReal.ofReal (2*A.val*(d+ρ.val)) := by
  let s := S.s.val
  let a : Pos := ⟨min (S.a.val / 2)
    (κG.val * Real.sqrt s / (4 * Real.sqrt (Real.sqrt 2))),
    lt_min (by positivity [S.a.property]) (by positivity [κG.property, S.s.property])⟩
  let C := Co.val * s * Real.exp (2*a.val)
  let k (u v : FieldOccurrence) :=
    ENNReal.ofReal (C * jetKernelOneStepLineWeight (-(κG.val/2)) s (u.2-v.2))
  let k' (u v : FieldOccurrence) := (Fintype.card JetLeg : ℝ≥0∞)^2 * (2*k u v)
  have hk (u v : FieldOccurrence) : k u v = k v u := by
    dsimp only [k]
    rw [← neg_sub v.2 u.2, jetKernelOneStepLineWeight_neg]
  have hk' (u v : FieldOccurrence) : k' u v = k' v u := by simp only [k', hk u v]
  let origin : FieldOccurrence := (0,0)
  let L := ∑' y, k' origin y
  have hL : L ≠ ⊤ := by
    simp only [L, k', ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) (ENNReal.mul_ne_top (by norm_num)
      (correctionSupportLine_row_ne_top (by positivity [κG.property]) S.s.property origin))
  let H : Pos := ⟨L.toReal + 1, by positivity⟩
  have hrow (u : FieldOccurrence) : ∑' v, k' u v ≤ ENNReal.ofReal H.val := by
    let e := Equiv.prodCongr (Equiv.refl (Fin 4)) (Equiv.addRight u.2)
    have htrans (v : FieldOccurrence) : k' u (e v) = k' origin v := by
      have he : (e v).2 = v.2 + u.2 := rfl
      change k' u (e v) = k' origin v
      simp only [k', k, he, origin]
      rw [show u.2 - (v.2 + u.2) = 0 - v.2 by abel]
    rw [← e.tsum_eq (k' u)]
    simp only [htrans]
    change L ≤ ENNReal.ofReal (L.toReal + 1)
    calc
      L = ENNReal.ofReal L.toReal := (ENNReal.ofReal_toReal hL).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
  have ha : a.val ≤ S.a.val / 2 := min_le_left _ _
  have hrate : 2*a.val*Real.sqrt (Real.sqrt 2) ≤ (κG.val/2)*Real.sqrt s := by
    have hh := min_le_right (S.a.val / 2)
      (κG.val * Real.sqrt s / (4 * Real.sqrt (Real.sqrt 2)))
    have h := (le_div_iff₀ (by positivity : 0 < 4 * Real.sqrt (Real.sqrt 2))).mp hh
    change a.val * (4 * Real.sqrt (Real.sqrt 2)) ≤ _ at h
    linarith only [h]
  obtain ⟨A, r, hr, hrR, hSeries⟩ := correctionPattern_unionSeries_le_of_packet4 S hR hP
    ⟨2*a.val, by positivity [a.property]⟩ D (by linarith only [ha]) hD hs k' hk' H hrow
  refine ⟨a, A, r, k, by linarith only [ha, S.a.property], hr, hrR, hk, ?_⟩
  filter_upwards [hPair, hSeries] with β hp hm
  intro ht t i sites
  let T := run S β ht t i sites
  have hscale : infraredScale T.outer.shell 0 = s := by
    simp only [infraredScale, pow_zero, div_one]
    exact congrArg Subtype.val (S.P.chart i T.parameter).1
  refine ⟨?_, hm ht t i sites⟩
  intro b w
  change _ ≤ ENNReal.ofReal (C * _)
  have hpoint := (hp ht t i sites).2
  change ∀ b w : JetLeg × Pt, ‖(pairing T).value b w‖ *
    jetKernelOneStepLineWeight κG.val (infraredScale T.outer.shell 0) (b.2 - w.2) ≤
    Co.val * (infraredScale T.outer.shell 0)^(1+(b.1.2.order+w.1.2.order)) at hpoint
  rw [hscale] at hpoint
  exact correctionSite_line_le (pairing T) a.property.le S.s.property.le hs Co.property.le
    hrate hpoint b w

end TiltedIsing.Impl.RG.P188
