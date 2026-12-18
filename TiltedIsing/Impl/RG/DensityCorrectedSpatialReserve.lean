-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTransferStatement
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksEstimate
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksEstimateFromSeed
import TiltedIsing.Impl.RG.MatchedBulkFlowCompactBall
import TiltedIsing.Impl.RG.CommonSignedTreeMarksCarryActivity
import TiltedIsing.Impl.RG.CommonSignedTreeMarksOuterScalarMass
import TiltedIsing.Impl.RG.CommonSignedTreeMarksSelectedInner
import Mathlib.Tactic

/-! # Corrected mass at a prescribed spatial weight -/

public section

namespace TiltedIsing.Impl.RG.P188

open Dimers Lozenge Packet3 Weak51 Filter TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Reference.GMT17Printed
open scoped Classical BigOperators ENNReal NNReal Topology

local instance p188PrescribedSpatialFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

variable {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
variable {support κG Ci Cg Co c D : Pos}
private theorem correctionSelectedPattern_bound_of_seed_atSpatialWeight
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support κG Ci Cg Co D : Pos}
    (S : Selection F W support) {R : ℝ≥0} (hR : 0 < R) {M B : Pos} (hSeed : Along S fun d T =>
      physicalChartParameterNorm T.parameter.val ≤ M.val * d ∧
        firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight R ≤ ENNReal.ofReal B.val)
    (a : Pos) (ha : a.val ≤ S.a.val / 2)
    (hrate : 2 * a.val * Real.sqrt (Real.sqrt 2) ≤ (κG.val / 2) * Real.sqrt S.s.val)
    (hD : 2 * D.val * Real.exp 1 ≤ 16 / S.ε.val) (hs : S.s.val ≤ 1)
    (hPair : Along S fun _ T =>
      let s := infraredScale T.outer.shell 0
      Nonempty (JetKernelTreeShellControl (pairing T) κG.val s Ci.val Cg.val) ∧
        ∀ b w : JetLeg × Pt, ‖(pairing T).value b w‖ *
          jetKernelOneStepLineWeight κG.val s (b.2 - w.2) ≤
          Co.val * s^(1 + (b.1.2.order + w.1.2.order))) :
    ∃ (A : Pos) (r : ℝ≥0) (k : FieldOccurrence → FieldOccurrence → ℝ≥0∞),
      0 < r ∧ r ≤ R ∧ (∀ u v, k u v = k v u) ∧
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
  obtain ⟨A, r, hr, hrR, hSeries⟩ := correctionPattern_unionSeries_le_of_seed S hR hSeed
    ⟨2*a.val, by positivity [a.property]⟩ D (by linarith only [ha]) hD hs k' hk' H hrow
  refine ⟨A, r, k, hr, hrR, hk, ?_⟩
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

/-- The bounded seed controls the outer scalar part at each source radius. -/
private theorem outer_mass_le_of_densitySeed {β ξ η d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (ξ,η) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (a c B : Pos) {ρ R : ℝ≥0}
    (hR : 0 < R) (hρ : ρ ≤ R) (ha : a.val ≤ T.spatialWeight.val)
    (hSeed : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight R ≤ ENNReal.ofReal B.val) (root : FieldOccurrence) :
    correctionSectorMass a c ρ root 0 (fun _ e _ => correctionOuterScalar T e) ≤
      ENNReal.ofReal (B.val / R.val * ρ.val) := by
  refine le_trans ?_ ((outerScalarMass_le_of_markedNorm T.bulk T.spatialWeight T.fieldWeight
    hR hρ root).trans ?_)
  · unfold correctionSectorMass
    refine ENNReal.tsum_le_tsum fun m => ENNReal.tsum_le_tsum fun e => ?_
    rw [tsum_fintype, Fintype.sum_unique]
    have hS : correctionOutputSupport (default : Fin 0 → JetLeg × Pt) e =
        firstBulkSourceMarkedSupport ∅ (counts e) := by
      simp [correctionOutputSupport]
    by_cases hr : root ∈ firstBulkSourceMarkedSupport ∅ (counts e)
    · by_cases hm : m = 0
      · simp [correctionRootWeight, correctionOuterScalar, hm]
      · simp only [correctionRootWeight, correctionOuterScalar, hS, hr, hm, ne_eq, not_false_eq_true,
          true_and, ite_true, ite_false, pow_zero, Nat.factorial_zero, Nat.cast_one,
          div_one, one_mul, sourceWordFactor]
        apply ENNReal.ofReal_le_ofReal
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ?_
        · have hlen : 0 ≤ anchoredTreeLength (firstBulkSourceMarkedSupport ∅ (counts e)) := by
            obtain ⟨tree, _, htree, _⟩ := anchoredTreeLength_attains_minimum _ ⟨root, hr⟩
            rw [htree, supportTreeCost]
            refine Finset.sum_nonneg fun edge _ => ?_
            induction edge using Sym2.inductionOn with
            | hf x y => exact Real.sqrt_nonneg _
          exact mul_le_mul_of_nonneg_right ha hlen
        · exact mul_nonneg (norm_nonneg _) (pow_nonneg ρ.coe_nonneg _)
    · simp [correctionRootWeight, hS, hr]
  · refine (mul_le_mul_of_nonneg_left hSeed bot_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (ρ : ℝ) / R)]
    exact congrArg ENNReal.ofReal (by
      change (ρ.val / R.val) * B.val = (B.val / R.val) * ρ.val
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm ρ.val B.val])

/-- The corrected selected germ keeps the caller's positive spatial
weight when the outer shell and marked activity have the required reserve. -/
theorem correctedAlong_of_boundedSeed_atSpatialWeight
    (S : Selection F W support) {R : ℝ≥0} (hR : 0 < R) {M B : Pos} (hSeed : Along S fun d T =>
      physicalChartParameterNorm T.parameter.val ≤ M.val * d ∧
        firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight R ≤ ENNReal.ofReal B.val) (hs : S.s.val ≤ 1)
    (a : Pos) (ha : a.val ≤ S.a.val / 2)
    (hrate : 2 * a.val * Real.sqrt (Real.sqrt 2) ≤ (κG.val / 2) * Real.sqrt S.s.val)
    (hD : 2 * D.val * Real.exp 1 ≤ 16 / S.ε.val)
    (hc : 4 * max 1 c.val * max 1 (Real.sqrt Cg.val) ≤ D.val)
    (hPair : Along S fun _ T =>
      let s := infraredScale T.outer.shell 0
      Nonempty (JetKernelTreeShellControl (pairing T) κG.val s Ci.val Cg.val) ∧
        ∀ l m : JetLeg × Pt, ‖(pairing T).value l m‖ *
          jetKernelOneStepLineWeight κG.val s (l.2 - m.2) ≤
          Co.val * s^(1 + (l.1.2.order + m.1.2.order))) :
    ∃ (K : Pos) (r : ℝ≥0), 0 < r ∧ r ≤ R ∧ Along S fun _ T => Corrected T a c K r := by
  obtain ⟨A, r₀, k, hr₀, hr₀R, hk, hPattern⟩ :=
    correctionSelectedPattern_bound_of_seed_atSpatialWeight S hR hSeed a ha hrate hD hs hPair
  have ha' : a.val ≤ S.a.val := ha.trans (half_le_self S.a.property.le)
  have hcD : c.val ≤ D.val := by
    refine le_trans (le_max_right 1 c.val) (le_trans ?_ hc)
    have h₁ := mul_le_mul_of_nonneg_left (le_max_left 1 (Real.sqrt Cg.val))
      (show 0 ≤ 4 * max 1 c.val by positivity)
    nlinarith only [h₁, le_max_left (1 : ℝ) c.val]
  have hreserve := le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcD (by norm_num : (0 : ℝ) ≤ 2)) (Real.exp_nonneg 1)) hD
  obtain ⟨C, r₁, hr₁, hr₁R, hCarry⟩ :=
    correctionPattern_smallActivity_of_seed S hR hSeed a c ⟨1, by norm_num⟩ ha' hreserve hs
  let r := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  have hrR : r ≤ R := (min_le_left _ _).trans hr₀R
  let K : Pos := ⟨C.val + 4 * A.val + B.val / R.val, add_pos_of_pos_of_nonneg (by positivity [C.property, A.property])
      (div_nonneg B.property.le (NNReal.coe_nonneg R))⟩
  refine ⟨K, r, hr, hrR, ?_⟩
  have hInner := correctionSelectedInner_summable_of_seed S hR hSeed hD hc hs hPair
  filter_upwards [hPair, hPattern, hCarry, hInner, hSeed] with β hPair hPattern hCarry hInner hSeed
  intro ht t i sites
  let T := run S β ht t i sites
  let d := coefficientRgMovingScale S.B.val S.q.val β
  have hd : 0 ≤ d := mul_nonneg S.B.property.le (Real.exp_nonneg _)
  have hSeed' : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight R ≤ ENNReal.ofReal B.val := (hSeed ht t i sites).2
  have hW : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight R < ⊤ :=
    hSeed'.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨G⟩ := (hPair ht t i sites).1
  have hsT : infraredScale T.outer.shell 0 ≤ 1 := by
    have hscale : T.outer.shell.dStar.val = S.s.val :=
      congrArg Subtype.val (S.P.chart i T.parameter).1
    simpa only [infraredScale, pow_zero, div_one, hscale] using hs
  have hLine := (hPattern ht t i sites).1
  have hBound (ρ : ℝ≥0) (hρ : ρ ≤ r) (root : FieldOccurrence) :
      correctionFieldRootMass T a c ρ root ≤ ENNReal.ofReal ((C.val + 2*A.val)*(d+ρ.val)) ∧
      correctionVacuumRootMass T a c ρ root ≤ ENNReal.ofReal (2*A.val*(d+ρ.val)) := by
    have hPatt :
        (∑' j : ℕ, (∑' p : Fin (j+1) → CorrectionPattern, correctionRootedPattern T a D ρ k root p) /
          ((j+1).factorial : ℝ≥0∞)) ≤ ENNReal.ofReal (2*A.val*(d+ρ.val)) := by
      have hh := (hPattern ht t i sites).2 ρ (hρ.trans (min_le_left _ _)) root
      rw [show Classical.decEq FieldOccurrence = (inferInstanceAs (DecidableEq FieldOccurrence)) from Subsingleton.elim _ _] at hh
      simpa only [correctionRootedPattern, T, d] using hh
    have hCa := (hCarry ht t i sites ρ (hρ.trans (min_le_right _ _))).2 root
    have hCb :
        (∑' n, correctionSectorMass a c ρ root n (fun _ e z =>
          input T (List.ofFn e) n (Prod.fst ∘ z) (Prod.snd ∘ z))) ≤
            ENNReal.ofReal (C.val*(d+ρ.val)) := by
      rw [carry_mass_eq T a c hR hW]
      refine le_trans (ENNReal.tsum_le_tsum fun p => ?_) hCa
      split_ifs
      · refine le_trans (le_of_eq (mul_one _).symm) (mul_le_mul_of_nonneg_left ?_ bot_le)
        unfold rootedTreeExpWeight
        exact EReal.one_le_exp_iff.mpr (by positivity)
      · exact le_rfl
    have hf := correctionFieldRoots_mass_le_of_inner_summable T T.spatialWeight T.fieldWeight
      a c D (ρ := ρ) hR hW G hsT hc k hk hLine root (fun f => hInner ht t i sites f)
    have hv := correctionVacuumRoots_mass_le_of_inner_summable T T.spatialWeight T.fieldWeight
      a c D (ρ := ρ) hR hW G hsT hc k hk hLine root (fun f => hInner ht t i sites f)
    refine ⟨hf.trans ((add_le_add hCb hPatt).trans ?_), hv.trans hPatt⟩
    have hsum : 0 ≤ d + ρ.val := add_nonneg hd ρ.coe_nonneg
    rw [← ENNReal.ofReal_add (mul_nonneg C.property.le hsum)
      (mul_nonneg (by positivity [A.property]) hsum), add_mul]
  obtain ⟨hF, hV⟩ := correctionRoots_summable_of_root_masses T a c hr
    (fun root => ((hBound r le_rfl root).1).trans_lt ENNReal.ofReal_lt_top)
    (fun root => ((hBound r le_rfl root).2).trans_lt ENNReal.ofReal_lt_top)
  refine corrected_of_mass_and_root_summability T a c K T.spatialWeight T.fieldWeight r R
    hR hrR hW (fun ρ hρ => correctionJointMass_le_of_root_masses T a c ρ hF hV ?_) hF hV
  intro root
  obtain ⟨hf, hv⟩ := hBound ρ hρ root
  have hOuter : correctionSectorMass a c ρ root 0 (fun _ e _ => correctionOuterScalar T e) ≤
      ENNReal.ofReal (B.val / R.val * ρ.val) :=
    outer_mass_le_of_densitySeed T a c B hR (hρ.trans hrR) ha' hSeed' root
  have hsum : 0 ≤ d + ρ.val := add_nonneg hd ρ.coe_nonneg
  have hO : 0 ≤ B.val / R.val * ρ.val :=
    mul_nonneg (div_nonneg B.property.le (NNReal.coe_nonneg R)) ρ.coe_nonneg
  have hA : 0 ≤ 2*A.val*(d+ρ.val) := by positivity [A.property]
  have hC : 0 ≤ (C.val + 2*A.val)*(d+ρ.val) := by positivity [C.property, A.property]
  refine (add_le_add hf (add_le_add hOuter hv)).trans ?_
  rw [← ENNReal.ofReal_add hO hA, ← ENNReal.ofReal_add hC (add_nonneg hO hA)]
  apply ENNReal.ofReal_le_ofReal
  change (C.val + 2*A.val)*(d+ρ.val) + (B.val / R.val * ρ.val + 2*A.val*(d+ρ.val)) ≤
    (C.val + 4*A.val + B.val / R.val)*(d+ρ.val)
  calc
    _ ≤ _ + B.val / R.val * d := le_add_of_nonneg_right
      (mul_nonneg (div_nonneg B.property.le (NNReal.coe_nonneg R)) hd)
    _ = _ := by ring

end TiltedIsing.Impl.RG.P188
