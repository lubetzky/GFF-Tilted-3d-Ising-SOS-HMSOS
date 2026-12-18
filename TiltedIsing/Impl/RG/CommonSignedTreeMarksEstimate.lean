-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksJointMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksRootedSelection
import TiltedIsing.Impl.RG.CommonSignedTreeMarksCarryActivity
import TiltedIsing.Impl.RG.CommonSignedTreeMarksOuterScalarMass
import TiltedIsing.Impl.RG.CommonSignedTreeMarksSelectedInner
import Mathlib.Tactic

/-! # On the common -/

public section

namespace TiltedIsing.Impl.RG.P188

open Dimers Lozenge Packet3 Weak51 Filter TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Reference.GMT17Printed
open scoped Classical BigOperators ENNReal NNReal Topology

local instance p188EstimateFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

variable {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
variable {support κF κG Ci Cg Co c D : Pos}
variable (S : Selection F W support) {R : ℝ≥0}

private theorem carry_mass_eq {β ξ η d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (ξ,η) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (a c : Pos) {ρ : ℝ≥0}
    (hR : 0 < R) (hW : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight R < ⊤)
    (root : FieldOccurrence) :
    (∑' n, correctionSectorMass a c ρ root n (fun _ e z =>
        input T (List.ofFn e) n (Prod.fst ∘ z) (Prod.snd ∘ z))) =
    ∑' p : CorrectionPattern, if root ∈ correctionPatternSupport p then
      correctionPatternActivity T a c ρ p else 0 := by
  rw [← correctionCarry_eq_patternMass T a c hR hW root]
  refine tsum_congr fun n => ?_
  unfold correctionSectorMass
  calc
    _ = ∑' (m : ℕ) (z : Fin n → JetLeg × Pt) (e : Fin m → CoefficientRgEdge), ENNReal.ofReal (‖input T (List.ofFn e) n (Prod.fst ∘ z) (Prod.snd ∘ z)‖ *
        correctionRootWeight a c ρ root z e) :=
      tsum_congr fun _ => ENNReal.tsum_comm
    _ = ∑' (z : Fin n → JetLeg × Pt) (m : ℕ) (e : Fin m → CoefficientRgEdge), ENNReal.ofReal (‖input T (List.ofFn e) n (Prod.fst ∘ z) (Prod.snd ∘ z)‖ *
        correctionRootWeight a c ρ root z e) := ENNReal.tsum_comm
    _ = _ := by
      refine tsum_congr fun z => tsum_congr fun m => tsum_congr fun e => ?_
      by_cases hr : root ∈ correctionOutputSupport z e
      · simp only [correctionRootWeight, ite_eq_left hr,
          ← show correctionOutputSupport z e = correctionPatternSupport ⟨n, z, counts e⟩ from rfl,
          Function.comp_def, mul_assoc]
        rfl
      · simp [correctionRootWeight, ← show correctionOutputSupport z e =
          correctionPatternSupport ⟨n, z, counts e⟩ from rfl, hr]

private theorem outer_mass_le {β ξ η d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (ξ,η) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (a c B : Pos) {ρ : ℝ≥0}
    (hR : 0 < R) (hρ : ρ ≤ R) (hd : 0 ≤ d) (ha : a.val ≤ T.spatialWeight.val)
    (hSeed : Seed T B.val R) (root : FieldOccurrence) :
    correctionSectorMass a c ρ root 0 (fun _ e _ => correctionOuterScalar T e) ≤
      ENNReal.ofReal (d + B.val*ρ.val) := by
  refine le_trans ?_ ((outerScalarMass_le_of_seed T hR hρ hSeed root).trans ?_)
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
  · apply ENNReal.ofReal_le_ofReal
    have hR' : 0 < (R : ℝ) := hR
    have hρ' : ρ.val ≤ R.val := hρ
    rw [add_mul]
    exact add_le_add (by
      rw [div_mul_eq_mul_div, div_le_iff₀ hR']
      exact mul_le_mul_of_nonneg_left hρ' hd) le_rfl

/-- The corrected estimate on the same selection as the positive-radius
 seed. The rooted correction spends the reserve fixed before matching. -/
theorem packet3Estimate_of_packet4
    (hR : 0 < R) (hP : Packet4 S κF R) (hs : S.s.val ≤ 1)
    (hD : 2 * D.val * Real.exp 1 ≤ 16 / S.ε.val)
    (hc : 4 * max 1 c.val * max 1 (Real.sqrt Cg.val) ≤ D.val)
    (hPair : Along S fun _ T =>
      let s := infraredScale T.outer.shell 0
      Nonempty (JetKernelTreeShellControl (pairing T) κG.val s Ci.val Cg.val) ∧
        ∀ l m : JetLeg × Pt, ‖(pairing T).value l m‖ *
          jetKernelOneStepLineWeight κG.val s (l.2 - m.2) ≤
          Co.val * s^(1 + (l.1.2.order + m.1.2.order))) :
    Packet3Estimate S c R := by
  obtain ⟨a, A, r₀, k, ha, hr₀, hr₀R, hk, hPattern⟩ :=
    correctionSelectedPattern_bound_of_packet4 S hR hP hD hs hPair
  have hcD : c.val ≤ D.val := by
    refine le_trans (le_max_right 1 c.val) (le_trans ?_ hc)
    have h₁ := mul_le_mul_of_nonneg_left (le_max_left 1 (Real.sqrt Cg.val))
      (show 0 ≤ 4 * max 1 c.val by positivity)
    nlinarith only [h₁, le_max_left (1 : ℝ) c.val]
  have hreserve := le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcD (by norm_num : (0 : ℝ) ≤ 2)) (Real.exp_nonneg 1)) hD
  obtain ⟨C, r₁, hr₁, hr₁R, hCarry⟩ :=
    correctionPattern_smallActivity_of_packet4 S hR hP a c ⟨1, by norm_num⟩ ha.le hreserve hs
  let r := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  have hrR : r ≤ R := (min_le_left _ _).trans hr₀R
  let K : Pos := ⟨C.val + 4 * A.val + 1 + S.B.val, by
    positivity [C.property, A.property, S.B.property]⟩
  refine ⟨a, K, r, ha, hr, hrR, ?_⟩
  have hInner := correctionSelectedInner_summable_of_packet4 S hR hP hD hc hs hPair
  obtain ⟨_, _, _, _, hSeed⟩ := hP.2
  filter_upwards [hPair, hPattern, hCarry, hInner, hSeed] with β hPair hPattern hCarry hInner hSeed
  intro ht t i sites
  let T := run S β ht t i sites
  let d := coefficientRgMovingScale S.B.val S.q.val β
  have hd : 0 ≤ d := mul_nonneg S.B.property.le (Real.exp_nonneg _)
  have hSeed' : Seed T S.B.val R := (hSeed ht t i sites).2.2.2.2.2
  have hW : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight R < ⊤ :=
    (hSeed'.1 R le_rfl).trans_lt ENNReal.ofReal_lt_top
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
      ENNReal.ofReal (d + S.B.val*ρ.val) :=
    outer_mass_le T a c S.B hR (hρ.trans hrR) hd ha.le hSeed' root
  have hsum : 0 ≤ d + ρ.val := add_nonneg hd ρ.coe_nonneg
  have hO := add_nonneg hd (mul_nonneg S.B.property.le ρ.coe_nonneg)
  have hA : 0 ≤ 2*A.val*(d+ρ.val) := mul_nonneg (by positivity [A.property]) hsum
  have hC : 0 ≤ (C.val + 2*A.val)*(d+ρ.val) :=
    mul_nonneg (by positivity [C.property, A.property]) hsum
  refine (add_le_add hf (add_le_add hOuter hv)).trans ?_
  calc
    _ = ENNReal.ofReal ((C.val + 2*A.val)*(d+ρ.val) +
        (d + S.B.val*ρ.val + 2*A.val*(d+ρ.val))) := by
      exact (congrArg (fun x => ENNReal.ofReal ((C.val + 2*A.val)*(d+ρ.val)) + x)
        (ENNReal.ofReal_add hO hA).symm).trans (ENNReal.ofReal_add hC (add_nonneg hO hA)).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      change (C.val + 2*A.val)*(d+ρ.val) + (d + S.B.val*ρ.val + 2*A.val*(d+ρ.val)) ≤
        (C.val + 4*A.val + 1 + S.B.val)*(d+ρ.val)
      calc
        _ ≤ ((C.val + 2*A.val)*(d+ρ.val) + (d + S.B.val*ρ.val + 2*A.val*(d+ρ.val))) +
            (ρ.val + S.B.val*d) :=
          le_add_of_nonneg_right (add_nonneg ρ.coe_nonneg (mul_nonneg S.B.property.le hd))
        _ = _ := by ring

/-- At a jointly selected fixed admissible scale under the inputs. -/
theorem statement_of_externalInputs
    (F : Family) (hF : Admissible F) (W : CoefficientRgCompactLiquidWeightSet) (c : Pos)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hPrinted : GMT17Proposition10Input) :
    Statement F W c := by
  obtain ⟨support, κF, κG, Ci, Cg, Co, h⟩ :=
    packet4_with_rootedDegreeReserve_of_externalInputs F hF W c
      hexistence hparity hbulk hBrouwer hPrinted
  refine ⟨support, κF, fun cap => ?_⟩
  obtain ⟨S, R, hcap, hs, hD, hR, hR₁, hP, hPair⟩ := h cap
  let D : Pos := ⟨4 * max 1 c.val * max 1 (Real.sqrt Cg.val), by positivity⟩
  exact ⟨S, R, hcap, hR, hR₁, hP, packet3Estimate_of_packet4 S hR hP hs
    (D := D) hD le_rfl hPair⟩

end TiltedIsing.Impl.RG.P188
