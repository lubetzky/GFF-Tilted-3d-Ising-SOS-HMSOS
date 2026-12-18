-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRoots
public import TiltedIsing.Impl.RG.TorusFirstTreesMarkedSummation
import TiltedIsing.Impl.RG.TorusFirstStepImageTorusReserve
import Mathlib.Tactic

/-! # Input-size reserve for the ultraviolet vacuum -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann

set_option backward.isDefEq.respectTransparency false in
/-- The exceptional fully contracted moving ultraviolet tuples (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]) spend
the size reserve at an input-cell root. The bound includes the same
apportionment by footprint cardinality as the exact vacuum root sum. -/
theorem lastMode_movingVacuumExceptional_le_of_rootedSeries
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (D : TorusFirstStepCutoff) {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (c : ℝ)
    {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (a η : ℝ) (hη : 0 ≤ η)
    (activity : TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)) → ℝ≥0∞)
    (k : QuotientHexVertex (rgPeriodLattice T.basis) →
      QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (hk : ∀ x z, k x z = k z x) (δ : ℝ≥0∞) (hδ : δ ≠ ⊤) :
    let E : Finset (RGTorusEdgeOrbit T) := ∅
    let I := FirstTreeInputTupleIndex (TorusFirstTreesInput T E)
    let support := torusFirstTreesInputSupport (T := T) (F := E)
    let reserved P := ENNReal.ofReal (Real.exp (η * (support P).card)) * activity P
    let G := witnessMovingPhysicalSiteCovariance T S.family S.member y
    let X (q : TorusFirstTreesInput T E) := torusFirstTreesPhysicalSiteInput D y
      (c / Real.sqrt D.cutoff.d.1) (c * Real.sqrt D.cutoff.d.1) out
      (torusFirstTreesInputPattern q)
      (torusFirstTreesPatchInputSign (torusFirstTreesInputPattern q) *
        torusFirstTreesInputBaseScalar F β ξ hT D.cutoff.weights y q *
        torusFirstTreesInputSourceFactor (fun _ => 0) q)
    let coeff (p : I) :=
      grassmannScalarPart d (gaussianCovarianceJointCumulant G (fun i => X (p.2 i)))
    (∀ x, firstTreePatternSeries support reserved k x ≤ δ) →
    (∀ p : I, ENNReal.ofReal ‖coeff p‖ ≤ firstTreePatternTupleWeight support activity k p.2) →
    ∀ x : HexCoord ⧸ rgPeriodLattice T.basis,
      (∑' p : I, if torusFirstStepImageTorusLarge T a p ∧ x ∈ witnessFirstStepVacuumCells p then
        ENNReal.ofReal ‖(coeff p / ((p.1 + 1).factorial : ℂ)) /
          ((witnessFirstStepVacuumCells p).card : ℂ)‖ else 0) ≤
        ENNReal.ofReal (Real.exp (-(2 * η * a * (T.scale : ℝ)))) * (δ * 2) := by
  intro E I support reserved G X coeff hroot hcoeff x
  let leg (v : QuotientHexVertex (rgPeriodLattice T.basis)) : ℝ≥0∞ := if v.1 = x then 1 else 0
  have hleg : (∑' v, leg v) ≤ 2 := by
    have hlegSum : (∑' v, leg v) = leg (x, false) + leg (x, true) := by
      rw [tsum_eq_sum (s := {(x, false), (x, true)})]
      · rw [Finset.sum_insert (by simp), Finset.sum_singleton]
      · rintro ⟨z, color⟩ hz
        have hzx : z ≠ x := by
          rintro rfl
          cases color <;> simp at hz
        simp [leg, hzx]
    rw [hlegSum]
    norm_num [leg]
  let mass (p : I) := if x ∈ witnessFirstStepVacuumCells p then
    firstTreePatternTupleWeight support reserved k p.2 else 0
  have hmass (r : ℕ) (p : Fin (r+1) → TorusFirstTreesInput T E) :
      mass ⟨r, p⟩ ≤ firstTreePatternTupleWeight support reserved k p *
        ∑ i, ∑ z ∈ support (p i), leg z := by
    by_cases hx : x ∈ witnessFirstStepVacuumCells ⟨r, p⟩
    · have ht := hx
      unfold witnessFirstStepVacuumCells at ht
      obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp ht
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hz
      have hle : 1 ≤ ∑ i, ∑ z ∈ support (p i), leg z := by
        rw [← show leg z = 1 by simp [leg, hzx]]
        have hi' : z ∈ support (p i) := hi
        exact (Finset.single_le_sum (f := leg) (fun _ _ => zero_le) hi').trans
          (Finset.single_le_sum (f := fun j => ∑ v ∈ support (p j), leg v)
            (fun _ _ => zero_le) (Finset.mem_univ i))
      simpa only [mass, ite_eq_left hx] using
        (le_mul_of_one_le_right' (a := firstTreePatternTupleWeight support reserved k p) hle)
    · simp only [mass, ite_eq_right hx, zero_le]
  have hb := (torusFirstTrees_absoluteMarkedMassSeries_le_of_tupleBound reserved k hk leg δ 2
    hδ (by norm_num) hleg hroot mass hmass).1
  let decay := ENNReal.ofReal (Real.exp (-(2 * η * a * (T.scale : ℝ))))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb bot_le)
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro p
  split_ifs with hp
  · have hcard : (1 : ℝ) ≤ (witnessFirstStepVacuumCells p).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨x, hp.2⟩
    have hn : 2 * (a * (T.scale : ℝ)) ≤ ∑ i, ((support (p.2 i)).card : ℝ) :=
      torusFirstTrees_inputSupport_sum_ge_of_pattern p (a * (T.scale : ℝ)) hp.1
    have hge : 1 ≤ decay *
        ENNReal.ofReal (Real.exp (η * ∑ i, ((support (p.2 i)).card : ℝ))) := by
      dsimp only [decay]
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply Real.one_le_exp
      nlinarith [mul_le_mul_of_nonneg_left hn hη]
    have hres : ENNReal.ofReal ‖coeff p‖ ≤
        decay * firstTreePatternTupleWeight support reserved k p.2 := by
      rw [torusFirstTrees_tupleSize_reweight, ← mul_assoc]
      exact (hcoeff p).trans (le_mul_of_one_le_left' hge)
    calc
      _ ≤ ENNReal.ofReal ‖coeff p / ((p.1 + 1).factorial : ℂ)‖ := by
        apply ENNReal.ofReal_le_ofReal
        rw [norm_div, Complex.norm_natCast]
        exact div_le_self (norm_nonneg _) hcard
      _ ≤ _ := by
        rw [norm_div, Complex.norm_natCast, ENNReal.ofReal_div_of_pos]
        · rw [ENNReal.ofReal_natCast, ← mul_div_assoc]
          exact ENNReal.div_le_div_right (by simpa only [mass, ite_eq_left hp.2] using hres) _
        · exact_mod_cast Nat.factorial_pos (p.1 + 1)
  · exact bot_le

end TiltedIsing.Impl.Transfer
