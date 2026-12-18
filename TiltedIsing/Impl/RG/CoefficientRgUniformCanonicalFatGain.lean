-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstIntegrationCanonicalSupport
public import TiltedIsing.Impl.RG.FirstIntegrationAnchoredCoverage
import TiltedIsing.Impl.RG.TorusEntropyPatchesNode
import Mathlib.Tactic

/-! # Uniform packing parameters for the moving first integration -/

public section
open Classical
namespace TiltedIsing.Impl.RG
open Lozenge Dimers Grassmann

/-- The packing scale and fatness tolerances can be chosen before the liquid
weight (the proof of Proposition 5.5 [`prop:fat_pattern`]; §5.3 [`sec:first-integration`]; §5.5.2 [`sec:finite-volume-sources`]). The tiling witness
may depend on the weight. The grid and the packed matrix are the actual
ones used by the first integration. -/
theorem firstIntegrationCanonicalFatGain_uniform_of_externalInputs
    (hexistence : FreeLiquidLawExistenceInput)
    (hpressure : FreeLiquidEntropyPressureInput)
    (η : ℝ) (hη : 0 < η) :
    ∃ ε R : {r : ℝ // 0 < r}, ∃ L : ℕ+,
    ∀ w : LiquidHoneycombWeights, ∃ T : Dimers.PlaneHoneycombMatching,
    ∀ (P : SelectedPatchPattern) (o : HexCoord),
      IsFat (coveredRegion (P.tiles : Set _)) ε R →
      ∃ n t : ℕ, ∃ S : SelectedPatchSupport n t,
        (⟨n,t,S⟩ : Σ n t, SelectedPatchSupport n t) =
          firstIntegrationGridData L o P.black P.white
            ((selectedPatchPattern_black_card P).trans (selectedPatchPattern_white_card P).symm) T ∧
        n = P.edges.card ∧ Set.range S.black = (P.black : Set HexCoord) ∧
        Set.range S.white = (P.white : Set HexCoord) ∧
        Real.exp ((freeDimerPressure w-η)*P.edges.card) ≤ ‖(selectedPatchMatrix S w).det‖ ∧
        (Fintype.card S.Residual : ℝ) ≤ η*P.edges.card ∧
        (Fintype.card S.dual.Residual : ℝ) ≤ η*P.edges.card ∧
        ∀ (N : ℕ) (b v : Fin n → GeneratorSpace N) (weight : ℂ),
          weight • (ExteriorAlgebra.ιMulti ℂ n b * ExteriorAlgebra.ιMulti ℂ n v) =
            (weight/(selectedPatchMatrix S w).det) •
              (ExteriorAlgebra.ιMulti ℂ n
                (fun i => ∑ j, selectedPatchMatrix S w j i • b j) *
                ExteriorAlgebra.ιMulti ℂ n v) := by
  let Pmax := Real.log 2
  have hPmax : 0 ≤ Pmax := Real.log_nonneg (by norm_num)
  let γ := min η (η / (Pmax + 1))
  have hden : 0 < Pmax + 1 := by linarith
  have hγ : 0 < γ := lt_min hη (div_pos hη hden)
  have hγη : γ ≤ η := min_le_left _ _
  have hγp : γ * (Pmax + 1) ≤ η :=
    (le_div_iff₀ hden).mp (min_le_right _ _)
  obtain ⟨L₀,hL₀⟩ := firstIntegrationGridData_estimates_of_externalInputs hexistence hpressure
    (η/2) (by positivity)
  obtain ⟨l,hl⟩ := exists_nat_gt (max (L₀ : ℝ) (32/η))
  have hlpos : 0 < l := by
    have hp := lt_of_le_of_lt (le_max_right (L₀ : ℝ) (32/η)) hl
    have hpos : (0 : ℝ) < l := lt_trans (div_pos (by norm_num) hη) hp
    exact_mod_cast hpos
  let L : ℕ+ := ⟨l,hlpos⟩
  have hL : (0 : ℝ) < L := by exact_mod_cast L.pos
  have hLge : L₀ ≤ L := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hl).le
  have hLη : 32 ≤ η*(L : ℝ) := by
    have h := (div_lt_iff₀ hη).mp (lt_of_le_of_lt (le_max_right (L₀ : ℝ) (32/η)) hl)
    change 32 ≤ η*(l : ℝ)
    nlinarith
  obtain ⟨ε,R,hcov⟩ := firstIntegration_grid_coverage_parameters γ hγ L
  refine ⟨ε, R, L, fun w => ?_⟩
  obtain ⟨T, hT⟩ := hL₀ L hLge w
  refine ⟨T, ?_⟩
  intro P o hfat
  let p := freeDimerPressure w
  have hpmax : |p| ≤ Pmax := by
    rw [abs_of_pos (fatPatternPositivePressure w).2]
    exact freeDimerPressure_le_log_two w
  let V := selectedPatchAmbientVertices P.black P.white
  let Q := selectedPatchCompleteGrid L o V
  let a : ℝ := (L : ℝ)^2*Q.card
  let d : ℝ := P.edges.card-a
  have hgrid := hcov P o hfat
  rw [selectedPatchPattern_triangleSupport] at hgrid
  have hdef := firstIntegration_grid_deficit_identity L P o
  change ((V \ Q.biUnion (selectedPatchGridSquare L o)).card : ℝ) = 2*d at hdef
  change ((V \ Q.biUnion (selectedPatchGridSquare L o)).card : ℝ) ≤ γ*P.edges.card at hgrid
  have hd : 0 ≤ d := by have h : (0 : ℝ) ≤ (V \ Q.biUnion (selectedPatchGridSquare L o)).card := Nat.cast_nonneg _; linarith
  have hmiss : d ≤ γ/2*P.edges.card := by linarith
  have ha : a ≤ P.edges.card := by dsimp [d] at hd; linarith
  have hcost : |p| * d ≤ η/2*P.edges.card := by
    have h₁ := mul_le_mul_of_nonneg_left hmiss (abs_nonneg p)
    have hpγ := mul_le_mul_of_nonneg_left hpmax hγ.le
    have h₂ := mul_le_mul_of_nonneg_right (show γ * |p| ≤ η by nlinarith [hpγ, hγp, hγ.le]) (Nat.cast_nonneg P.edges.card : (0 : ℝ) ≤ P.edges.card)
    have h₃ := mul_nonneg hγ.le (Nat.cast_nonneg P.edges.card : (0 : ℝ) ≤ P.edges.card)
    nlinarith
  have hexponent : (p-η)*P.edges.card ≤ (p-η/2)*a := by
    have hp := mul_le_mul_of_nonneg_right (le_abs_self p) hd
    have hδ := mul_le_mul_of_nonneg_left ha (show 0 ≤ η/2 by positivity)
    dsimp [d] at hp hcost
    nlinarith
  have hb : 16*(L : ℝ)*Q.card ≤ η/2*P.edges.card := by
    have hm := mul_le_mul_of_nonneg_right hLη
      (mul_nonneg hL.le (Nat.cast_nonneg Q.card : (0 : ℝ) ≤ Q.card))
    have hn := mul_le_mul_of_nonneg_left ha hη.le
    dsimp [a] at hn
    nlinarith
  obtain ⟨n,t,S,hcanonical,hn,_,hB,hW,hdet,hr,hrwhite⟩ := hT o P.black P.white
    ((selectedPatchPattern_black_card P).trans (selectedPatchPattern_white_card P).symm)
  have hg : Real.exp ((freeDimerPressure w-η)*P.edges.card) ≤ ‖(selectedPatchMatrix S w).det‖ := by
    apply (Real.exp_le_exp.mpr hexponent).trans
    simpa only [p,a,Q,V,mul_assoc] using hdet
  refine ⟨n,t,S,hcanonical,hn.trans (selectedPatchPattern_black_card P),hB,hW,hg,?_,?_,?_⟩
  · rw [selectedPatchPattern_black_card] at hr
    change (Fintype.card S.Residual : ℝ) ≤ P.edges.card-a+16*(L : ℝ)*Q.card at hr
    have hm := mul_le_mul_of_nonneg_right hγη (Nat.cast_nonneg P.edges.card : (0 : ℝ) ≤ P.edges.card)
    dsimp [d] at hmiss
    nlinarith
  · rw [selectedPatchPattern_black_card] at hrwhite
    change (Fintype.card S.dual.Residual : ℝ) ≤ P.edges.card-a+16*(L : ℝ)*Q.card at hrwhite
    have hm := mul_le_mul_of_nonneg_right hγη (Nat.cast_nonneg P.edges.card : (0 : ℝ) ≤ P.edges.card)
    dsimp [d] at hmiss
    nlinarith
  · intro N b v weight
    exact firstIntegrationSelectedPatch_exterior_of_gain S w
      ((freeDimerPressure w-η)*P.edges.card) hg b v weight

/-! ## Statement

* The two inputs are the same as for the fixed-weight canonical gain.
* The tolerance `η` fixes `ε`, `R` and `L` before the weight and the pattern.
  The pressure upper bound for normalized weights makes the geometric
  coverage loss common. The weight still determines the reference tiling.
* The determinant gain, residual counts and exterior identity use the
  same `firstIntegrationGridData` as the fixed-weight result.
-/

end TiltedIsing.Impl.RG
