-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryBudgetedSuccessor
import TiltedIsing.Impl.RG.SelectedFiniteWindowJointTrimMass
import Mathlib.Tactic

/-! # Decomposition of the actual ordinary Taylor-branch budget -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The half-scale mass of all Taylor branches of a single grouped cut.
The outgoing reciprocal is applied within the signed branch. -/
@[expose] noncomputable def finiteWindowGroupedOrdinaryTrimCutMass
    (w : Window) (g : ℝ) (j : ℕ) (κ ρ : ℝ) (U : SelectedPlaneWords)
    {r : ℕ} (p : FiniteWindowGroupedCutIndex r) : ℝ≥0∞ :=
  let T := packet7InitialRadius w.D/2*w.L
  let R := ((2 : ℝ)^j)⁻¹
  let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
  let : Fact (0 < T) := ⟨hT⟩
  let : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  let : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  let K := finiteWindowGroupedCut p.1 p.2
  let d := K.directions (fun i => selectedPlaneDirections ∘ (p.1 i).2)
  let ν := finiteWindowGroupedCutMeasure w g j U Fin.elim0 Fin.elim0 p.1 p.2
  let trim := nativePositionTrimOfPositiveAtMostTwo d K.degree_even K.degree_pos (Nat.zero_le 2)
  let G := nativePositionTrimGeometryT T R hR
  ∑' b : trim.Branch, nativeJetMass T κ ρ (R/2) (R/2) (trim.directions b)
    (((1+zAt w g (j+1))⁻¹ ^ (K.degree / 2)) • trim.measure G ν b)

/-- The budget supplied to the ordinary successor is exactly the sum of the
uncontracted carry, proper unary cuts, and connected cuts. -/
theorem finiteWindowGroupedOrdinaryTrimBranchMass_eq_parts
    (w : Window) (g : ℝ) (j : ℕ) (κ ρ : ℝ) (U : SelectedPlaneWords) :
    let mass (r : ℕ) := finiteWindowGroupedOrdinaryTrimCutMass w g j κ ρ U (r := r)
    finiteWindowGroupedOrdinaryTrimBranchMass w g j κ ρ U =
      (∑' p : FiniteWindowGroupedCutIndex 0,
        if (finiteWindowGroupedCut p.1 p.2).pairs = 0 then mass 0 p else 0) +
      (∑' p : FiniteWindowGroupedCutIndex 0,
        if (finiteWindowGroupedCut p.1 p.2).pairs = 0 then 0 else mass 0 p) +
      ∑' r : ℕ, ∑' p : FiniteWindowGroupedCutIndex (r+1), mass (r+1) p := by
  intro mass
  unfold finiteWindowGroupedOrdinaryTrimBranchMass nativeJetFamilyMass
  rw [ENNReal.tsum_sigma', ENNReal.tsum_sigma']
  change (∑' r : ℕ, ∑' p : FiniteWindowGroupedCutIndex r, mass r p) = _
  rw [tsum_eq_zero_add' ENNReal.summable]
  congr 1
  rw [← ENNReal.tsum_add]
  exact tsum_congr fun p => by split_ifs <;> simp

/-- A proper unary or connected cut pays for its outgoing Taylor branches
at the effective incoming degree weight of the actual divisor. -/
theorem finiteWindowGroupedOrdinaryTrimCutMass_le_of_weightedPretrim
    (w : Window) (g : ℝ) (j : ℕ) (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 ≤ ρ)
    (U : SelectedPlaneWords) {r : ℕ} (p : FiniteWindowGroupedCutIndex r) :
    let T := packet7InitialRadius w.D/2*w.L
    let R := ((2 : ℝ)^j)⁻¹
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
    let : Fact (0 < T) := ⟨hT⟩
    let : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    let K := finiteWindowGroupedCut p.1 p.2
    let d := K.directions (fun i => selectedPlaneDirections ∘ (p.1 i).2)
    let ν := finiteWindowGroupedCutMeasure w g j U Fin.elim0 Fin.elim0 p.1 p.2
    let a := ρ * Real.sqrt (‖(1+zAt w g (j+1))⁻¹‖/2)
    IsFiniteMeasure ν.variation →
    finiteWindowGroupedOrdinaryTrimCutMass w g j κ ρ U p ≤
      32 * ENNReal.ofReal (nativePositionTorusTrimCost κ) * nativeJetMass T κ a R R d ν := by
  intro T R hR hT _ _ K d ν a hν
  let : Fact (0 < T) := ⟨hT⟩
  let : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  have h := selectedFiniteWindowTrim_mass_le_of_engineering w g κ ρ j hκ hρ
    (show 0 ≤ 2 from Nat.zero_le _) (fun _ : Unit => K.degree)
    (fun _ => K.degree_pos) (fun _ => K.degree_even) (fun _ => d) (fun _ => ν) (fun _ => hν)
  dsimp only at h
  have hUnit (F : Unit → ℝ≥0∞) : (∑' t, F t) = F () := by
    rw [tsum_fintype, Fintype.sum_unique]
  rw [nativeJetFamilyMass, ENNReal.tsum_sigma'] at h
  simp only [hUnit, Nat.cast_zero, pow_zero, mul_one] at h
  let V := ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂ν.variation
  let E := ENNReal.ofReal ((a * Real.sqrt R)^K.degree * R^(ordinaryJetOrder d)) * V
  have hPrice : ENNReal.ofReal (4/R^2) * E = 4 * nativeJetMass T κ a R R d ν := by
    dsimp only [E, V, nativeJetMass]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat,
      ← mul_assoc (ENNReal.ofReal (4 : ℝ)), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    congr 2
    simp only [mul_pow, pow_add, add_zero, div_eq_mul_inv]
    ring
  change finiteWindowGroupedOrdinaryTrimCutMass w g j κ ρ U p ≤
    8 * ENNReal.ofReal (nativePositionTorusTrimCost κ) * (ENNReal.ofReal (4/R^2) * E) at h
  rw [hPrice] at h
  refine h.trans_eq ?_
  rw [show (32 : ℝ≥0∞) = 8 * 4 by norm_num]
  ac_rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
