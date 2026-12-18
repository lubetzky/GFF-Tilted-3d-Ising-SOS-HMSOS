-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryRowsAtSuccessor
import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryRowsAtRawPrice
import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryRowsAtContracted
import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryRowsAtCarry
import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryBudgetClosure

/-! # One irrelevant Taylor budget at physical and auxiliary periods -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- One degree reserve and one small split cap propagate the irrelevant
Taylor budget at every depth and at either evaluation period. The
incoming cap is on the actual signed prepared rows. -/
theorem rowsAt_irrelevantBranches_le_of_fixedBudget
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ κ ρmin : ℝ, 0 < κ → κ ≤ κ₀ → ∃ ρ ε : ℝ, 0 < ρ ∧ ρmin ≤ ρ ∧ 0 < ε ∧
    ∀ (m : ℝ), 0 ≤ m → m ≤ ε →
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g L S : ℝ)
      (hL : 0 < L) (hS : 0 < S) (N j : ℕ) (v : ∀ y : SectorWord 0, VM y.1 0),
      let w : Window := ⟨packet7C3SelectedChart P i,L,hL,N⟩
      let T := packet7InitialRadius w.D/2*S
      let R := ((2 : ℝ)^j)⁻¹
      let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
      let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) hS
      letI : Fact (0 < T) := ⟨hT⟩
      letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
      letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
      let z := zAt w g j
      let ζ := 1+zAt w g (j+1)
      let U := finiteWindowOrdinaryAsPlaneWords v
      let B := ENNReal.ofReal (m/2)
      let I := Σ r, FiniteWindowGroupedCutIndex r
      let K (k : I) := finiteWindowGroupedCut k.2.1 k.2.2
      let trim (k : I) := (K k).trim (fun l => selectedPlaneDirections ∘ (k.2.1 l).2)
        (nativePositionSourceDegree_le 0)
      let ν (k : I) := finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio w.D z j S) U k.2
      ‖z‖ ≤ 1/2 → 1 ≤ R*S → 1 < R*T → ‖ζ⁻¹‖ ≤ 201/200 →
      RowsAt w g κ ρ j S hS B B v →
      nativeJetFamilyMass (fun k : NativePositionTrimFamilyLabel trim => (K k.1).degree)
        T κ ρ (R/2) (R/2) (fun k => (trim k.1).directions k.2)
        (nativePositionTrimFamily trim (nativePositionTrimGeometryT T R hR) ζ ν) ≤ B := by
  classical
  obtain ⟨κa,hκa,hCarry⟩ := rowsAt_uncontractedBranches_le P
  obtain ⟨bC,Γ,κb,C,hbC,hΓ,hκb,hC,hContracted⟩ :=
    selectedFiniteWindowOrdinaryContractedBranchesAt_le_of_wordPrice P
  refine ⟨min κa κb,lt_min hκa hκb,?_⟩
  intro κ ρmin hκ hκmax
  let θ := 2*(bC/Γ)
  have hθ : 0 ≤ θ := by dsimp only [θ]; positivity
  obtain ⟨ρ,ε,hρ,hρmin,hρΓ,hε,hBudget⟩ := finiteWindowOrdinaryReservedBudget_exists
    κ Γ θ ρmin (zero_le_one.trans hΓ) hθ C hC
  refine ⟨ρ,ε,hρ,hρmin,hε,?_⟩
  intro m hm hmε i g L S hL hS N j v w T R hR hT z ζ U B I K trim ν hz hSide hSize hζ hv
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  have hBB : B+B < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,ENNReal.ofReal_lt_top⟩
  obtain ⟨hM,hAct⟩ := rowsAt_wordMass_activity_le w g κ ρ S hρ hS j B B hBB v hv
  obtain ⟨hSmall,hBound⟩ := hBudget m hm hmε
  let M := WordMassAt w κ j S hS v
  let x := ∑' q, envelopeActivity ρ 1 j M q
  have hθx : ENNReal.ofReal θ*(2*x) ≤ (2 : ℝ≥0∞)⁻¹ :=
    (mul_le_mul' le_rfl (mul_le_mul' le_rfl hAct)).trans hSmall
  have hProper := hContracted i S hS z ζ j κ ρ hκ (hκmax.trans (min_le_right ..))
    hρΓ hz hSide hζ U M hM (fun _ => le_rfl) hθx
  have hSingle := hCarry i g L S hL hS N j κ ρ B B v
    hκ.le (hκmax.trans (min_le_left ..)) hρ hz hSide hSize hζ hBB hv
  let mass (k : I) := ∑' l : (trim k).Branch, nativeJetMass T κ ρ (R/2) (R/2) ((trim k).directions l)
    (ζ⁻¹ ^ ((K k).degree/2) • (trim k).measure (nativePositionTrimGeometryT T R hR) (ν k) l)
  let carry (k : I) := if k.1 = 0 ∧ (K k).pairs = 0 then mass k else 0
  let contracted (k : I) := if k.1 ≠ 0 ∨ 0 < (K k).pairs then mass k else 0
  have hPart (k : I) : mass k = carry k + contracted k := by
    by_cases h : k.1 = 0 <;> by_cases h' : (K k).pairs = 0
    · simp [carry,contracted,h,h']
    · simp [carry,contracted,h,h',Nat.pos_of_ne_zero h']
    · simp [carry,contracted,h]
    · simp [carry,contracted,h]
  have hCarrySum : (∑' k, carry k) =
      ∑' k : FiniteWindowGroupedCutIndex 0, if (K ⟨0,k⟩).pairs = 0 then mass ⟨0,k⟩ else 0 := by
    rw [ENNReal.tsum_sigma' carry, tsum_eq_zero_add' ENNReal.summable]
    simp [carry]
  have hSplit : (∑' k, mass k) =
      (∑' k : FiniteWindowGroupedCutIndex 0, if (K ⟨0,k⟩).pairs = 0 then mass ⟨0,k⟩ else 0) +
      ∑' k, contracted k := by
    rw [tsum_congr hPart, ENNReal.tsum_add, hCarrySum]
  unfold nativeJetFamilyMass
  change (∑' k : NativePositionTrimFamilyLabel trim, nativeJetMass T κ ρ (R/2) (R/2)
    ((trim k.1).directions k.2)
    (ζ⁻¹ ^ ((K k.1).degree/2) • (trim k.1).measure (nativePositionTrimGeometryT T R hR) (ν k.1) k.2)) ≤ B
  rw [ENNReal.tsum_sigma']
  change (∑' k, mass k) ≤ B
  rw [hSplit]
  exact (add_le_add hSingle (hProper.trans (by gcongr))).trans hBound

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
