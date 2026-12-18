-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedCap
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneSharedAtoms
import TiltedIsing.Impl.Reference.PositionPlaneShellRatio

/-! # First grouped plane tables with a seed-dependent mass bound -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The first outgoing tables have a linear bound in the seed and atom
prices. Their difference can therefore be initialized before the cap
for the guarded positive-depth trajectory is chosen. -/
theorem selectedStagedFirstPlaneTables_of_seed_and_atomPrice
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ : ℝ, ∃ t : ℝ≥0∞, 1 ≤ Γ ∧ 0 < κ₀ ∧ t < ⊤ ∧
    ∀ κ ρ : ℝ, 0 < κ → κ ≤ κ₀ → 16 * Real.sqrt Γ ≤ ρ →
    ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (z z' : ℂ)
      (u v : ∀ q : SectorWord 0, VM q.1 0) (a : NativePositionLocalLabel 0 → ℂ)
      (x y : ℝ≥0∞),
      let D := packet7C3SelectedChart P i
      let mass (j : ℕ) := nativeJetPlaneFamilyMass (fun p : SectorWord 0 => p.1) κ ρ
        (stagedScale j) (stagedScale j) (fun p => selectedPlaneDirections ∘ p.2.1)
      let weight (l : NativePositionLocalLabel 0) :=
        ENNReal.ofReal (nativeJetContactWeight 0 ρ (stagedScale 0/2)
          (nativePositionLocalWordLabels.directions 0 l))
      ‖z‖ < 1/4 → 1+z' ≠ 0 → ‖(1+z')⁻¹‖ ≤ 201/200 →
      x ≤ 1 → y < ⊤ → t*(2*x) ≤ (2 : ℝ≥0∞)⁻¹ →
      mass 0 u ≤ x → mass 0 v ≤ x → (∑ l, weight l * ‖a l‖ₑ) ≤ y →
      ∃ u' v' : ∀ q : SectorWord 0, VM q.1 0,
        StagedOrdinaryGroupedPlaneStep D z (1+z') 0 (finiteWindowOrdinaryAsPlaneWords u) a u' ∧
        StagedOrdinaryGroupedPlaneStep D z (1+z') 0 (finiteWindowOrdinaryAsPlaneWords v) a v' ∧
        (∀ q, q.1 = 0 → u' q = 0 ∧ v' q = 0) ∧
        mass 1 u' ≤ C*x+y ∧ mass 1 v' ≤ C*x+y ∧
        mass 1 (u'-v') ≤ 2*(C*x+y) ∧
        ∀ q, ¬ 3 ≤ q.1/2 + ordinaryJetOrder (selectedPlaneDirections ∘ q.2.1) →
          u' q = VectorMeasure.dirac 0 (u' q univ) ∧ u' q = v' q := by
  classical
  obtain ⟨B,Γ,κ₀,K,hB,hΓ,hκ₀,hK,Hrows⟩ := finiteWindowStagedPlaneRows_mass_le_of_sharedAtoms P
  let t := ENNReal.ofReal (2*(B/Γ))
  refine ⟨Γ,κ₀,t,hΓ,hκ₀,ENNReal.ofReal_lt_top,?_⟩
  intro κ ρ hκ hκ₀' hρ
  let T : ℝ≥0∞ :=
    32 * ENNReal.ofReal (1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2)
  let U := ENNReal.ofReal (16*Γ/ρ^2)
  let C := T + T*(U+4*K*t)
  have hC : C < ⊤ := by dsimp [C,T,U,t]; finiteness
  refine ⟨C,hC,?_⟩
  intro i z z' u v a x y D mass weight hz hζ hDiv hx hy hSmall hu hv ha
  have hxFin : x < ⊤ := hx.trans_lt ENNReal.one_lt_top
  have hCap : C*x+y < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hC hxFin,hy⟩
  have hρpos : 0 < ρ := (mul_pos (by norm_num : 0 < (16 : ℝ))
    (Real.sqrt_pos.mpr (zero_lt_one.trans_le hΓ))).trans_le hρ
  have hQuad : K*t*(2*x)^2 ≤ (4*K*t)*x := by
    calc
      K*t*(2*x)^2 = (4*K*t)*(x*x) := by ring
      _ ≤ (4*K*t)*x := mul_le_mul' le_rfl
        ((mul_le_mul' hx le_rfl).trans_eq (one_mul x))
  have hPrice : T*x + T*(U*x+K*t*(2*x)^2) + (∑ l, weight l * ‖a l‖ₑ) ≤ C*x+y := by
    refine (add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add le_rfl hQuad))) ha).trans_eq ?_
    dsimp only [C]
    ring
  have first (parent : ∀ q : SectorWord 0, VM q.1 0) (hParent : mass 0 parent ≤ x) :=
    finiteWindowStagedPlaneSuccessor_of_commonAtoms_and_rowMass D z (1+z') 0 κ ρ hκ.le hρpos
      (finiteWindowOrdinaryAsPlaneWords parent) a (C*x+y) hCap
      ((Hrows i z z' 0 κ ρ parent a x hκ hκ₀' hρ hz hζ hDiv hxFin hParent hSmall
        (fun h => (Nat.lt_irrefl _ h).elim)).trans hPrice)
  obtain ⟨u',hU,hUz,hUm,hUa⟩ := first u hu
  obtain ⟨v',hV,hVz,hVm,_⟩ := first v hv
  refine ⟨u',v',hU,hV,fun q hq => ⟨hUz q hq,hVz q hq⟩,hUm,hVm,?_,?_⟩
  · have h := nativeJetPlaneFamilyMass_sub_le (m := 0) (fun q : SectorWord 0 => q.1)
      κ ρ (stagedScale 1) (stagedScale 1) (fun q => selectedPlaneDirections ∘ q.2.1) u' 0 v'
    rw [sub_zero, zero_sub] at h
    have hNeg : mass 1 (-v') = mass 1 v' := by
      simp only [mass,nativeJetPlaneFamilyMass,Pi.neg_apply,VectorMeasure.variation_neg]
    rw [show nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) κ ρ
      (stagedScale 1) (stagedScale 1) (fun q => selectedPlaneDirections ∘ q.2.1)
        (-v') = mass 1 v' from hNeg] at h
    exact (h.trans (add_le_add hUm hVm)).trans_eq (two_mul _).symm
  · intro q hq
    exact ⟨hUa q hq,StagedOrdinaryGroupedPlaneStep.relevant_eq_of_commonAtoms D z (1+z') 0
      (finiteWindowOrdinaryAsPlaneWords u) (finiteWindowOrdinaryAsPlaneWords v) a u' v' hU hV q hq⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
