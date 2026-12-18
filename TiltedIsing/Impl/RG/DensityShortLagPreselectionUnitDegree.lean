-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagUniformUnitPrices
public import TiltedIsing.Impl.RG.RouteBItem5PreselectionFloor

public section

namespace TiltedIsing.Impl.RG.Weak51

open Packet3 Packet3.Item5PrescribedExpansion

local notation "unitPrices" => packet8RouteBItem5CostAndFiniteUnitAt_withDegree_of_uniformUnitJet
local notation "pricesAt" => packet8RouteBItem5PricesAt

/-- Fix the wide degree from the certificate that also retains the uniform
finite unit bound, using the support and the causal prices. -/
@[expose] noncomputable def packet8ShortLagPreselectionUnitDegree
    (sp u q i g : P188.Pos) : ℝ :=
  let p := pricesAt sp u q i g
  let H := unitPrices p.1.property p.2.1.property p.2.2.property
    one_pos one_pos zero_le_one one_pos (show 0 ≤ 16 * sp.val by positivity [sp.property])
  2 * H.choose_spec.choose_spec.choose_spec.choose

/-- The degree used in the guard is the same one used in the finite unit
bound and the common predecessor budgets. -/
theorem packet8ShortLagPreselectionUnitDegree_spec (sp u q i g : P188.Pos) :
    let p := pricesAt sp u q i g
    let degree := packet8ShortLagPreselectionUnitDegree sp u q i g
    ∃ k κ τ b ε B₀ C : ℝ, degree = 2 * b ∧ 0 < ε ∧ ε ≤ 1 ∧
      1 ≤ b ∧ 1 ≤ B₀ ∧ 0 ≤ C ∧ 0 < κ ∧
      κ ≤ physical_tendsto_centeredPrefix_of_admissible_and_commonPredecessors.choose ∧
      0 ≤ τ ∧ κ + 12 * τ ≤ k ∧ (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ k ∧
      4 * (Real.sqrt p.2.1.val / b) ≤ 9 / 100 ∧ 8 * Real.sqrt p.2.1.val ≤ b / 2 ∧
      ∀ AD : AdaptedInfraredCutoffData,
        let D := physicalKernelChart AD false
        (∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖) ≤ 16 * sp.val →
        Packet8RouteBItem5CostAt D p.1.val p.2.1.val p.2.2.val 1 1 1 1 k degree ε ∧
        Item5FiniteUnitBound D k 1 1 1 1 p.1.val p.2.1.val 1 κ τ b degree ε C ∧
        (∀ m : ℕ, ∃ E ET S ST : ℝ, 0 ≤ S ∧ 0 ≤ ST ∧
          Item5CommonPredecessorBounds D k 1 1 1 1 p.1.val p.2.1.val 1 κ τ b ε B₀ m E ET S ST) := by
  intro p degree
  let H := unitPrices p.1.property p.2.1.property p.2.2.property
    one_pos one_pos zero_le_one one_pos (show 0 ≤ 16 * sp.val by positivity [sp.property])
  let k := H.choose
  let κ := H.choose_spec.choose
  let τ := H.choose_spec.choose_spec.choose
  let b := H.choose_spec.choose_spec.choose_spec.choose
  obtain ⟨ε, B₀, C, hε, hε₁, hb, hB, hC, hκ, hCap, hτ, hWide, hLine, hDegree, hVac, hChart⟩ :=
    H.choose_spec.choose_spec.choose_spec.choose_spec
  have hEq : degree = 2 * b := rfl
  refine ⟨k, κ, τ, b, ε, B₀, C, hEq, hε, hε₁, hb, hB, hC, hκ, hCap, hτ,
    hWide, hLine, hDegree, hVac, ?_⟩
  intro AD D hJet
  obtain ⟨hCost, hUnit, hPred, _⟩ := hChart AD hJet
  exact ⟨hEq ▸ hCost, hEq ▸ hUnit, hPred⟩

/-- The uniform-unit degree supplies its own positive preselection scale cap. -/
@[expose] noncomputable def packet8ShortLagPreselectionUnitDegreeCap
    (sp u q i g : P188.Pos) : P188.Pos :=
  packet8RouteBItem5DegreeScaleCap ⟨packet8ShortLagPreselectionUnitDegree sp u q i g, by
    obtain ⟨_, _, _, b, _, _, _, hbEq, _, _, hb, _⟩ :=
      packet8ShortLagPreselectionUnitDegree_spec sp u q i g
    rw [hbEq]
    positivity⟩

/-- Read the uniform-unit degree guard on a member selected under its cap. -/
theorem packet8ShortLagPreselectionUnitDegreeCap_selection
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {sp : P188.Pos}
    (S : P188.Selection F W sp) (u q i g : P188.Pos)
    (hs : S.s.val ≤ (packet8ShortLagPreselectionUnitDegreeCap sp u q i g).val) :
    packet8ShortLagPreselectionUnitDegree sp u q i g * Real.sqrt (S.s.val / 2) ≤ 1 :=
  packet8RouteBItem5DegreeScaleCap_selection S _ hs

end TiltedIsing.Impl.RG.Weak51
