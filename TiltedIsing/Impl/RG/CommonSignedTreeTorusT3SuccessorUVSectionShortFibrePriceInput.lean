-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceStoppedSelection
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionShortInput

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Transfer Weak51 PhysicalT3Successor
open scoped Classical ENNReal NNReal Topology

local notation "Pos" => {x : ℝ // 0 < x}

/-- Install the selected fibre-price budget and common rate on component zero.
The stopped selector's common floor applies to every receiving tuple, and the
finite-fibre accounting is the only additional short-side input. -/
theorem s8Selection_shortInput_of_shortFibrePrice
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W)
    {a p budget : ℝ} (hShort : S8SelectedShortCaps S a p) (hBudget : 0 < budget)
    {N Nseed : ℕ} (hSeed : N ≤ Nseed)
    (rates : Fin 6 → Pos) (budgets : Fin 6 → ℝ≥0)
    (hAccounting : ∀ β : ℝ, ∀ x : S8ReceiverTuple S Nseed β,
      UVSectionS8ShortFiniteFibreAccounting (s8DatumOfTuple S x).toPhysicalDatum S.κ S.ρ)
    (hPrice : ∀ᶠ β : ℝ in atTop, ∀ n : ℕ, N ≤ n → ∀ x : S8ReceiverTuple S n β,
      let d := (s8DatumOfTuple S x).toPhysicalDatum
      ∃ price : ∀ k, UVSmallTupleCarrier (F.D.slice β) d.T k → ℝ≥0∞,
        UVSectionS8ShortFibrePrice d S.κ S.ρ price ∧
        (∑' k, ∑' z, price k z) ≤ ENNReal.ofReal (budget * coefficientRgMovingScale S.Cd S.cd β *
          Real.exp (-(a / (2 * Real.sqrt (24 * S.H.val))) *
            Real.sqrt (d.T.scale * (S.s.val / 2))) / 2)) :
    let short := a / (2 * Real.sqrt (24 * S.H.val))
    let common := uvSectionS8CommonRate short (s8ComponentRate S rates 1) S.planeRate
      (rates 2).val (rates 3).val (rates 4).val
    ∃ rate₀ : Pos, rate₀.val = common ∧
      let R := s8ComponentRate S (Function.update rates 0 rate₀)
      let B := s8ComponentBudget S (Function.update budgets 0 budget.toNNReal)
      ShortInput S.P (fun β (x : S8ReceiverTuple S Nseed β) => x.p.T)
        (fun _ x => x.rows S) S.κ S.ρ S.Cd S.cd (R 0) (B 0) := by
  -- The short input producer now proves the accounting identity internally.
  clear hAccounting
  intro short common
  have hShortRate : 0 < short := by
    dsimp [short]
    have ha := hShort.rate_pos
    have hH := S.H.property
    positivity
  have hRate (j : Fin 6) : 0 < s8ComponentRate S rates j :=
    (s8CommonRate S rates).property.trans_le (Finset.inf'_le _ (Finset.mem_univ j))
  have hPlane : 0 < S.planeRate := by
    simpa [s8ComponentRate] using hRate 5
  have hCommon : 0 < common := (uvSectionS8CommonRate_pos_le_short
    hShortRate (hRate 1) hPlane (rates 2).property (rates 3).property (rates 4).property).1
  refine ⟨⟨common, hCommon⟩, rfl, ?_⟩
  let datum := fun β (x : S8ReceiverTuple S Nseed β) => (s8DatumOfTuple S x).toPhysicalDatum
  let Price := fun β (x : S8ReceiverTuple S Nseed β) =>
    (∀ k, UVSmallTupleCarrier (F.D.slice β) (datum β x).T k → ℝ≥0∞)
  let Pays := fun β (x : S8ReceiverTuple S Nseed β) (price : Price β x) =>
    UVSectionS8ShortFibrePrice (datum β x) S.κ S.ρ price ∧
      (∑' k, ∑' z, price k z) ≤ ENNReal.ofReal (budget * coefficientRgMovingScale S.Cd S.cd β *
        Real.exp (-short * Real.sqrt ((datum β x).T.scale * (S.s.val / 2))) / 2)
  let price : ∀ β x, Price β x := fun β x =>
    if h : ∀ x : S8ReceiverTuple S Nseed β, ∃ q, Pays β x q
    then Classical.choose (h x)
    else fun _ _ => 0
  have hPays : ∀ᶠ β : ℝ in atTop, ∀ x, Pays β x (price β x) := by
    filter_upwards [hPrice] with β hβ
    have h : ∀ x : S8ReceiverTuple S Nseed β, ∃ q, Pays β x q := hβ Nseed hSeed
    intro x
    simpa only [price, dite_eq_left h] using Classical.choose_spec (h x)
  have hρ : 0 < S.ρ := (by norm_num : (0 : ℝ) < 2).trans_le S.rho
  have hInput := uvSectionS8ShortInput_of_shortFibrePrice (fun β => F.D.slice β) S.P datum
    S.κ S.ρ S.Cd S.cd short (s8ComponentRate S rates 1) S.planeRate
    (rates 2).val (rates 3).val (rates 4).val (fun _ => budget) price
    (hPays.mono fun _ h x => (h x).1) (hPays.mono fun _ h x => (h x).2)
    hρ S.Cd.property hBudget hShortRate (hRate 1) hPlane
    (rates 2).property (rates 3).property (rates 4).property
  have hR : s8ComponentRate S (Function.update rates 0 ⟨common, hCommon⟩) 0 = common := by
    simp [s8ComponentRate]
  have hB : s8ComponentBudget S (Function.update budgets 0 budget.toNNReal) 0 = budget := by
    simp [s8ComponentBudget, Real.coe_toNNReal _ hBudget.le]
  dsimp only
  rw [hR, hB]
  exact hInput

end TiltedIsing.Impl.RG.Packet3
