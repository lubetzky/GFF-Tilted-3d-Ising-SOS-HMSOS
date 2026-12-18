-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityCurvatureComparison
public import TiltedIsing.Impl.RG.DensityShortLagProduction

/-! # Curvature comparison with the actual ordinary endpoint price -/

public section

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Filter
open scoped Topology

/-- The tagged curvature comparison uses the ordinary endpoint price of
the two runs, which can be smaller than their common admissibility
threshold. All terms without an ordinary endpoint cancel. -/
theorem norm_unitMatrix_sub_le_of_fixedPriceCurvatureEndpointBudget
    {D : KernelChart} (Z Y : Item5PrescribedExpansion D)
    {κWide ρ Cend Cz Cs c₁ cΓ M κ τ b bWide ε C δ q : ℝ} {a : ℕ → ℝ}
    (hFinite : Item5FiniteUnitBound D κWide ρ Cend Cz Cs c₁ cΓ M κ τ b bWide ε C)
    (hValid : ∀ j, D.sampler.Valid D.shell (j + 1))
    (hτ : 0 ≤ τ) (hWide : κ + 12 * τ ≤ κWide)
    (hLine : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide) (hb : b ≤ bWide)
    (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hq : 0 ≤ q)
    {j k : ℕ} (hk : k ≤ j) (e : CoefficientRgEdge) (v w v' w' : Fin 2)
    (hZ : Z.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ 0 j)
    (hY : Y.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ 0 j)
    (hPair : Z.DifferenceBudget Y κWide bWide ρ c₁ cΓ M 0 0 a j)
    (hOrd : Z.ordinary = Y.ordinary) (hHist : Z.history = Y.history) (hOut : Z.outgoing = Y.outgoing)
    (hZEnd : Z.OrdinaryEndpointBudget κWide bWide j Set.univ q)
    (hYEnd : Y.OrdinaryEndpointBudget κWide bWide j Set.univ q) :
    let o := Item5Observation.unit k e v w v' w'
    Tendsto (fun F : Item5Cutoff => Item5Observation.finite Z.toPrimitive F.1 F.2 j o)
      Item5Cutoff.exhaustion (𝓝 (Z.unitMatrix j k e (v', w') (v, w))) →
    Tendsto (fun F : Item5Cutoff => Item5Observation.finite Y.toPrimitive F.1 F.2 j o)
      Item5Cutoff.exhaustion (𝓝 (Y.unitMatrix j k e (v', w') (v, w))) →
    ‖Y.unitMatrix j k e (v', w') (v, w) - Z.unitMatrix j k e (v', w') (v, w)‖ ≤
      C * q * memory (1/4) j k * activities j (1/4) 0 a := by
  intro o hZLim hYLim
  let A := Item5Observation.addressChronological Z.toPrimitive Y.toPrimitive j o
  let keep (i : A.Ix) := ∃ t, t ∈ A.ordinaryEndpoints i
  refine Z.norm_unitMatrix_sub_le_of_retainedMarkedMass Y hValid j k e v w v' w' (τ := τ)
    hZLim hYLim keep ?_ ?_
  · intro F
    exact Item5AddressFamily.sum_untagged_eq_zero_of_hasOrdinaryEndpoint
      (Item5Observation.addressChronological_unit_hasOrdinaryEndpoint_of_pairingChange
        Z.toPrimitive Y.toPrimitive hOrd hHist hY.1 hOut j k e v w v' w' F)
  · intro F
    exact hFinite Z Y k e v w j F Set.univ hτ hWide hLine hb hδ hδε hq hZ hY hPair
      hZEnd hYEnd j le_rfl hk v' w' true keep (fun _ => ∅) (by
        intro i hi _
        obtain ⟨t, ht⟩ := hi
        exact ⟨t, ht, Set.mem_univ _⟩)

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
