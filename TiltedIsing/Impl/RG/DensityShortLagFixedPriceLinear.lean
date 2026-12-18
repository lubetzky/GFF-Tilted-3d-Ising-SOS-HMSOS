-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteReadoutReserve
public import TiltedIsing.Impl.RG.DensityShortLagUnitBudget
import TiltedIsing.Impl.RG.DensityShortLagProduction

public section

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

variable {D : KernelChart}

open Filter
open scoped ENNReal Topology

/-- Erasing the source schedule preserves the finite unit observation at
each cutoff. The prescribed insertion replaces that schedule. -/
theorem withoutSources_finiteUnit (X : Item5PrescribedExpansion D) (F : Item5Cutoff)
    (j k : ℕ) (e : CoefficientRgEdge) (v w v' w' : Fin 2) :
    Item5Observation.finite X.withoutSources.toPrimitive F.1 F.2 j (.unit k e v w v' w') =
      Item5Observation.finite X.toPrimitive F.1 F.2 j (.unit k e v w v' w') := by
  cases X
  rfl

/-- At the fixed Item 5 prices, the linear unit comparison uses the
ordinary endpoint defect, local history and pairing variation. -/
theorem norm_unitMatrix_sub_le_of_fixedPriceOrdinary
    (X Y : Item5PrescribedExpansion D)
    {κWide ρ Cend Cz Cs c₁ cΓ M κ τ b bWide ε C δ aIn : ℝ} {a : ℕ → ℝ}
    (hFinite : Item5FiniteUnitBound D κWide ρ Cend Cz Cs c₁ cΓ M κ τ b bWide ε C)
    (hValid : ∀ j, D.sampler.Valid D.shell (j + 1))
    (hτ : 0 ≤ τ) (hWide : κ + 12 * τ ≤ κWide)
    (hLine : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide) (hb : b ≤ bWide)
    (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hIn : 0 ≤ aIn)
    {j k : ℕ} (hk : k ≤ j) (e : CoefficientRgEdge) (v w v' w' : Fin 2)
    (hX : X.withoutSources.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ 0 j)
    (hY : Y.withoutSources.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ 0 j)
    (hOrd : wickJoinedNormAt (X.ordinary.add (Y.ordinary.smul (-1))) κWide bWide
      (infraredScale D.shell 0) ≤ ENNReal.ofReal aIn)
    (hHist : ∀ t ≤ j, 0 ≤ a t ∧
      ‖(X.history t).1 - (Y.history t).1‖ + ‖(X.history t).2 - (Y.history t).2‖ +
        ‖X.outgoing t - Y.outgoing t‖ ≤ a t)
    (hCov : ∀ t ≤ j, X.RelativePairing Y t κWide c₁ cΓ M (a t)) :
    let o := Item5Observation.unit k e v w v' w'
    Tendsto (fun F : Item5Cutoff => Item5Observation.finite X.toPrimitive F.1 F.2 j o)
      Item5Cutoff.exhaustion (𝓝 (X.unitMatrix j k e (v', w') (v, w))) →
    Tendsto (fun F : Item5Cutoff => Item5Observation.finite Y.toPrimitive F.1 F.2 j o)
      Item5Cutoff.exhaustion (𝓝 (Y.unitMatrix j k e (v', w') (v, w))) →
    ‖Y.unitMatrix j k e (v', w') (v, w) - X.unitMatrix j k e (v', w') (v, w)‖ ≤
      C * memory (1 / 4) j k * activities j (1 / 4) aIn a := by
  intro o hXLim hYLim
  rw [← X.withoutSources_unitMatrix] at hXLim ⊢
  rw [← Y.withoutSources_unitMatrix] at hYLim ⊢
  have hDiff := X.withoutSources_differenceBudget_of_ordinary Y (ρ := ρ) hIn hOrd hHist hCov
  have hEmpty (P : Item5PrescribedExpansion D) :
      P.OrdinaryEndpointBudget κWide bWide j ∅ 1 :=
    ⟨fun h => (Set.notMem_empty _ h).elim, fun _ _ h => (Set.notMem_empty _ h).elim⟩
  apply X.withoutSources.norm_unitMatrix_sub_le_of_markedMass Y.withoutSources
    hValid j k e v w v' w' (τ := τ)
    (hXLim.congr fun F => (X.withoutSources_finiteUnit F j k e v w v' w').symm)
    (hYLim.congr fun F => (Y.withoutSources_finiteUnit F j k e v w v' w').symm)
  intro F
  simpa only [Bool.false_eq_true, ite_false, mul_one] using
    hFinite X.withoutSources Y.withoutSources k e v w j F ∅ hτ hWide hLine hb hδ hδε
      zero_le_one hX hY hDiff (hEmpty _) (hEmpty _) j le_rfl hk v' w' false
      (fun _ => True) (fun _ => ∅) (fun _ _ h => (Bool.false_ne_true h).elim)

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
