-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.OverlapGasDecay
public import TiltedIsing.Impl.Sos.OverlapGasCovariance

/-! # Total variation switching for complete component lists
the proof of Proposition 6.18 [`prop:sos-conditional-locality`]. A local state is the actual finite set of full types
meeting the observation region. The supremum convention is TV = sup_E
|P(E)-Q(E)|. No normalization or mark data is replaced by a scalar proxy.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos.Overlap.TypeGas
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
variable {G : GasTypeCarrier} {z : G.Carrier → NNReal} {L M : Set G.Carrier}

/-- The complete present full types in the observed type set. -/
def localTypeList (A : Set G.Carrier) (X : Finset G.Carrier) : Finset G.Carrier :=
  X.filter fun d => d ∈ A

/-- Total variation of local full-type lists, as the supremum over events. -/
def localTypeVariation (π : Law z L) (ρ : Law z M) (A : Set G.Carrier) : ENNReal :=
  ⨆ E : Set (Finset G.Carrier), ENNReal.ofReal
    |expectation π (fun X => if localTypeList A X ∈ E then 1 else 0) -
      expectation ρ (fun X => if localTypeList A X ∈ E then 1 else 0)|

/-- The probability of the actual switching connection event in two copies. -/
def switchConnectionProbability (π : Law z L) (ρ : Law z M) (A : Set G.Carrier) : ℝ :=
  ∑' p : GasAllowedPair (G := G) L M,
    if gasSwitchExceptional (G := G) A p then pairProbability π ρ p else 0

/-- Local-list indicators are observables of precisely the full types in A. -/
theorem localTypeList_indicator_observable (A : Set G.Carrier)
    (E : Set (Finset G.Carrier)) :
    ObservableOn A (fun X => if localTypeList A X ∈ E then (1:ℝ) else 0) := by
  intro X Y hXY
  have he : localTypeList A X = localTypeList A Y := by
    ext d
    have hd := congrArg (fun S : Set G.Carrier => d ∈ S) hXY
    simpa only [localTypeList,Finset.mem_filter,Set.mem_inter_iff,Finset.mem_coe] using iff_of_eq hd
  change (if localTypeList A X ∈ E then (1:ℝ) else 0) =
    (if localTypeList A Y ∈ E then (1:ℝ) else 0)
  rw [he]

/-- Total variation is at most twice the two-copy connection probability,
for arbitrary full component types and their actual normalized overlap gas. -/
theorem localTypeVariation_le_switchConnection (π : Law z L) (ρ : Law z M)
    (A : Set G.Carrier) :
    localTypeVariation π ρ A ≤ ENNReal.ofReal (2 * switchConnectionProbability π ρ A) := by
  apply iSup_le
  intro E
  apply ENNReal.ofReal_le_ofReal
  have hb (X : Finset G.Carrier) : |if localTypeList A X ∈ E then (1:ℝ) else 0| ≤ 1 := by
    split <;> norm_num
  simpa only [mul_one,switchConnectionProbability] using
    piDecay_family π ρ A (fun X => if localTypeList A X ∈ E then (1:ℝ) else 0)
      (localTypeList_indicator_observable A E) 1 (by norm_num)
      (fun X => hb X.1.1) (fun X => hb X.1.1)

end
end TiltedIsing.Impl.Sos.Overlap.TypeGas
end
