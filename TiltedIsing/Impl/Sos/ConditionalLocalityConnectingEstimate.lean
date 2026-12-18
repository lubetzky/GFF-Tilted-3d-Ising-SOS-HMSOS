-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ConditionalLocalityConnectingInputs
public import TiltedIsing.Impl.Sos.OverlapGasPairMeasure
public import TiltedIsing.Impl.Sos.LabelledConnectingUnionBudget

/-! # Connecting probabilities for the complete SOS history gas
the proof of Proposition 6.18 [`prop:sos-conditional-locality`]. The only source dependency is the exact mixed-envelope
statement. The event containment argument is separated as a generic helper;
its quantitative estimate has no unsummed activity or witness premise.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Interface.QuotientBudget MeasureTheory Filter Topology
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance connectingEstimateTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The actual occurrence of specified complete collections in the two samples. -/
def SosCompletePairOccurs {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    {B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    {L M : Set (SosOverlapComponent B φ hφ)}
    (ξ : SosCompleteTwoCopyIndex B φ hφ)
    (p : Overlap.TypeGas.GasAllowedPair (G := sosOverlapGasCarrier B φ hφ) L M) : Prop :=
  ξ.1.1 ⊆ p.1.1.1 ∧ ξ.2.1 ⊆ p.2.1.1

set_option backward.isDefEq.respectTransparency false in
/-- The enhanced connecting budget for any actual event supplied by a
long connected union of full histories. This is a generic event helper;
its containment condition is verified for the locality events separately. -/
theorem sosConnectingUnionEstimate_of_mixedEnvelopes
    (hMixed : SosMixedEnvelopesStatement) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ᶠ β : ℝ in atTop, ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n:ℕ) →
        ∀ (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
          (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
          (L M : Set (SosOverlapComponent B φ hφ))
          (π : Overlap.TypeGas.Law (G := sosOverlapGasCarrier B φ hφ) (sosOverlapGasActivity B φ hφ) L)
          (ρ : Overlap.TypeGas.Law (G := sosOverlapGasCarrier B φ hφ) (sosOverlapGasActivity B φ hφ) M),
        ∀ [MeasurableSpace (Overlap.TypeGas.GasAllowedPair (G := sosOverlapGasCarrier B φ hφ) L M)]
          [MeasurableSingletonClass (Overlap.TypeGas.GasAllowedPair (G := sosOverlapGasCarrier B φ hφ) L M)]
          (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) (r : ℝ)
          (E : Set (Overlap.TypeGas.GasAllowedPair (G := sosOverlapGasCarrier B φ hφ) L M)),
        (∀ p ∈ E, ∃ x ∈ A, ∃ ξ : SosCompleteTwoCopyIndex B φ hφ,
          SosCompletePairOccurs ξ p ∧ x ∈ sosCompleteTwoCopySupport B φ hφ ξ ∧
          ((honeycombTorus n Θ₁ Θ₂).induce (sosCompleteTwoCopySupport B φ hφ ξ : Set _)).Connected ∧
          ⌈r/16⌉₊ ≤ sosConnectionDiameter n Θ₁ Θ₂ (sosCompleteTwoCopySupport B φ hφ ξ)) →
        (Overlap.TypeGas.pairLaw (G := sosOverlapGasCarrier B φ hφ) (z := sosOverlapGasActivity B φ hφ) (L := L) (M := M) π ρ).toMeasure E ≤ ENNReal.ofReal
          (C*A.card*Real.exp (-c*β^(3/10:ℝ)*r) +
            ∑ x ∈ A, referenceIndicator (sosReferenceWitnessEvent β n Θ₁ Θ₂ x
              ⌈historyRadius β*r/1024000⌉₊ (sosPhysicalReferenceEdgeSet φ))) := by
  obtain ⟨k,b,hk,hb0,hb,hbudget⟩ := sosCompleteUnionFiberBudget_of_mixedEnvelopes hMixed
  obtain ⟨C,c,hC,hc,hconnect⟩ := LabelledBudget.labelledConnectingUnionBudget
  refine ⟨C,c*k/128,hC,by positivity,?_⟩
  have hδlim : Tendsto historyThinThreshold atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/10)
  filter_upwards [hbudget,sosCompleteTwoCopy_lowCostReferenceEvent_of_mixedEnvelopes hMixed,
    sosLocality_connectingRate hk hb 729,eventually_ge_atTop (1:ℝ),
    hδlim.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<2))]
    with β hbudget hlow hrate hβ hδ
  obtain ⟨N₁,hN₁⟩ := hbudget
  obtain ⟨N₂,hN₂⟩ := hlow
  refine ⟨max N₁ N₂,?_⟩
  intro n Θ₁ Θ₂ hn B φ hφ L M π ρ instMS instSing A r E hE
  letI := sosLocality_history_countable φ hφ
  letI : Countable (SosOverlapComponent B φ hφ) := by
    unfold SosOverlapComponent DecoratedOverlapType SosOverlapComponentAt SosPeriodicContributingHistory
    infer_instance
  letI : Countable (sosOverlapGasCarrier B φ hφ).Carrier := by
    change Countable (SosOverlapComponent B φ hφ)
    infer_instance
  let union := sosCompleteTwoCopySupport B φ hφ
  let q := sosCompleteTwoCopyThinSize B φ hφ
  let w := sosCompleteTwoCopyWeight B φ hφ
  let a := k*β^(2/5:ℝ)/2
  let d := historyThinThreshold β/2
  let t := 3*|b β|
  let bad := fun x => sosReferenceWitnessEvent β n Θ₁ Θ₂ x
    ⌈historyRadius β*r/1024000⌉₊ (sosPhysicalReferenceEdgeSet φ)
  have ha : 0 < a := by dsimp [a]; positivity
  have hd : 0 < d := by dsimp [d,historyThinThreshold]; positivity
  have hevent := hconnect union (sosConnectionDiameter n Θ₁ Θ₂)
    (fun U hU => sosConnectionDiameter_le_card U hU.2)
    (Overlap.TypeGas.pairLaw (G := sosOverlapGasCarrier B φ hφ) (z := sosOverlapGasActivity B φ hφ) (L := L) (M := M) π ρ).toMeasure A ⌈r/16⌉₊ bad E
    (fun ξ => {p | SosCompletePairOccurs ξ p}) w q a t d 729
    ha (by dsimp [t]; positivity) hd (by dsimp [d]; linarith)
    (fun ξ => by dsimp [w,sosCompleteTwoCopyWeight,Overlap.TypeGas.specifiedPairWeight]; positivity)
    (fun ξ => Overlap.TypeGas.pairDeletion_measure π ρ ξ)
  have hBud : ∀ U : QPattern (diagonalLattice n Θ₁ Θ₂), IsQPattern U →
      (∑' ξ : {ξ : SosCompleteTwoCopyIndex B φ hφ // union ξ = U},
        ENNReal.ofReal (Real.exp (a*q ξ.1))*ENNReal.ofReal (w ξ.1)) ≤
        ENNReal.ofReal (Real.exp (t*U.card)) := by
    intro U hU
    dsimp only [a,q,w,union]
    simp_rw [← sosCompleteTwoCopyEnhancedWeight_eq]
    apply (hN₁ n Θ₁ Θ₂ ((le_max_left _ _).trans hn) B φ hφ U).trans
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    dsimp [t]
    nlinarith [mul_nonneg (hb0 β) (Nat.cast_nonneg U.card),
      mul_le_mul_of_nonneg_right (le_abs_self (b β)) (Nat.cast_nonneg U.card)]
  have hLo : ∀ x ∈ (A : Set (QSite (diagonalLattice n Θ₁ Θ₂))), ∀ U : QPattern (diagonalLattice n Θ₁ Θ₂),
      x ∈ U → IsQPattern U → ⌈r/16⌉₊ ≤ sosConnectionDiameter n Θ₁ Θ₂ U →
      ∀ ξ, union ξ = U → q ξ < d*U.card → bad x := by
    intro x hx U hxU hU hdiam ξ hξ hq
    have he : sosCompleteTwoCopySupport B φ hφ ξ = U := hξ
    apply hN₂ n Θ₁ Θ₂ ((le_max_right _ _).trans hn) B φ hφ ξ r x
    · rw [he]
      exact hU.2
    · change q ξ < d*(sosCompleteTwoCopySupport B φ hφ ξ).card
      rw [he]
      exact hq
    · rw [he]
      exact hdiam
    · rw [he]
      exact hxU
  have hh := hevent hBud hLo
    (sosConditionalLocality_connectedTriangleCount.2 (diagonalLattice n Θ₁ Θ₂)) hrate.1
  have hCont : E ⊆ {p | ∃ x ∈ (A : Set (QSite (diagonalLattice n Θ₁ Θ₂))),
      ∃ U : QPattern (diagonalLattice n Θ₁ Θ₂), x ∈ U ∧ IsQPattern U ∧
        ⌈r/16⌉₊ ≤ sosConnectionDiameter n Θ₁ Θ₂ U ∧
        ∃ ξ, union ξ = U ∧ p ∈ {p | SosCompletePairOccurs ξ p}} := by
    intro p hp
    obtain ⟨x,hx,ξ,hocc,hxu,hconn,hdiam⟩ := hE p hp
    exact ⟨x,hx,union ξ,hxu,⟨⟨x,hxu⟩,hconn⟩,hdiam,ξ,rfl,hocc⟩
  apply (hh hCont).trans
  apply ENNReal.ofReal_le_ofReal
  change C*A.card*Real.exp (-c*(a*d-t-Real.log 729)*(⌈r/16⌉₊:ℝ)) + ∑ x ∈ A, referenceIndicator (bad x) ≤
    C*A.card*Real.exp (-(c*k/128)*β^(3/10:ℝ)*r) + ∑ x ∈ A, referenceIndicator (bad x)
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC.le (Nat.cast_nonneg A.card))
  apply Real.exp_le_exp.mpr
  have hp : 0 ≤ β^(3/10:ℝ) := Real.rpow_nonneg (zero_le_one.trans hβ) _
  have hceil : r/16 ≤ (⌈r/16⌉₊ : ℝ) := Nat.le_ceil _
  have hceil0 : (0:ℝ) ≤ ⌈r/16⌉₊ := Nat.cast_nonneg _
  have hm := mul_le_mul_of_nonneg_right hrate.2 hceil0
  have hn : k/8*β^(3/10:ℝ)*(r/16) ≤ k/8*β^(3/10:ℝ)*(⌈r/16⌉₊:ℝ) :=
    mul_le_mul_of_nonneg_left hceil (by positivity)
  have hmul := mul_le_mul_of_nonneg_left (hn.trans hm) hc.le
  dsimp [a,d,t] at hmul ⊢
  nlinarith only [hmul]

end
end TiltedIsing.Impl.Sos
end
