-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Hmsos.ConditionalLocalityCompletePairGeometry
public import TiltedIsing.Impl.Hmsos.ConditionalLocalityMixedUnionBound
public import TiltedIsing.Impl.Hmsos.ConditionalLocalityCovariance
public import TiltedIsing.Impl.Hmsos.ConditionalLocalityWitnessTranslation

/-! # Complete-pair locality and covariance assembly

The source covariance uses two independent copies of the complete periodic marked gas. A
connection between separated windows has a boundary component, and `goodOrBad` assigns that
component to the thin event or a source bad-witness event. The complete-pair event mass is then
bounded by the complete-pair good-case mass plus the witness indicators
(the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Hmsos

open TiltedIsing.Impl.Ising.ContourGas
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Transfer
open MeasureTheory
open scoped Classical
noncomputable section

attribute [local instance] Classical.propDecidable

noncomputable local instance conditionalParentBadCaseVertexEq {L : AddSubgroup HexCoord} :
    DecidableEq (QuotientHexVertex L) := Classical.decEq _
noncomputable local instance conditionalParentBadCaseTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
noncomputable local instance conditionalParentBadCaseTransverseEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _

/-- A complete-pair window connection is assigned either to a bad-witness indicator or to a
thin source event rooted in the first window. This is the event-level split used by the parent
proposition (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]). -/
theorem hmsosCompletePairWindowConnection_mem_badOrThin
    {n Θ₁ Θ₂ : ℕ+} (C₀ c L R B w : ℝ)
    (hC₀ : 0 < C₀) (hc : 0 < c) (hR : 2 ≤ R)
    (hL : C₀ * R ^ 2 ≤ L) (hB : C₀ * L ≤ B) (hBge : 1 ≤ B)
    (hsys : R ≤ c * flatTorusSystole n Θ₁ Θ₂)
    (hwitness : PeriodicFootprintWitnesses C₀ c)
    (harea : C₀ * L / B ≤ c / R ^ 2)
    (hwscale : w ≤ min (c / 24) (C₀ ^ 2 / 96))
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A A' : HmsosReferenceWindow n Θ₁ Θ₂) (r : ℕ)
    (hr : 2 ≤ r)
    (hsep : ∀ x ∈ (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
      ∀ y ∈ (A' : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
        ((r : ℕ) : ℕ∞) ≤ (honeycombTorus n Θ₁ Θ₂).edist x y)
    (p : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ) Set.univ Set.univ)
    (hjoin : hmsosCompletePairWindowConnectionEvent φ A A' p) :
    ∃ x ∈ (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
      hmsosReferenceMatchingRGEdges φ ∈
        hmsosBadWitnessEvent C₀ c L R B hR hL hB hsys hwitness φ x
          (Nat.floor (w * R * r)) ∨
      hmsosConditionalLocalityGoodCaseSourceEvent
        (B := B) (A := ({x} : HmsosReferenceWindow n Θ₁ Θ₂)) x r p := by
  obtain ⟨x, hxA, hcase⟩ := hmsosCompletePairWindowConnection_goodOrBad
    C₀ c L R B w hC₀ hc hR hL hB hBge hsys hwitness harea hwscale
    φ A A' r hr hsep p hjoin
  rcases hcase with hbad | hthin
  · exact ⟨x, hxA, Or.inl hbad⟩
  · exact ⟨x, hxA, Or.inr hthin⟩

/-- Real mass of a set of independent complete marked-gas samples, measured with the same
`pairProbability` as the switching covariance identity. -/
noncomputable def hmsosCompletePairEventRealMass
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicFootprintReference n Θ₁ Θ₂} {β : ℝ}
    (π : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) Set.univ)
    (E : Set (GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ) Set.univ Set.univ)) : ℝ :=
  hmsosPeriodicMarkedPairEventRealMass π π E

/-- Product-law mass is subadditive over a finite union of events. -/
private theorem hmsosPeriodicMarkedPairEventENNMass_le_finset_sum
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicFootprintReference n Θ₁ Θ₂} {β : ℝ}
    (π : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) Set.univ)
    (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (E : Set (GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ)
      Set.univ Set.univ))
    (F : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂) →
      Set (GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ)
        Set.univ Set.univ))
    (hsub : ∀ p ∈ E, ∃ x ∈ A, p ∈ F x) :
    hmsosPeriodicMarkedPairEventENNMass π π E ≤
      ∑ x ∈ A, hmsosPeriodicMarkedPairEventENNMass π π (F x) := by
  classical
  let w := fun p : GasAllowedPair
      (G := hmsosPeriodicMarkedDefectCarrier φ) Set.univ Set.univ =>
    lawPMF π p.1 * lawPMF π p.2
  unfold hmsosPeriodicMarkedPairEventENNMass
  calc
    (∑' p : E, w p.1) =
        ∑' p : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ)
          Set.univ Set.univ, E.indicator w p := tsum_subtype _ _
    _ ≤ ∑' p : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ)
          Set.univ Set.univ, ∑ x ∈ A, (F x).indicator w p := by
      apply ENNReal.tsum_le_tsum
      intro p
      by_cases hp : p ∈ E
      · obtain ⟨x, hxA, hpx⟩ := hsub p hp
        have hsum := Finset.single_le_sum
          (s := A) (f := fun y => (F y).indicator w p)
          (fun y hy => bot_le) hxA
        simpa [Set.indicator, hp, hpx] using hsum
      · simp [Set.indicator, hp]
    _ = ∑ x ∈ A, ∑' p : GasAllowedPair
          (G := hmsosPeriodicMarkedDefectCarrier φ) Set.univ Set.univ,
            (F x).indicator w p := by
      rw [Summable.tsum_finsetSum (fun x _ => ENNReal.summable)]
    _ = ∑ x ∈ A, hmsosPeriodicMarkedPairEventENNMass π π (F x) := by
      apply Finset.sum_congr rfl
      intro x hx
      unfold hmsosPeriodicMarkedPairEventENNMass
      exact (tsum_subtype _ _).symm

/-- The complete-pair connection union bound. A deterministic witness in the reference costs one
indicator; if no such witness occurs, the entire connection event is a thin source event. -/
theorem hmsosCompletePairWindowConnectionRealMass_le
    {n Θ₁ Θ₂ : ℕ+} (C₀ c L R B w β : ℝ)
    (hC₀ : 0 < C₀) (hc : 0 < c) (hR : 2 ≤ R)
    (hL : C₀ * R ^ 2 ≤ L) (hB : C₀ * L ≤ B) (hBge : 1 ≤ B)
    (hsys : R ≤ c * flatTorusSystole n Θ₁ Θ₂)
    (hwitness : PeriodicFootprintWitnesses C₀ c)
    (harea : C₀ * L / B ≤ c / R ^ 2)
    (hwscale : w ≤ min (c / 24) (C₀ ^ 2 / 96))
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A A' : HmsosReferenceWindow n Θ₁ Θ₂) (r : ℕ)
    (hr : 2 ≤ r)
    (hsep : ∀ x ∈ (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
      ∀ y ∈ (A' : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
        ((r : ℕ) : ℕ∞) ≤ (honeycombTorus n Θ₁ Θ₂).edist x y)
    (π : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) Set.univ)
    (tail : ℝ) (htail : 0 ≤ tail)
    (hthin : ∀ x ∈ A,
      hmsosConditionalLocalityGoodCaseSourceEventMass
        (B := B) π ({x} : HmsosReferenceWindow n Θ₁ Θ₂) x r ≤
        ENNReal.ofReal tail) :
    hmsosCompletePairEventRealMass π
        {p | hmsosCompletePairWindowConnectionEvent φ A A' p} ≤
      (A.card : ℝ) * tail + ((A.filter fun x => hmsosReferenceMatchingRGEdges φ ∈
        hmsosBadWitnessEvent C₀ c L R B hR hL hB hsys hwitness φ x
          (Nat.floor (w * R * r))).card : ℝ) := by
  classical
  let W := A.filter fun x => hmsosReferenceMatchingRGEdges φ ∈
    hmsosBadWitnessEvent C₀ c L R B hR hL hB hsys hwitness φ x
      (Nat.floor (w * R * r))
  by_cases hW : W.Nonempty
  · have hcard : (1 : ℝ) ≤ (W.card : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.card_pos.mpr hW)
    have hmass : hmsosPeriodicMarkedPairEventENNMass π π
        {p | hmsosCompletePairWindowConnectionEvent φ A A' p} ≤ 1 :=
      hmsosPeriodicMarkedPairEventENNMass_le_one π π _
    have hreal : hmsosCompletePairEventRealMass π
        {p | hmsosCompletePairWindowConnectionEvent φ A A' p} ≤ 1 := by
      dsimp [hmsosCompletePairEventRealMass]
      rw [hmsosPeriodicMarkedPairEventRealMass_eq_toReal π π]
      exact ENNReal.toReal_mono ENNReal.one_ne_top hmass
    have hcard' : (W.card : ℝ) ≤
        ((A.filter fun x => hmsosReferenceMatchingRGEdges φ ∈
          hmsosBadWitnessEvent C₀ c L R B hR hL hB hsys hwitness φ x
            (Nat.floor (w * R * r))).card : ℝ) := by rfl
    have hcardBound : (1 : ℝ) ≤ (A.card : ℝ) * tail +
        ((A.filter fun x => hmsosReferenceMatchingRGEdges φ ∈
          hmsosBadWitnessEvent C₀ c L R B hR hL hB hsys hwitness φ x
            (Nat.floor (w * R * r))).card : ℝ) := by
      have hcard' : (W.card : ℝ) ≤
          ((A.filter fun x => hmsosReferenceMatchingRGEdges φ ∈
            hmsosBadWitnessEvent C₀ c L R B hR hL hB hsys hwitness φ x
              (Nat.floor (w * R * r))).card : ℝ) := by rfl
      nlinarith [htail, mul_nonneg (Nat.cast_nonneg A.card) htail]
    have hreal' : hmsosPeriodicMarkedPairEventRealMass π π
        {p | hmsosCompletePairWindowConnectionEvent φ A A' p} ≤ 1 := by
      simpa [hmsosCompletePairEventRealMass] using hreal
    exact hreal'.trans hcardBound
  · have hWempty : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hW
    have hnoBad : ∀ x ∈ A,
        hmsosReferenceMatchingRGEdges φ ∉
          hmsosBadWitnessEvent C₀ c L R B hR hL hB hsys hwitness φ x
            (Nat.floor (w * R * r)) := by
      intro x hx hxw
      have hxW : x ∈ W := by simp [W, hx, hxw]
      rw [hWempty] at hxW
      simpa using hxW
    have hsubset :
        {p | hmsosCompletePairWindowConnectionEvent φ A A' p} ⊆
        ⋃ x ∈ A, {p | hmsosConditionalLocalityGoodCaseSourceEvent
          (B := B) (A := ({x} : HmsosReferenceWindow n Θ₁ Θ₂)) x r p} := by
      intro p hp
      obtain ⟨x, hxA, hcase⟩ := hmsosCompletePairWindowConnection_mem_badOrThin
        C₀ c L R B w hC₀ hc hR hL hB hBge hsys hwitness harea hwscale
        φ A A' r hr hsep p hp
      rcases hcase with hbad | hthin
      · exact False.elim (hnoBad x hxA hbad)
      · exact Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hxA, hthin⟩⟩
    have hsub : ∀ p ∈ {p | hmsosCompletePairWindowConnectionEvent φ A A' p},
        ∃ x ∈ A, p ∈ {p | hmsosConditionalLocalityGoodCaseSourceEvent
          (B := B) (A := ({x} : HmsosReferenceWindow n Θ₁ Θ₂)) x r p} := by
      intro p hp
      simpa [Set.mem_iUnion] using hsubset hp
    have hmass := hmsosPeriodicMarkedPairEventENNMass_le_finset_sum π A
      {p | hmsosCompletePairWindowConnectionEvent φ A A' p}
      (fun x => {p | hmsosConditionalLocalityGoodCaseSourceEvent
        (B := B) (A := ({x} : HmsosReferenceWindow n Θ₁ Θ₂)) x r p}) hsub
    have hmass' : hmsosPeriodicMarkedPairEventENNMass π π
        {p | hmsosCompletePairWindowConnectionEvent φ A A' p} ≤
        ∑ x ∈ A, ENNReal.ofReal tail :=
      hmass.trans (Finset.sum_le_sum fun x hx => hthin x hx)
    have hreal : hmsosCompletePairEventRealMass π
        {p | hmsosCompletePairWindowConnectionEvent φ A A' p} ≤
          (A.card : ℝ) * tail := by
      dsimp [hmsosCompletePairEventRealMass]
      rw [hmsosPeriodicMarkedPairEventRealMass_eq_toReal π π]
      have hsumTop : (∑ x ∈ A, ENNReal.ofReal tail) ≠ ⊤ := by
        exact ENNReal.sum_ne_top.mpr (fun x hx => ENNReal.ofReal_ne_top)
      have hsumReal : (∑ x ∈ A, ENNReal.ofReal tail).toReal =
          (A.card : ℝ) * tail := by
        rw [ENNReal.toReal_sum (fun x hx => ENNReal.ofReal_ne_top)]
        simp [Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_ofReal htail]
      exact (ENNReal.toReal_mono hsumTop hmass').trans_eq hsumReal
    have hcardzero : W.card = 0 := by
      rw [hWempty]
      simp
    have hreal' : hmsosPeriodicMarkedPairEventRealMass π π
        {p | hmsosCompletePairWindowConnectionEvent φ A A' p} ≤
          (A.card : ℝ) * tail := by
      simpa [hmsosCompletePairEventRealMass] using hreal
    have hcard' : ((A.filter fun x => hmsosReferenceMatchingRGEdges φ ∈
        hmsosBadWitnessEvent C₀ c L R B hR hL hB hsys hwitness φ x
          (Nat.floor (w * R * r))).card : ℝ) = 0 := by
      exact_mod_cast hcardzero
    simpa [hmsosCompletePairEventRealMass, hcard'] using hreal'

/-- Combining the switching identity with the complete-pair event-mass union bound yields the
source covariance estimate for bounded observables determined by the two windows. -/
theorem hmsosCompletePairCovariance_le_of_eventMass
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicFootprintReference n Θ₁ Θ₂} {β : ℝ}
    (π : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) Set.univ)
    (A A' : HmsosReferenceWindow n Θ₁ Θ₂)
    (F G : Finset (HmsosPeriodicMarkedDefect φ) → ℝ)
    (hF : ObservableOn (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectWindowTypes φ A) F)
    (hG : ObservableOn (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectWindowTypes φ A') G)
    (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hFb : ∀ X : GasAllowedFamily (G := hmsosPeriodicMarkedDefectCarrier φ) Set.univ,
      |F X.val.val| ≤ M)
    (hGb : ∀ X : GasAllowedFamily (G := hmsosPeriodicMarkedDefectCarrier φ) Set.univ,
      |G X.val.val| ≤ N)
    (tail : ℝ) (hjoin : hmsosCompletePairEventRealMass π
      {p | hmsosCompletePairWindowConnectionEvent φ A A' p} ≤ tail) :
    |expectation π (fun X => F X * G X) - expectation π F * expectation π G| ≤
      2 * M * N * tail := by
  have hcov := hmsosMarkedGasSwitchingCovariance π
    (hmsosPeriodicMarkedDefectWindowTypes φ A)
    (hmsosPeriodicMarkedDefectWindowTypes φ A') F G hF hG M N hM hN hFb hGb
  have hevent (p : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ)
      Set.univ Set.univ) :
      hmsosGasCovarianceEvent
          (G := hmsosPeriodicMarkedDefectCarrier φ) (L := Set.univ)
          (hmsosPeriodicMarkedDefectWindowTypes φ A)
          (hmsosPeriodicMarkedDefectWindowTypes φ A') p =
        hmsosCompletePairWindowConnectionEvent φ A A' p := rfl
  have hsum :
      (∑' p : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ) Set.univ Set.univ,
        if hmsosGasCovarianceEvent
            (G := hmsosPeriodicMarkedDefectCarrier φ) (L := Set.univ)
            (hmsosPeriodicMarkedDefectWindowTypes φ A)
            (hmsosPeriodicMarkedDefectWindowTypes φ A') p then
          pairProbability π π p else 0) =
        hmsosCompletePairEventRealMass π
          {p | hmsosCompletePairWindowConnectionEvent φ A A' p} := by
    unfold hmsosCompletePairEventRealMass hmsosPeriodicMarkedPairEventRealMass
    let E := {p | hmsosCompletePairWindowConnectionEvent φ A A' p}
    calc
      _ = ∑' p : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ)
            Set.univ Set.univ, E.indicator (fun p => pairProbability π π p) p := by
        apply tsum_congr
        intro p
        by_cases hp : hmsosCompletePairWindowConnectionEvent φ A A' p
        · simp [E, hevent p, Set.indicator, hp]
        · simp [E, hevent p, Set.indicator, hp]
      _ = hmsosCompletePairEventRealMass π E := (tsum_subtype _ _).symm
  rw [hsum] at hcov
  exact hcov.trans (mul_le_mul_of_nonneg_left hjoin (by positivity))

/-- Direct assembly of the complete-pair thin/witness mass union bound with the switching
covariance identity. This is the covariance clause before substituting the source's large-β
thin-event estimate and annealing the witness indicators (§6.3.1 [`sec:hmsos-reconstruction`]).
-/
theorem hmsosCompletePairCovariance_le_of_thinAndBadMass
    {n Θ₁ Θ₂ : ℕ+} (C₀ c L R B w β : ℝ)
    (hC₀ : 0 < C₀) (hc : 0 < c) (hR : 2 ≤ R)
    (hL : C₀ * R ^ 2 ≤ L) (hB : C₀ * L ≤ B) (hBge : 1 ≤ B)
    (hsys : R ≤ c * flatTorusSystole n Θ₁ Θ₂)
    (hwitness : PeriodicFootprintWitnesses C₀ c)
    (harea : C₀ * L / B ≤ c / R ^ 2)
    (hwscale : w ≤ min (c / 24) (C₀ ^ 2 / 96))
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A A' : HmsosReferenceWindow n Θ₁ Θ₂) (r : ℕ)
    (hr : 2 ≤ r)
    (hsep : ∀ x ∈ (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
      ∀ y ∈ (A' : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
        ((r : ℕ) : ℕ∞) ≤ (honeycombTorus n Θ₁ Θ₂).edist x y)
    (π : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) Set.univ)
    (F G : Finset (HmsosPeriodicMarkedDefect φ) → ℝ)
    (hF : ObservableOn (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectWindowTypes φ A) F)
    (hG : ObservableOn (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectWindowTypes φ A') G)
    (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hFb : ∀ X : GasAllowedFamily (G := hmsosPeriodicMarkedDefectCarrier φ) Set.univ,
      |F X.val.val| ≤ M)
    (hGb : ∀ X : GasAllowedFamily (G := hmsosPeriodicMarkedDefectCarrier φ) Set.univ,
      |G X.val.val| ≤ N)
    (tail : ℝ) (htail : 0 ≤ tail)
    (hthin : ∀ x ∈ A,
      hmsosConditionalLocalityGoodCaseSourceEventMass
        (B := B) π ({x} : HmsosReferenceWindow n Θ₁ Θ₂) x r ≤
        ENNReal.ofReal tail) :
    |expectation π (fun X => F X * G X) - expectation π F * expectation π G| ≤
      2 * M * N * ((A.card : ℝ) * tail +
        ((A.filter fun x => hmsosReferenceMatchingRGEdges φ ∈
          hmsosBadWitnessEvent C₀ c L R B hR hL hB hsys hwitness φ x
            (Nat.floor (w * R * r))).card : ℝ)) := by
  have hmass := hmsosCompletePairWindowConnectionRealMass_le
    C₀ c L R B w β hC₀ hc hR hL hB hBge hsys hwitness harea hwscale
    φ A A' r hr hsep π tail htail hthin
  exact hmsosCompletePairCovariance_le_of_eventMass π A A' F G hF hG M N hM hN
    hFb hGb _ hmass

/-- The spatially averaged witness indicators are at most `2 |A| α_n(s)` for a
translation-invariant reference law, by the definition of `α_n`. -/
theorem hmsosConditionalLocality_witnessIndicatorAverage_le
    {n Θ₁ Θ₂ : ℕ+} [MeasurableSpace (PeriodicFootprintReference n Θ₁ Θ₂)]
    (ν : Measure (PeriodicFootprintReference n Θ₁ Θ₂)) [IsProbabilityMeasure ν]
    (hInv : HmsosPeriodicReferenceShiftInvariant ν)
    (β : ℝ) (hR : 2 ≤ historyRadius β)
    (A : HmsosReferenceWindow n Θ₁ Θ₂) (s : ℝ) (hs : 1 ≤ s) :
    (∑ x ∈ A, (ν (hmsosReconstructionWitnessEvent β hR x s)).toReal) ≤
      2 * (A.card : ℝ) * hmsosWitnessAlpha β hR ν s := by
  calc
    _ ≤ ∑ x ∈ A, 2 * hmsosWitnessAlpha β hR ν s := by
      apply Finset.sum_le_sum
      intro x hx
      exact hmsosReconstructionWitnessEvent_probability_le_twoAlpha
        ν hInv β hR s hs x
    _ = 2 * (A.card : ℝ) * hmsosWitnessAlpha β hR ν s := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring

/-- Every occurring bad RG witness is the image of the corresponding deterministic periodic
footprint witness. Thus the bad-case indicator in the two-copy bound is contained in the 
reconstruction-witness event (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]). -/
theorem hmsosConditionalLocality_badWitness_subset_reconstruction
    {n Θ₁ Θ₂ : ℕ+} (β C c : ℝ)
    (hR : 2 ≤ historyRadius β)
    (hL : C * historyRadius β ^ 2 ≤ historyLength β)
    (hB : C * historyLength β ≤ historyBudget β)
    (hsys : historyRadius β ≤ c * flatTorusSystole n Θ₁ Θ₂)
    (hwitness : PeriodicFootprintWitnesses C c)
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
    (hbad : hmsosReferenceMatchingRGEdges φ ∈
      hmsosBadWitnessEvent C c (historyLength β) (historyRadius β)
        (historyBudget β) hR hL hB hsys hwitness φ x s) :
    φ ∈ hmsosReconstructionWitnessEvent β hR x (s : ℝ) := by
  classical
  letI : Finite (TransverseTorus n Θ₁ Θ₂) :=
    TiltedIsing.Impl.Tetris.transverseQuotientSites_finite
      (periodicFootprintQuotient n Θ₁ Θ₂)
  letI : Fintype (TransverseTorus n Θ₁ Θ₂) := Fintype.ofFinite _
  letI : DecidableEq (HmsosBadWitnessSupport φ (historyBudget β)) := Classical.decEq _
  let hLattice := hmsosRgPeriodBasis_lattice n Θ₁ Θ₂
  let f := rgQuotientVertexEquiv hLattice.symm
  change interactingWitnessEvent _ _ _ (hmsosReferenceMatchingRGEdges φ) at hbad
  rcases hbad with ⟨P, hP, hxP, hsP, hocc⟩
  unfold hmsosBadWitnessFamily at hP
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hP
  have hsize := hmsosBadWitnessPattern_size C c (historyLength β)
    (historyRadius β) (historyBudget β) hR hL hB hsys hwitness φ d
  have hsupport := hmsosBadWitnessPattern_support C c (historyLength β)
    (historyRadius β) (historyBudget β) hR hL hB hsys hwitness φ d
  have hx := hxP
  rw [hsupport] at hx
  obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hx
  have hyx : y = x := f.injective hxy
  have hsizeReal : (s : ℝ) ≤
      (periodicFootprintWitness φ d.1 (historyLength β) (historyRadius β) hR).card := by
    exact_mod_cast (by simpa [hsize] using hsP : s ≤
      (periodicFootprintWitness φ d.1 (historyLength β) (historyRadius β) hR).card)
  subst y
  exact ⟨d.1, d.2.1.1, d.2.1, d.2.2, hy, hsizeReal⟩

/-- A doubled integer cutoff clears the floor loss in the source bad-witness
bridge. If `y ≥ 1`, a witness of size `floor (2y)` also meets the real
reconstruction threshold `y` (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]). -/
theorem hmsosConditionalLocality_badWitness_subset_reconstruction_of_doubleFloor
    {n Θ₁ Θ₂ : ℕ+} (β C c : ℝ)
    (hR : 2 ≤ historyRadius β)
    (hL : C * historyRadius β ^ 2 ≤ historyLength β)
    (hB : C * historyLength β ≤ historyBudget β)
    (hsys : historyRadius β ≤ c * flatTorusSystole n Θ₁ Θ₂)
    (hwitness : PeriodicFootprintWitnesses C c)
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
    (y : ℝ) (hy : 1 ≤ y)
    (hbad : hmsosReferenceMatchingRGEdges φ ∈
      hmsosBadWitnessEvent C c (historyLength β) (historyRadius β)
        (historyBudget β) hR hL hB hsys hwitness φ x (Nat.floor (2 * y))) :
    φ ∈ hmsosReconstructionWitnessEvent β hR x y := by
  have hrec := hmsosConditionalLocality_badWitness_subset_reconstruction
    β C c hR hL hB hsys hwitness φ x (Nat.floor (2 * y)) hbad
  have hfloor : y ≤ (Nat.floor (2 * y) : ℝ) := by
    have hlt := Nat.lt_floor_add_one (2 * y)
    have hcast : (Nat.floor (2 * y) : ℝ) + 1 > 2 * y := by exact_mod_cast hlt
    linarith
  exact hmsosReconstructionWitnessEvent_antitone β hR x hfloor hrec

/-- Under a translation-invariant reference law, the spatial average of the bad indicators in
the complete-pair bound is controlled by the same `2 αₙ(s)` triangle estimate as the source
reconstruction event. -/
theorem hmsosConditionalLocality_badWitnessIndicatorAverage_le
    {n Θ₁ Θ₂ : ℕ+} [MeasurableSpace (PeriodicFootprintReference n Θ₁ Θ₂)]
    (ν : Measure (PeriodicFootprintReference n Θ₁ Θ₂)) [IsProbabilityMeasure ν]
    (hInv : HmsosPeriodicReferenceShiftInvariant ν)
    (β C c : ℝ) (hR : 2 ≤ historyRadius β)
    (hL : C * historyRadius β ^ 2 ≤ historyLength β)
    (hB : C * historyLength β ≤ historyBudget β)
    (hsys : historyRadius β ≤ c * flatTorusSystole n Θ₁ Θ₂)
    (hwitness : PeriodicFootprintWitnesses C c)
    (A : HmsosReferenceWindow n Θ₁ Θ₂) (s : ℕ) (hs : 1 ≤ (s : ℝ)) :
    (∑ x ∈ A, (ν {φ | hmsosReferenceMatchingRGEdges φ ∈
      hmsosBadWitnessEvent C c (historyLength β) (historyRadius β)
        (historyBudget β) hR hL hB hsys hwitness φ x s}).toReal) ≤
      2 * (A.card : ℝ) * hmsosWitnessAlpha β hR ν (s : ℝ) := by
  calc
    _ ≤ ∑ x ∈ A, (ν (hmsosReconstructionWitnessEvent β hR x (s : ℝ))).toReal := by
      apply Finset.sum_le_sum
      intro x hx
      have hsubset :
          {φ | hmsosReferenceMatchingRGEdges φ ∈
            hmsosBadWitnessEvent C c (historyLength β) (historyRadius β)
              (historyBudget β) hR hL hB hsys hwitness φ x s} ⊆
            hmsosReconstructionWitnessEvent β hR x (s : ℝ) := by
        intro φ hφ
        exact hmsosConditionalLocality_badWitness_subset_reconstruction
          β C c hR hL hB hsys hwitness φ x s hφ
      have hmeasure :
          ν {φ | hmsosReferenceMatchingRGEdges φ ∈
            hmsosBadWitnessEvent C c (historyLength β) (historyRadius β)
              (historyBudget β) hR hL hB hsys hwitness φ x s} ≤
            ν (hmsosReconstructionWitnessEvent β hR x (s : ℝ)) :=
        MeasureTheory.measure_mono hsubset
      exact ENNReal.toReal_mono (MeasureTheory.measure_ne_top ν _) hmeasure
    _ ≤ 2 * (A.card : ℝ) * hmsosWitnessAlpha β hR ν (s : ℝ) :=
      hmsosConditionalLocality_witnessIndicatorAverage_le ν hInv β hR A (s : ℝ) hs

/-!
## Statements

* `hmsosCompletePairWindowConnectionRealMass_le` is the complete-`\otimes`-complete event mass
 union bound. Its `tail` is the probability bound for the source thin event; the remaining
 summand is exactly the count of source witness indicators in the first window.
* `hmsosCompletePairCovariance_le_of_eventMass` is the assembly with the compiled switching
 covariance identity. Its hypotheses are the event-mass estimate, boundedness, and window
 observability; no covariance hypothesis is added.
* `hmsosCompletePairCovariance_le_of_thinAndBadMass` composes the event-mass union bound with
 that switching identity, exposing the thin contribution and the reference bad-witness count.
* `hmsosConditionalLocality_witnessIndicatorAverage_le` is the annealing step using the
 translation-invariant witness event and the `hmsosWitnessAlpha`.
* `hmsosConditionalLocality_badWitness_subset_reconstruction` identifies each occurring bad
 periodic witness with a member of that same reconstruction event, at its exact integer size.
-/

end
end TiltedIsing.Impl.Hmsos
end
