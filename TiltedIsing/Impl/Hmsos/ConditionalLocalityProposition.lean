-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Hmsos.ConditionalLocalityRadiusOne
public import TiltedIsing.Impl.Transfer.HmsosConditionalLocalityStatement

/-! # Assembly of the conditional-locality proposition

The parent estimate uses the complete-pair switching identity, the source thin-event tail, and
the bad-witness reconstruction bridge (Proposition 6.16 [`prop:hmsos-conditional-locality`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open Filter Topology
open TiltedIsing.Impl.Hmsos TiltedIsing.Impl.Ising.ContourGas
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

attribute [local instance] Classical.propDecidable

private theorem neg_mul_mul_div_eq_neg_mul_div (a b x d : ℝ) :
    -a * b * x / d = -(a * (b * x / d)) := by ring

/-- A doubled bad-witness cutoff is contained in the real reconstruction event. -/
theorem hmsosConditionalLocalityBadWitnessCount_le_reconstructionCount
    {n Θ₁ Θ₂ : ℕ+} (β C₀ cw : ℝ)
    (hR : 2 ≤ historyRadius β)
    (hL : C₀ * historyRadius β ^ 2 ≤ historyLength β)
    (hB : C₀ * historyLength β ≤ historyBudget β)
    (hsys : historyRadius β ≤ cw * flatTorusSystole n Θ₁ Θ₂)
    (hwitness : PeriodicFootprintWitnesses C₀ cw)
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A : HmsosReferenceWindow n Θ₁ Θ₂) (s : ℝ) (hs : 1 ≤ s) :
    ((A.filter fun x => hmsosReferenceMatchingRGEdges φ ∈
      hmsosBadWitnessEvent C₀ cw (historyLength β) (historyRadius β)
        (historyBudget β) hR hL hB hsys hwitness φ x (Nat.floor (2 * s))).card : ℝ) ≤
    ((A.filter fun x => φ ∈ hmsosReconstructionWitnessEvent β hR x s).card : ℝ) := by
  have hsub :
      A.filter (fun x => hmsosReferenceMatchingRGEdges φ ∈
        hmsosBadWitnessEvent C₀ cw (historyLength β) (historyRadius β)
          (historyBudget β) hR hL hB hsys hwitness φ x (Nat.floor (2 * s))) ⊆
      A.filter (fun x => φ ∈ hmsosReconstructionWitnessEvent β hR x s) := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxA, hbad⟩
    refine Finset.mem_filter.mpr ⟨hxA, ?_⟩
    exact hmsosConditionalLocality_badWitness_subset_reconstruction_of_doubleFloor
      β C₀ cw hR hL hB hsys hwitness φ x s hs hbad
  exact_mod_cast Finset.card_le_card hsub

/-- Quenched covariance bound for every radius. Radius one uses the one-defect tail; larger
radii use the connected-component tail; radius zero is bounded directly by switching. -/
theorem hmsosConditionalLocality_completePairCovariance_le_error
    {n Θ₁ Θ₂ : ℕ+} (β c C₀ cw w : ℝ)
    (hC₀ : 0 < C₀) (hcw : 0 < cw) (hw : 0 < w)
    (hβR : 2 ≤ historyRadius β)
    (hL : C₀ * historyRadius β ^ 2 ≤ historyLength β)
    (hB : C₀ * historyLength β ≤ historyBudget β)
    (hBge : 1 ≤ historyBudget β)
    (hsys : historyRadius β ≤ cw * flatTorusSystole n Θ₁ Θ₂)
    (hwitness : PeriodicFootprintWitnesses C₀ cw)
    (harea : C₀ * historyLength β / historyBudget β ≤
      cw / historyRadius β ^ 2)
    (hdecay : 2 * c = w) (hc : 0 < c) (hcRate : c ≤ 1 / 1248)
    (hβpos : 0 < β)
    (hRlarge : 1 ≤ c * historyRadius β)
    (hwscale : w ≤ min (cw / 24) (C₀ ^ 2 / 96))
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (r : ℕ) (A A' : HmsosReferenceWindow n Θ₁ Θ₂)
    (hsep : ∀ x ∈ (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
      ∀ y ∈ (A' : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
        (r : ℕ∞) ≤ (honeycombTorus n Θ₁ Θ₂).edist x y)
    (π : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) Set.univ)
    (hthinGeneral : ∀ r : ℕ, 2 ≤ r → ∀ x ∈ A,
      hmsosConditionalLocalityGoodCaseSourceEventMass
        (B := historyBudget β) π ({x} : HmsosReferenceWindow n Θ₁ Θ₂) x r ≤
        ENNReal.ofReal (50 * Real.exp
          (-β * r / (624 * historyBudget β))))
    (hthinOne : ∀ x ∈ A,
      hmsosConditionalLocalityGoodCaseSourceEventMass
        (B := historyBudget β) π ({x} : HmsosReferenceWindow n Θ₁ Θ₂) x 1 ≤
        ENNReal.ofReal (50 * Real.exp (-β / 4)))
    (F G : Finset (HmsosPeriodicMarkedDefect φ) → ℝ)
    (hF : ObservableOn (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectWindowTypes φ A) F)
    (hG : ObservableOn (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectWindowTypes φ A') G)
    (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hFb : ∀ X : GasAllowedFamily (G := hmsosPeriodicMarkedDefectCarrier φ) Set.univ,
      |F X.1.1| ≤ M)
    (hGb : ∀ X : GasAllowedFamily (G := hmsosPeriodicMarkedDefectCarrier φ) Set.univ,
      |G X.1.1| ≤ N) :
    |expectation π (fun X => F X * G X) - expectation π F * expectation π G| ≤
      100 * M * N * hmsosConditionalLocalityError β c hβR A r φ := by
  classical
  have hcRateNonneg : 0 ≤ c := hc.le
  have hBpos : 0 < historyBudget β := lt_of_lt_of_le (by norm_num) hBge
  have hRpos : 0 < historyRadius β := lt_of_lt_of_le (by norm_num) hβR
  let πcomplete := π
  have hbadBridge (s : ℝ) (hs : 1 ≤ s)
      (hEq : w * historyRadius β * r = 2 * s) :
      ((A.filter fun x => hmsosReferenceMatchingRGEdges φ ∈
        hmsosBadWitnessEvent C₀ cw (historyLength β) (historyRadius β)
          (historyBudget β) hβR hL hB hsys hwitness φ x
          (Nat.floor (w * historyRadius β * r))).card : ℝ) ≤
        ((A.filter fun x => φ ∈ hmsosReconstructionWitnessEvent β hβR x s).card : ℝ) := by
    have hsub :
        A.filter (fun x => hmsosReferenceMatchingRGEdges φ ∈
          hmsosBadWitnessEvent C₀ cw (historyLength β) (historyRadius β)
            (historyBudget β) hβR hL hB hsys hwitness φ x
            (Nat.floor (w * historyRadius β * r))) ⊆
        A.filter (fun x => φ ∈ hmsosReconstructionWitnessEvent β hβR x s) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxA, hbad⟩
      refine Finset.mem_filter.mpr ⟨hxA, ?_⟩
      rw [hEq] at hbad
      exact hmsosConditionalLocality_badWitness_subset_reconstruction_of_doubleFloor
        β C₀ cw hβR hL hB hsys hwitness φ x s hs hbad
    exact_mod_cast Finset.card_le_card hsub
  have hcovFromMass (tail : ℝ) (htail : 0 ≤ tail)
      (hjoin : hmsosCompletePairEventRealMass π
        {p | hmsosCompletePairWindowConnectionEvent φ A A' p} ≤ tail) :
      |expectation π (fun X => F X * G X) - expectation π F * expectation π G| ≤
        2 * M * N * tail :=
    hmsosCompletePairCovariance_le_of_eventMass π A A' F G hF hG M N hM hN
      hFb hGb tail hjoin
  by_cases hr0 : r = 0
  · subst r
    by_cases hAempty : A = ∅
    · have htypes : hmsosPeriodicMarkedDefectWindowTypes φ A = ∅ := by
        ext d
        simp [hmsosPeriodicMarkedDefectWindowTypes,
          hmsosPeriodicMarkedDefectTouchesWindow, hAempty]
      have hEv : {p | hmsosCompletePairWindowConnectionEvent φ A A' p} = ∅ := by
        ext p
        simp [hmsosCompletePairWindowConnectionEvent, hmsosGasCovarianceEvent,
          htypes, TiltedIsing.Impl.Ising.ContourGas.gasSwitchSelection]
      have hmass : hmsosCompletePairEventRealMass π
          {p | hmsosCompletePairWindowConnectionEvent φ A A' p} ≤ 0 := by
        simp [hmsosCompletePairEventRealMass, hmsosPeriodicMarkedPairEventRealMass, hEv]
      have hzero := hcovFromMass 0 (by norm_num) hmass
      have herror : hmsosConditionalLocalityError β c hβR A 0 φ = 0 := by
        simp [hmsosConditionalLocalityError, hAempty]
      rw [herror]
      simpa using hzero
    · have hmassEN : hmsosPeriodicMarkedPairEventENNMass π π
          {p | hmsosCompletePairWindowConnectionEvent φ A A' p} ≤ 1 :=
        hmsosPeriodicMarkedPairEventENNMass_le_one π π _
      have hmass : hmsosCompletePairEventRealMass π
          {p | hmsosCompletePairWindowConnectionEvent φ A A' p} ≤ 1 := by
        dsimp [hmsosCompletePairEventRealMass]
        rw [hmsosPeriodicMarkedPairEventRealMass_eq_toReal π π]
        exact ENNReal.toReal_mono ENNReal.one_ne_top hmassEN
      have hcov := hcovFromMass 1 (by norm_num) hmass
      have hApos : (1 : ℝ) ≤ (A.card : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hAempty))
      have herror : (A.card : ℝ) ≤ hmsosConditionalLocalityError β c hβR A 0 φ := by
        simp [hmsosConditionalLocalityError]
      have hcoeff : 0 ≤ 100 * M * N := by positivity
      have hlarge : 2 * M * N ≤ 100 * M * N := by nlinarith [hM, hN]
      have hcov' :
          |expectation π (fun X => F X * G X) - expectation π F * expectation π G| ≤
            2 * M * N := by simpa using hcov
      calc
        _ ≤ 2 * M * N := hcov'
        _ ≤ 100 * M * N * (A.card : ℝ) := by nlinarith [hM, hN, hApos]
        _ ≤ 100 * M * N * hmsosConditionalLocalityError β c hβR A 0 φ :=
          mul_le_mul_of_nonneg_left herror hcoeff
  · have hrpos : 1 ≤ r := by omega
    have hrOne : r = 1 ∨ 2 ≤ r := by omega
    rcases hrOne with hrOne | hrgeTwo
    · subst r
      have hsepOne : ∀ x ∈ (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
          ∀ y ∈ (A' : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
            (1 : ℕ∞) ≤ (honeycombTorus n Θ₁ Θ₂).edist x y := by
        intro x hx y hy
        exact hsep x hx y hy
      have hthin (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (hx : x ∈ A) :
          hmsosConditionalLocalityGoodCaseSourceEventMass
            (B := historyBudget β) π
            ({x} : HmsosReferenceWindow n Θ₁ Θ₂) x 1 ≤
            ENNReal.ofReal (50 * Real.exp (-β / 4)) := hthinOne x hx
      have hmass := hmsosCompletePairWindowConnectionRealMass_le_radiusOne
        C₀ cw (historyLength β) (historyRadius β) (historyBudget β) w β
        hC₀ hcw hβR hL hB hBge hsys hwitness harea hw hwscale
        φ A A' hsepOne π (50 * Real.exp (-β / 4)) (by positivity) hthin
      have hcov := hcovFromMass _ (by positivity) hmass
      have harg : -β / 4 ≤ -c * β / historyBudget β := by
        have hrate : c / historyBudget β ≤ 1 / 4 := by
          have hc' : c ≤ 1 / 624 := by linarith [hcRate]
          exact (div_le_iff₀ hBpos).2 (by nlinarith [hc', hBge])
        have hmul : c * β / historyBudget β ≤ β / 4 := by
          calc
            c * β / historyBudget β = (c / historyBudget β) * β := by ring
            _ ≤ (1 / 4) * β := mul_le_mul_of_nonneg_right hrate hβpos.le
            _ = β / 4 := by ring
        have harg' : -c * β / historyBudget β = -(c * β / historyBudget β) := by ring
        rw [harg']
        linarith
      have hexp : Real.exp (-β / 4) ≤
          Real.exp (-c * β / historyBudget β) :=
        Real.exp_le_exp.mpr harg
      have htail : 50 * Real.exp (-β / 4) ≤
          50 * Real.exp (-c * β / historyBudget β) :=
        mul_le_mul_of_nonneg_left hexp (by norm_num)
      have hbad := hbadBridge (c * historyRadius β) hRlarge (by
        rw [← hdecay]
        ring)
      have hmassError :
          (A.card : ℝ) * (50 * Real.exp (-β / 4)) +
              ((A.filter fun x => hmsosReferenceMatchingRGEdges φ ∈
                hmsosBadWitnessEvent C₀ cw (historyLength β) (historyRadius β)
                  (historyBudget β) hβR hL hB hsys hwitness φ x
                  (Nat.floor (w * historyRadius β))).card : ℝ) ≤
            50 * hmsosConditionalLocalityError β c hβR A 1 φ := by
        unfold hmsosConditionalLocalityError
        have hcard : 0 ≤ (A.card : ℝ) := Nat.cast_nonneg _
        have hbadcard :
            ((A.filter fun x => hmsosReferenceMatchingRGEdges φ ∈
              hmsosBadWitnessEvent C₀ cw (historyLength β) (historyRadius β)
                (historyBudget β) hβR hL hB hsys hwitness φ x
                (Nat.floor (w * historyRadius β))).card : ℝ) ≤
            ((A.filter fun x => φ ∈ hmsosReconstructionWitnessEvent β hβR x
              (c * historyRadius β)).card : ℝ) := by
          exact_mod_cast (by simpa [mul_one] using hbad)
        have hrecNonneg :
            0 ≤ ((A.filter fun x => φ ∈ hmsosReconstructionWitnessEvent β hβR x
              (c * historyRadius β)).card : ℝ) := Nat.cast_nonneg _
        have htailA := mul_le_mul_of_nonneg_left htail hcard
        have hbadScaled :
            ((A.filter fun x => hmsosReferenceMatchingRGEdges φ ∈
              hmsosBadWitnessEvent C₀ cw (historyLength β) (historyRadius β)
                (historyBudget β) hβR hL hB hsys hwitness φ x
                (Nat.floor (w * historyRadius β))).card : ℝ) ≤
              50 * ((A.filter fun x => φ ∈ hmsosReconstructionWitnessEvent β hβR x
                (c * historyRadius β)).card : ℝ) := by
          calc
            _ ≤ _ := hbadcard
            _ ≤ _ := by nlinarith [hrecNonneg]
        calc
          _ ≤ (A.card : ℝ) * (50 * Real.exp (-c * β / historyBudget β)) +
              50 * ((A.filter fun x => φ ∈ hmsosReconstructionWitnessEvent β hβR x
                (c * historyRadius β)).card : ℝ) :=
                add_le_add htailA hbadScaled
          _ = 50 * hmsosConditionalLocalityError β c hβR A 1 φ := by
            unfold hmsosConditionalLocalityError
            ring_nf
      have hscaleFinal := mul_le_mul_of_nonneg_left hmassError
        (by positivity : 0 ≤ 2 * M * N)
      calc
        _ ≤ 2 * M * N * ((A.card : ℝ) * (50 * Real.exp (-β / 4)) +
            ((A.filter fun x => hmsosReferenceMatchingRGEdges φ ∈
              hmsosBadWitnessEvent C₀ cw (historyLength β) (historyRadius β)
                (historyBudget β) hβR hL hB hsys hwitness φ x
                (Nat.floor (w * historyRadius β))).card : ℝ)) := hcov
        _ ≤ 100 * M * N * hmsosConditionalLocalityError β c hβR A 1 φ := by
          calc
            _ ≤ 2 * M * N * (50 * hmsosConditionalLocalityError β c hβR A 1 φ) :=
              hscaleFinal
            _ = _ := by ring
    · have hthin (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (hx : x ∈ A) :
          hmsosConditionalLocalityGoodCaseSourceEventMass
            (B := historyBudget β) π
            ({x} : HmsosReferenceWindow n Θ₁ Θ₂) x r ≤
            ENNReal.ofReal (50 * Real.exp
              (-β * r / (624 * historyBudget β))) := by
        exact hthinGeneral r hrgeTwo x hx
      have hmass := hmsosCompletePairWindowConnectionRealMass_le
        C₀ cw (historyLength β) (historyRadius β) (historyBudget β) w β
        hC₀ hcw hβR hL hB hBge hsys hwitness harea
        hwscale
        φ A A' r hrgeTwo hsep π
        (50 * Real.exp (-β * r / (624 * historyBudget β))) (by positivity) hthin
      have hcov := hcovFromMass _ (by positivity) hmass
      have hcRate' : c ≤ 1 / 624 := by linarith [hcRate]
      have harg : -β * (r : ℝ) / (624 * historyBudget β) ≤
          -c * β * r / historyBudget β := by
        have hmul : c * (β * (r : ℝ) / historyBudget β) ≤
            (β * (r : ℝ) / historyBudget β) / 624 := by
          calc
            _ ≤ (1 / 624) * (β * (r : ℝ) / historyBudget β) :=
              mul_le_mul_of_nonneg_right hcRate' (by positivity)
            _ = _ := by ring
        have hleft : -β * (r : ℝ) / (624 * historyBudget β) =
            -(β * (r : ℝ) / historyBudget β) / 624 := by
          field_simp [ne_of_gt hBpos]
        have hright : -c * β * r / historyBudget β =
            -(c * (β * (r : ℝ) / historyBudget β)) := by ring
        rw [hleft, hright]
        linarith
      have hexp : Real.exp (-β * (r : ℝ) / (624 * historyBudget β)) ≤
          Real.exp (-c * β * r / historyBudget β) := Real.exp_le_exp.mpr harg
      have hbad := hbadBridge (c * historyRadius β * r) (by
        calc
          1 ≤ (r : ℝ) := by exact_mod_cast hrpos
          _ = (1 : ℝ) * (r : ℝ) := by ring
          _ ≤ c * historyRadius β * r :=
            mul_le_mul_of_nonneg_right hRlarge (Nat.cast_nonneg r))
        (by rw [← hdecay]; ring_nf)
      have htail :
          50 * (A.card : ℝ) * Real.exp (-β * r / (624 * historyBudget β)) ≤
            50 * (A.card : ℝ) * Real.exp (-c * β * r / historyBudget β) := by
        exact mul_le_mul_of_nonneg_left hexp (by positivity)
      have hmassError :
          (A.card : ℝ) * (50 * Real.exp (-β * r / (624 * historyBudget β))) +
              ((A.filter fun x => hmsosReferenceMatchingRGEdges φ ∈
                hmsosBadWitnessEvent C₀ cw (historyLength β) (historyRadius β)
                  (historyBudget β) hβR hL hB hsys hwitness φ x
                  (Nat.floor (w * historyRadius β * r))).card : ℝ) ≤
            50 * hmsosConditionalLocalityError β c hβR A r φ := by
        unfold hmsosConditionalLocalityError
        have hbadcard :
            ((A.filter fun x => hmsosReferenceMatchingRGEdges φ ∈
              hmsosBadWitnessEvent C₀ cw (historyLength β) (historyRadius β)
                (historyBudget β) hβR hL hB hsys hwitness φ x
                (Nat.floor (w * historyRadius β * r))).card : ℝ) ≤
            ((A.filter fun x => φ ∈ hmsosReconstructionWitnessEvent β hβR x
              (c * historyRadius β * r)).card : ℝ) := by exact_mod_cast hbad
        nlinarith [htail, hbadcard]
      have hscaleFinal := mul_le_mul_of_nonneg_left hmassError
        (by positivity : 0 ≤ 2 * M * N)
      calc
        _ ≤ 2 * M * N * ((A.card : ℝ) *
            (50 * Real.exp (-β * r / (624 * historyBudget β))) +
            ((A.filter fun x => hmsosReferenceMatchingRGEdges φ ∈
              hmsosBadWitnessEvent C₀ cw (historyLength β) (historyRadius β)
                (historyBudget β) hβR hL hB hsys hwitness φ x
                (Nat.floor (w * historyRadius β * r))).card : ℝ)) := hcov
        _ ≤ 100 * M * N * hmsosConditionalLocalityError β c hβR A r φ := by
          calc
            _ ≤ 2 * M * N * (50 * hmsosConditionalLocalityError β c hβR A r φ) :=
              hscaleFinal
            _ = _ := by ring

/-- The class-valued locality error is integrable: its witness term is a finite sum of bounded
event indicators (Proposition 6.16 [`prop:hmsos-conditional-locality`]). -/
theorem hmsosConditionalLocalityTilingError_integrable
    {n Θ₁ Θ₂ : ℕ+} (ν : Measure (HmsosPeriodicTilingClass n Θ₁ Θ₂))
    [IsFiniteMeasure ν]
    (β c : ℝ) (hR : 2 ≤ historyRadius β)
    (A : HmsosReferenceWindow n Θ₁ Θ₂) (r : ℕ) :
    Integrable (fun q => hmsosConditionalLocalityTilingError β c hR A r q) ν := by
  classical
  let W : HmsosPeriodicTilingClass n Θ₁ Θ₂ → ℝ := fun q =>
    ((A.filter fun x => q ∈ hmsosTilingReconstructionWitnessEvent β hR x
      (c * historyRadius β * r)).card : ℝ)
  have hW_meas : Measurable W := by
    intro E hE
    exact MeasurableSpace.measurableSet_top
  have hcard (q : HmsosPeriodicTilingClass n Θ₁ Θ₂) :
      W q = ∑ x ∈ A,
        (if q ∈ hmsosTilingReconstructionWitnessEvent β hR x
          (c * historyRadius β * r) then (1 : ℝ) else 0) := by
    unfold W
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    norm_cast
  have hW_integrable : Integrable W ν := by
    apply Integrable.mono' (integrable_const (A.card : ℝ))
      hW_meas.aestronglyMeasurable
    filter_upwards with q
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), hcard q]
    calc
      (∑ x ∈ A,
          (if q ∈ hmsosTilingReconstructionWitnessEvent β hR x
            (c * historyRadius β * r) then (1 : ℝ) else 0))
          ≤ ∑ x ∈ A, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro x hx
            split_ifs <;> norm_num
      _ = (A.card : ℝ) := by simp
  change Integrable (fun q =>
    (A.card : ℝ) * Real.exp (-c * β * r / historyBudget β) + W q) ν
  exact (integrable_const
    ((A.card : ℝ) * Real.exp (-c * β * r / historyBudget β))).add hW_integrable

/-- The source annealed error bound, including radius zero. The large-radius case is
`hmsosConditionalLocalityTilingError_integral_le`; at radius zero the witness count is at most
the window size. -/
theorem hmsosConditionalLocalityTilingError_integral_le_allR
    {n Θ₁ Θ₂ : ℕ+} (ν : Measure (HmsosPeriodicTilingClass n Θ₁ Θ₂))
    [IsProbabilityMeasure ν] (hInv : HmsosPeriodicTilingShiftInvariant ν)
    (β c : ℝ) (hR : 2 ≤ historyRadius β) (hc : 0 < c)
    (hRlarge : 1 ≤ c * historyRadius β)
    (A : HmsosReferenceWindow n Θ₁ Θ₂) (r : ℕ) :
    (∫ q, hmsosConditionalLocalityTilingError β c hR A r q ∂ν) ≤
      2 * (A.card : ℝ) *
        (Real.exp (-c * β * r / historyBudget β) +
          hmsosTilingWitnessAlpha β hR ν (c * historyRadius β * r)) := by
  classical
  by_cases hr0 : r = 0
  · subst r
    have herrorInt := hmsosConditionalLocalityTilingError_integrable ν β c hR A 0
    have hpoint (q : HmsosPeriodicTilingClass n Θ₁ Θ₂) :
        hmsosConditionalLocalityTilingError β c hR A 0 q ≤
          2 * (A.card : ℝ) := by
      unfold hmsosConditionalLocalityTilingError
      have hcount :
          ((A.filter fun x => q ∈ hmsosTilingReconstructionWitnessEvent β hR x
            (c * historyRadius β * 0)).card : ℝ) ≤ (A.card : ℝ) := by
        exact_mod_cast Finset.card_filter_le _ _
      have hcount0 :
          ((A.filter fun x => q ∈ hmsosTilingReconstructionWitnessEvent β hR x
            0).card : ℝ) ≤ (A.card : ℝ) := by
        simpa using hcount
      simp only [Nat.cast_zero, mul_zero, zero_div, Real.exp_zero]
      nlinarith [hcount0]
    have hle := integral_mono herrorInt (integrable_const (2 * (A.card : ℝ))) hpoint
    have hprob : ν.real Set.univ = 1 := by
      rw [MeasureTheory.measureReal_def]
      simp
    have hcard : 0 ≤ (A.card : ℝ) := Nat.cast_nonneg _
    have halpha : 0 ≤ hmsosTilingWitnessAlpha β hR ν 0 := by
      unfold hmsosTilingWitnessAlpha
      positivity
    have hbase :
        (∫ q, hmsosConditionalLocalityTilingError β c hR A 0 q ∂ν) ≤
          2 * (A.card : ℝ) := by
      calc
        (∫ q, hmsosConditionalLocalityTilingError β c hR A 0 q ∂ν) ≤
            ∫ _q : HmsosPeriodicTilingClass n Θ₁ Θ₂, (2 * (A.card : ℝ)) ∂ν := hle
        _ = 2 * (A.card : ℝ) := by
          rw [integral_const, hprob, smul_eq_mul, one_mul]
    calc
      (∫ q, hmsosConditionalLocalityTilingError β c hR A 0 q ∂ν) ≤
          2 * (A.card : ℝ) := hbase
      _ ≤ 2 * (A.card : ℝ) *
          (Real.exp (-c * β * ↑(0 : ℕ) / historyBudget β) +
            hmsosTilingWitnessAlpha β hR ν
              (c * historyRadius β * ↑(0 : ℕ))) := by
        have hfactor :
            1 ≤ Real.exp (-c * β * ↑(0 : ℕ) / historyBudget β) +
              hmsosTilingWitnessAlpha β hR ν
                (c * historyRadius β * ↑(0 : ℕ)) := by
          have hz : (↑(0 : ℕ) : ℝ) = 0 := by norm_num
          rw [hz]
          simp only [mul_zero, zero_div, Real.exp_zero]
          exact le_add_of_nonneg_right halpha
        have hnonneg : 0 ≤ 2 * (A.card : ℝ) := by positivity
        calc
          2 * (A.card : ℝ) = 2 * (A.card : ℝ) * 1 := by ring
          _ ≤ 2 * (A.card : ℝ) *
              (Real.exp (-c * β * ↑(0 : ℕ) / historyBudget β) +
                hmsosTilingWitnessAlpha β hR ν
                  (c * historyRadius β * ↑(0 : ℕ))) :=
            mul_le_mul_of_nonneg_left hfactor hnonneg
  · have hrpos : 1 ≤ r := by omega
    have hs : 1 ≤ c * historyRadius β * r := by
      calc
        1 ≤ c * historyRadius β := hRlarge
        _ ≤ c * historyRadius β * r := by
          exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hrpos)
    exact hmsosConditionalLocalityTilingError_integral_le ν hInv β c hR A r hs

/-- Parent conditional-locality proposition, assembled with fixed absolute thresholds and the
class-valued annealed witness average (Proposition 6.16 [`prop:hmsos-conditional-locality`]). -/
theorem hmsosConditionalLocality : HmsosConditionalLocalityStatement := by
  classical
  let C₀ := hmsosConditionalLocalityWitnessData.val.1
  let cw := hmsosConditionalLocalityWitnessData.val.2
  let w := hmsosConditionalLocalityTwoCopyDecayConstant
  let c := w / 2
  let C : ℝ := 100
  have hC₀ : 0 < C₀ := hmsosConditionalLocalityWitnessData.property.1
  have hcw : 0 < cw := hmsosConditionalLocalityWitnessData.property.2.1
  have hwitness : PeriodicFootprintWitnesses C₀ cw :=
    hmsosConditionalLocalityWitnessData.property.2.2
  have hw : 0 < w := hmsosConditionalLocalityTwoCopyDecayConstant_pos
  have hc : 0 < c := by dsimp [c]; positivity
  have h2c : 2 * c = w := by dsimp [c]; ring
  have hwRate : w ≤ 1 / 624 := by
    dsimp [w, hmsosConditionalLocalityTwoCopyDecayConstant]
    exact min_le_left _ _
  have hcRate : c ≤ 1 / 1248 := by
    dsimp [c]
    linarith
  have hwscale : w ≤ min (cw / 24) (C₀ ^ 2 / 96) := by
    dsimp [w, hmsosConditionalLocalityTwoCopyDecayConstant]
    exact min_le_right _ _
  obtain ⟨βgood, hgood⟩ := hmsosConditionalLocality_goodCase
  obtain ⟨βone, hone⟩ := hmsosConditionalLocalityGoodCaseSourceEventMass_le_oneDefectTail
  obtain ⟨βtemp, hβtempPos, htwoForAll⟩ :=
    hmsosConditionalLocality_twoCopyLocalityBound_withUniformDecayConstant
  have hscaleEvent := TiltedIsing.Impl.Sos.historyScales C₀ hC₀
  obtain ⟨βscale, hscale⟩ := Filter.eventually_atTop.mp hscaleEvent
  have hareaEvent := TiltedIsing.Impl.Lozenge.witnessScales_eventually
    hC₀ hcw (by norm_num : (0 : ℝ) < 1)
  obtain ⟨βarea, harea⟩ := Filter.eventually_atTop.mp hareaEvent
  have hRlim : Tendsto historyRadius atTop atTop :=
    TiltedIsing.Impl.Lozenge.witnessPowerScale_atTop (by norm_num : (0 : ℝ) < 1 / 100)
  have hRlargeEvent : ∀ᶠ β : ℝ in atTop, 1 / c ≤ historyRadius β :=
    hRlim.eventually (Filter.eventually_ge_atTop (1 / c))
  obtain ⟨βR, hRadiusLarge⟩ := Filter.eventually_atTop.mp hRlargeEvent
  let β₀ := 1 + |hmsosConditionalLocalityBetaThreshold| + |βtemp| + |βgood| +
    |βone| + |βscale| + |βarea| + |βR|
  have hβ₀ : 0 < β₀ := by
    dsimp [β₀]
    positivity
  have hβThreshold : hmsosConditionalLocalityBetaThreshold ≤ β₀ := by
    dsimp [β₀]
    nlinarith [le_abs_self hmsosConditionalLocalityBetaThreshold,
      abs_nonneg βtemp, abs_nonneg βgood, abs_nonneg βone,
      abs_nonneg βscale, abs_nonneg βarea, abs_nonneg βR]
  have hβTemp : βtemp ≤ β₀ := by
    dsimp [β₀]
    nlinarith [le_abs_self βtemp, abs_nonneg hmsosConditionalLocalityBetaThreshold,
      abs_nonneg βgood, abs_nonneg βone, abs_nonneg βscale,
      abs_nonneg βarea, abs_nonneg βR]
  have hβGood : βgood ≤ β₀ := by
    dsimp [β₀]
    nlinarith [le_abs_self βgood, abs_nonneg hmsosConditionalLocalityBetaThreshold,
      abs_nonneg βtemp, abs_nonneg βone, abs_nonneg βscale,
      abs_nonneg βarea, abs_nonneg βR]
  have hβOne : βone ≤ β₀ := by
    dsimp [β₀]
    nlinarith [le_abs_self βone, abs_nonneg hmsosConditionalLocalityBetaThreshold,
      abs_nonneg βtemp, abs_nonneg βgood, abs_nonneg βscale,
      abs_nonneg βarea, abs_nonneg βR]
  have hβScale : βscale ≤ β₀ := by
    dsimp [β₀]
    nlinarith [le_abs_self βscale, abs_nonneg hmsosConditionalLocalityBetaThreshold,
      abs_nonneg βtemp, abs_nonneg βgood, abs_nonneg βone,
      abs_nonneg βarea, abs_nonneg βR]
  have hβArea : βarea ≤ β₀ := by
    dsimp [β₀]
    nlinarith [le_abs_self βarea, abs_nonneg hmsosConditionalLocalityBetaThreshold,
      abs_nonneg βtemp, abs_nonneg βgood, abs_nonneg βone,
      abs_nonneg βscale, abs_nonneg βR]
  have hβRadius : βR ≤ β₀ := by
    dsimp [β₀]
    nlinarith [le_abs_self βR, abs_nonneg hmsosConditionalLocalityBetaThreshold,
      abs_nonneg βtemp, abs_nonneg βgood, abs_nonneg βone,
      abs_nonneg βscale, abs_nonneg βarea]
  refine ⟨C, c, β₀, by norm_num [C], hc, hβ₀, ?_, ?_⟩
  · intro β hβ
    have hβscale : βscale ≤ β := hβScale.trans hβ
    rcases hscale β hβscale with ⟨_, _, _, _, _, hR, _, _⟩
    exact ⟨hβThreshold.trans hβ, hR⟩
  · intro K hK
    obtain ⟨cstar, hcstar, htwoForallK⟩ := htwoForAll K hK
    refine ⟨cstar, hcstar, ?_⟩
    intro β hβ
    have hβtemp : βtemp ≤ β := hβTemp.trans hβ
    have hβgood : βgood ≤ β := hβGood.trans hβ
    have hβone : βone ≤ β := hβOne.trans hβ
    have hβscale : βscale ≤ β := hβScale.trans hβ
    have hβarea : βarea ≤ β := hβArea.trans hβ
    have hβradius : βR ≤ β := hβRadius.trans hβ
    have hthreshold : hmsosConditionalLocalityBetaThreshold ≤ β :=
      hβThreshold.trans hβ
    have hscaleβ := hscale β hβscale
    rcases hscaleβ with ⟨hβpos, _, _, _, _, hR, hL, hB⟩
    have hβge1 : 1 ≤ β := by
      have hβ₀ge1 : 1 ≤ β₀ := by
        dsimp [β₀]
        linarith [abs_nonneg hmsosConditionalLocalityBetaThreshold,
          abs_nonneg βtemp, abs_nonneg βgood, abs_nonneg βone,
          abs_nonneg βscale, abs_nonneg βarea, abs_nonneg βR]
      exact hβ₀ge1.trans hβ
    have hareaScale := harea β hβarea
    rcases hareaScale with ⟨_, _, _, _, _, _, _, _, hareaRaw⟩
    have hRlarge : 1 ≤ c * historyRadius β := by
      have hRlower := hRadiusLarge β hβradius
      calc
        1 = c * (1 / c) := by field_simp [ne_of_gt hc]
        _ ≤ c * historyRadius β := mul_le_mul_of_nonneg_left hRlower hc.le
    have hBge : 1 ≤ historyBudget β := by
      change 1 ≤ (⌈Real.sqrt β⌉₊ : ℝ)
      have hsqrt : (1 : ℝ) ≤ Real.sqrt β := (Real.one_le_sqrt).mpr hβge1
      exact le_trans hsqrt (by exact_mod_cast (Nat.le_ceil (Real.sqrt β)))
    have hbudgetEq : historyBudget β = TiltedIsing.Impl.Lozenge.witnessBudget β := by
      change (⌈Real.sqrt β⌉₊ : ℝ) = (⌈β ^ (1 / 2 : ℝ)⌉₊ : ℝ)
      rw [Real.sqrt_eq_rpow]
    have hlength : historyLength β = TiltedIsing.Impl.Lozenge.witnessLength β := rfl
    have hradiusWitness : historyRadius β = TiltedIsing.Impl.Lozenge.witnessRadius β := rfl
    have hareaFinal : C₀ * historyLength β / historyBudget β ≤
        cw / historyRadius β ^ 2 := by
      calc
        C₀ * historyLength β / historyBudget β =
            C₀ * TiltedIsing.Impl.Lozenge.witnessLength β /
              TiltedIsing.Impl.Lozenge.witnessBudget β := by rw [hlength, hbudgetEq]
        _ ≤ cw / TiltedIsing.Impl.Lozenge.witnessRadius β ^ 2 := by
          change TiltedIsing.Impl.Lozenge.witnessDelta C₀ β ≤ _
          exact hareaRaw
        _ = cw / historyRadius β ^ 2 := by rw [← hradiusWitness]
    have hβgoodInput : max hmsosConditionalLocalityBetaThreshold βgood ≤ β :=
      max_le hthreshold hβgood
    have hβoneInput : hmsosConditionalLocalityBetaThreshold ≤ β := hthreshold
    obtain ⟨cK, hcK, hsystole⟩ := hmsosConditionalLocality_systoleLowerBound K hK
    obtain ⟨nTV, hTVBound⟩ := htwoForallK β hβtemp hβoneInput
    let n₀ := max nTV (Nat.ceil (historyRadius β / (cw * cK)))
    refine ⟨n₀, ?_⟩
    intro n Θ₁ Θ₂ hn hslopes r hr A
    have hnTV : nTV ≤ (n : ℕ) := le_trans (Nat.le_max_left _ _) hn
    have hNcast : (n₀ : ℝ) ≤ (n : ℕ) := by exact_mod_cast hn
    have hceilR : historyRadius β / (cw * cK) ≤ (n₀ : ℝ) := by
      exact (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_max_right _ _))
    have hRdiv : historyRadius β / (cw * cK) ≤ (n : ℝ) := hceilR.trans hNcast
    have hden : 0 < cw * cK := mul_pos hcw hcK
    have hRsys : historyRadius β ≤ cw * cK * (n : ℝ) := by
      calc
        historyRadius β ≤ (n : ℝ) * (cw * cK) := (div_le_iff₀ hden).mp hRdiv
        _ = cw * cK * (n : ℝ) := by ring
    have hsysK : cK * (n : ℝ) ≤ flatTorusSystole n Θ₁ Θ₂ :=
      hsystole n Θ₁ Θ₂ hslopes
    have hsys : historyRadius β ≤ cw * flatTorusSystole n Θ₁ Θ₂ := by
      calc
        historyRadius β ≤ cw * cK * (n : ℝ) := hRsys
        _ = cw * (cK * (n : ℝ)) := by ring
        _ ≤ cw * flatTorusSystole n Θ₁ Θ₂ :=
          mul_le_mul_of_nonneg_left hsysK hcw.le
    have hTVFor : ∀ r : ℕ,
        ∀ (φ : PeriodicFootprintReference n Θ₁ Θ₂)
          (A : HmsosReferenceWindow n Θ₁ Θ₂)
          (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)),
          (r : ℝ) ≤ cstar * (n : ℕ) →
          (A : Set _) ⊆ hmsosReferenceBall o (r / 2) →
          hmsosAllowedFamilyTV
            (hmsosPeriodicMarkedCompleteLaw_of_summable β φ
              (hmsosConditionalLocalityWeightSummable_of_largeBeta β φ hβoneInput))
            (hmsosPeriodicMarkedTruncatedLaw_of_summable β φ o r
              ⟨β, le_rfl, hmsosConditionalLocalityWeightSummable_of_largeBeta β φ hβoneInput⟩)
            (hmsosPeriodicMarkedDefectView φ A) ≤
          50 * (A.card : ℝ) * Real.exp (-w * β * r / historyBudget β) +
            50 * ((A.filter fun x => hmsosReferenceMatchingRGEdges φ ∈
              hmsosConditionalLocalityBadWitnessEvent C₀ cw
                (historyLength β) (historyRadius β) (historyBudget β) hwitness φ x
                (Nat.floor (w * historyRadius β * r))).card : ℝ) := by
      intro r φ A o hradius hA
      exact hTVBound n Θ₁ Θ₂ hnTV hslopes r φ A o hradius hA
    constructor
    · intro φ o hA
      have htv := hTVFor r φ A o hr hA
      by_cases hr0 : r = 0
      · subst r
        have htv0 : hmsosAllowedFamilyTV
            (hmsosPeriodicMarkedCompleteLaw_of_summable β φ
              (hmsosConditionalLocalityWeightSummable_of_largeBeta β φ hβoneInput))
            (hmsosPeriodicMarkedTruncatedLaw_of_summable β φ o 0
              ⟨β, le_rfl, hmsosConditionalLocalityWeightSummable_of_largeBeta β φ hβoneInput⟩)
            (hmsosPeriodicMarkedDefectView φ A) ≤
            50 * (A.card : ℝ) * Real.exp (-w * β * (0 : ℝ) / historyBudget β) +
              50 * ((A.filter fun x => hmsosReferenceMatchingRGEdges φ ∈
                hmsosConditionalLocalityBadWitnessEvent C₀ cw
                  (historyLength β) (historyRadius β) (historyBudget β) hwitness φ x
                  (Nat.floor (w * historyRadius β * (0 : ℕ)))).card : ℝ) := by
          convert htv using 1 <;> norm_num
        have hbadCard :
            ((A.filter fun x => hmsosReferenceMatchingRGEdges φ ∈
              hmsosConditionalLocalityBadWitnessEvent C₀ cw
                (historyLength β) (historyRadius β) (historyBudget β) hwitness φ x
                (Nat.floor (w * historyRadius β * (0 : ℕ)))).card : ℝ) ≤
              (A.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
        have hexpW : Real.exp (-w * β * (0 : ℝ) / historyBudget β) = 1 := by simp
        have hexpC : Real.exp (-c * β * (0 : ℝ) / historyBudget β) = 1 := by simp
        have herrorLower : (A.card : ℝ) ≤ hmsosConditionalLocalityError β c hR A 0 φ := by
          unfold hmsosConditionalLocalityError
          simp only [Nat.cast_zero, mul_zero, zero_div, Real.exp_zero]
          have hcnt : 0 ≤ ((A.filter fun x => φ ∈
              hmsosReconstructionWitnessEvent β hR x (c * historyRadius β * (0 : ℝ))).card : ℝ) :=
            Nat.cast_nonneg _
          have hcnt0 : 0 ≤ ((A.filter fun x => φ ∈
              hmsosReconstructionWitnessEvent β hR x 0).card : ℝ) := by
            simpa only [mul_zero] using hcnt
          calc
            (A.card : ℝ) = (A.card : ℝ) * 1 := by ring
            _ ≤ (A.card : ℝ) * 1 +
                ((A.filter fun x => φ ∈ hmsosReconstructionWitnessEvent β hR x 0).card : ℝ) :=
              le_add_of_nonneg_right hcnt0
        have hsmall :
            50 * (A.card : ℝ) * Real.exp (-w * β * (0 : ℝ) / historyBudget β) +
              50 * ((A.filter fun x => hmsosReferenceMatchingRGEdges φ ∈
                hmsosConditionalLocalityBadWitnessEvent C₀ cw
                  (historyLength β) (historyRadius β) (historyBudget β) hwitness φ x
                  (Nat.floor (w * historyRadius β * (0 : ℕ)))).card : ℝ) ≤
              100 * (A.card : ℝ) := by
          rw [hexpW]
          have hbadScaled : 50 *
              ((A.filter fun x => hmsosReferenceMatchingRGEdges φ ∈
                hmsosConditionalLocalityBadWitnessEvent C₀ cw
                  (historyLength β) (historyRadius β) (historyBudget β) hwitness φ x
                  (Nat.floor (w * historyRadius β * (0 : ℕ)))).card : ℝ) ≤
                50 * (A.card : ℝ) := mul_le_mul_of_nonneg_left hbadCard (by norm_num)
          calc
            50 * (A.card : ℝ) * 1 + 50 *
                ((A.filter fun x => hmsosReferenceMatchingRGEdges φ ∈
                  hmsosConditionalLocalityBadWitnessEvent C₀ cw
                    (historyLength β) (historyRadius β) (historyBudget β) hwitness φ x
                    (Nat.floor (w * historyRadius β * (0 : ℕ)))).card : ℝ) ≤
              50 * (A.card : ℝ) * 1 + 50 * (A.card : ℝ) := add_le_add le_rfl hbadScaled
            _ = 100 * (A.card : ℝ) := by ring
        calc
          hmsosAllowedFamilyTV _ _ _ ≤
              50 * (A.card : ℝ) * Real.exp (-w * β * (0 : ℝ) / historyBudget β) +
                50 * ((A.filter fun x => hmsosReferenceMatchingRGEdges φ ∈
                  hmsosConditionalLocalityBadWitnessEvent C₀ cw
                    (historyLength β) (historyRadius β) (historyBudget β) hwitness φ x
                    (Nat.floor (w * historyRadius β * (0 : ℕ)))).card : ℝ) := htv0
          _ ≤ 100 * (A.card : ℝ) := hsmall
          _ ≤ 100 * hmsosConditionalLocalityError β c hR A 0 φ :=
            mul_le_mul_of_nonneg_left herrorLower (by norm_num)
      · have hrpos : 1 ≤ r := by omega
        have hs : 1 ≤ c * historyRadius β * (r : ℝ) := by
          calc
            1 ≤ c * historyRadius β := hRlarge
            _ ≤ c * historyRadius β * (r : ℝ) :=
              le_mul_of_one_le_right (by positivity) (by exact_mod_cast hrpos)
        have hcut : w * historyRadius β * (r : ℝ) =
            2 * (c * historyRadius β * (r : ℝ)) := by rw [← h2c]; ring
        have hbridge (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
            (s : ℝ) (hs : 1 ≤ s)
            (hbad : hmsosReferenceMatchingRGEdges φ ∈
              hmsosConditionalLocalityBadWitnessEvent C₀ cw
                (historyLength β) (historyRadius β) (historyBudget β) hwitness φ x
                (Nat.floor (2 * s))) :
            φ ∈ hmsosReconstructionWitnessEvent β hR x s := by
          change ∃ (hR' : 2 ≤ historyRadius β)
            (hL' : C₀ * historyRadius β ^ 2 ≤ historyLength β)
            (hB' : C₀ * historyLength β ≤ historyBudget β)
            (hsys' : historyRadius β ≤ cw * flatTorusSystole n Θ₁ Θ₂), _ at hbad
          rcases hbad with ⟨hR', hL', hB', hsys', hbad⟩
          exact hmsosConditionalLocality_badWitness_subset_reconstruction_of_doubleFloor
            β C₀ cw hR' hL' hB' hsys' hwitness φ x s hs hbad
        have hbadCard :
            ((A.filter fun x => hmsosReferenceMatchingRGEdges φ ∈
              hmsosConditionalLocalityBadWitnessEvent C₀ cw
                (historyLength β) (historyRadius β) (historyBudget β) hwitness φ x
                (Nat.floor (w * historyRadius β * r))).card : ℝ) ≤
            ((A.filter fun x => φ ∈ hmsosReconstructionWitnessEvent β hR x
              (c * historyRadius β * r)).card : ℝ) := by
          have hsubset :
              A.filter (fun x => hmsosReferenceMatchingRGEdges φ ∈
                hmsosConditionalLocalityBadWitnessEvent C₀ cw
                  (historyLength β) (historyRadius β) (historyBudget β) hwitness φ x
                  (Nat.floor (w * historyRadius β * r))) ⊆
              A.filter (fun x => φ ∈ hmsosReconstructionWitnessEvent β hR x
                (c * historyRadius β * r)) := by
            intro x hx
            rcases Finset.mem_filter.mp hx with ⟨hxA, hbad⟩
            refine Finset.mem_filter.mpr ⟨hxA, ?_⟩
            have hbad' := hbad
            rw [show Nat.floor (w * historyRadius β * (r : ℝ)) =
              Nat.floor (2 * (c * historyRadius β * (r : ℝ))) by rw [hcut]] at hbad'
            exact hbridge x (c * historyRadius β * r) hs hbad'
          exact_mod_cast Finset.card_le_card hsubset
        have hargNonneg : 0 ≤ β * (r : ℝ) / historyBudget β :=
          div_nonneg (mul_nonneg hβpos.le (Nat.cast_nonneg r)) (by positivity)
        have hwc : c ≤ w := by
          calc
            c = 1 * c := by ring
            _ ≤ 2 * c := mul_le_mul_of_nonneg_right (by norm_num) hc.le
            _ = w := h2c
        have harg : -w * β * (r : ℝ) / historyBudget β ≤
            -c * β * (r : ℝ) / historyBudget β := by
          rw [neg_mul_mul_div_eq_neg_mul_div,
            neg_mul_mul_div_eq_neg_mul_div]
          exact neg_le_neg (mul_le_mul_of_nonneg_right hwc hargNonneg)
        have hexp : Real.exp (-w * β * (r : ℝ) / historyBudget β) ≤
            Real.exp (-c * β * (r : ℝ) / historyBudget β) :=
          Real.exp_le_exp.mpr harg
        have hthinTerm : 50 * (A.card : ℝ) *
              Real.exp (-w * β * (r : ℝ) / historyBudget β) ≤
            50 * (A.card : ℝ) * Real.exp (-c * β * (r : ℝ) / historyBudget β) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
        have hbadTerm : 50 *
              ((A.filter fun x => hmsosReferenceMatchingRGEdges φ ∈
                hmsosConditionalLocalityBadWitnessEvent C₀ cw
                  (historyLength β) (historyRadius β) (historyBudget β) hwitness φ x
                  (Nat.floor (w * historyRadius β * r))).card : ℝ) ≤
            50 * ((A.filter fun x => φ ∈ hmsosReconstructionWitnessEvent β hR x
              (c * historyRadius β * r)).card : ℝ) :=
          mul_le_mul_of_nonneg_left hbadCard (by norm_num)
        have herrNonneg : 0 ≤ hmsosConditionalLocalityError β c hR A r φ := by
          unfold hmsosConditionalLocalityError
          exact add_nonneg
            (mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _))
            (Nat.cast_nonneg _)
        have hsum :
            50 * (A.card : ℝ) * Real.exp (-w * β * (r : ℝ) / historyBudget β) +
              50 * ((A.filter fun x => hmsosReferenceMatchingRGEdges φ ∈
                hmsosConditionalLocalityBadWitnessEvent C₀ cw
                  (historyLength β) (historyRadius β) (historyBudget β) hwitness φ x
                  (Nat.floor (w * historyRadius β * r))).card : ℝ) ≤
              50 * hmsosConditionalLocalityError β c hR A r φ := by
          unfold hmsosConditionalLocalityError
          calc
            50 * (A.card : ℝ) * Real.exp (-w * β * (r : ℝ) / historyBudget β) +
                50 * ((A.filter fun x => hmsosReferenceMatchingRGEdges φ ∈
                  hmsosConditionalLocalityBadWitnessEvent C₀ cw
                    (historyLength β) (historyRadius β) (historyBudget β) hwitness φ x
                    (Nat.floor (w * historyRadius β * r))).card : ℝ) ≤
              50 * (A.card : ℝ) * Real.exp (-c * β * (r : ℝ) / historyBudget β) +
                50 * ((A.filter fun x => φ ∈ hmsosReconstructionWitnessEvent β hR x
                  (c * historyRadius β * r)).card : ℝ) := add_le_add hthinTerm hbadTerm
            _ = 50 * ((A.card : ℝ) *
                Real.exp (-c * β * (r : ℝ) / historyBudget β) +
                ((A.filter fun x => φ ∈ hmsosReconstructionWitnessEvent β hR x
                  (c * historyRadius β * r)).card : ℝ)) := by ring
        calc
          hmsosAllowedFamilyTV _ _ _ ≤
              50 * (A.card : ℝ) * Real.exp (-w * β * (r : ℝ) / historyBudget β) +
                50 * ((A.filter fun x => hmsosReferenceMatchingRGEdges φ ∈
                  hmsosConditionalLocalityBadWitnessEvent C₀ cw
                    (historyLength β) (historyRadius β) (historyBudget β) hwitness φ x
                    (Nat.floor (w * historyRadius β * r))).card : ℝ) := htv
          _ ≤ 50 * hmsosConditionalLocalityError β c hR A r φ := hsum
          _ ≤ 100 * hmsosConditionalLocalityError β c hR A r φ :=
            mul_le_mul_of_nonneg_right (by norm_num) herrNonneg
    constructor
    · intro φ A' hsep F G hF hG M N hM hN hFb hGb
      let gas := hmsosPeriodicMarkedCompleteLaw_of_summable β φ
        (hmsosConditionalLocalityWeightSummable_of_largeBeta β φ hthreshold)
      have hthinGeneral : ∀ s : ℕ, 2 ≤ s → ∀ x ∈ A,
          hmsosConditionalLocalityGoodCaseSourceEventMass
            (B := historyBudget β) gas ({x} : HmsosReferenceWindow n Θ₁ Θ₂) x s ≤
          ENNReal.ofReal (50 * Real.exp (-β * s / (624 * historyBudget β))) := by
        intro s hs x hx
        have hplace : (({x} : HmsosReferenceWindow n Θ₁ Θ₂) : Set _) ⊆
            hmsosReferenceBall x (s / 2) := by
          intro y hy
          have hyx : y = x := by simpa using hy
          subst y
          have hhalf : 0 < s / 2 := Nat.div_pos (by omega) (by omega)
          simp [hmsosReferenceBall, hhalf]
        have hgm := hgood β hβgoodInput n Θ₁ Θ₂ φ ({x} : HmsosReferenceWindow n Θ₁ Θ₂)
          x s hplace
        simpa only [Finset.card_singleton, Nat.cast_one, one_mul] using hgm
      have hthinOne : ∀ x ∈ A,
          hmsosConditionalLocalityGoodCaseSourceEventMass
            (B := historyBudget β) gas ({x} : HmsosReferenceWindow n Θ₁ Θ₂) x 1 ≤
          ENNReal.ofReal (50 * Real.exp (-β / 4)) := by
        intro x hx
        exact hone β hβone n Θ₁ Θ₂ φ x gas
      let π := hmsosPeriodicMarkedCompleteLaw_of_summable β φ
        (hmsosConditionalLocalityWeightSummable_of_largeBeta β φ hthreshold)
      have hcov := hmsosConditionalLocality_completePairCovariance_le_error
        β c C₀ cw w hC₀ hcw hw hR hL hB hBge hsys hwitness hareaFinal
        h2c hc hcRate hβpos hRlarge hwscale φ r A A' hsep π
        hthinGeneral hthinOne F G hF hG M N hM hN hFb hGb
      simpa [C] using hcov
    constructor
    · intro ν hprob hInv
      exact hmsosConditionalLocalityTilingError_integral_le_allR
        ν hInv β c hR hc hRlarge A r
    · intro ν hprob hInv A' hsep F G hF hG M N hM hN hFb hGb
      let W : HmsosPeriodicTilingClass n Θ₁ Θ₂ → ℝ := fun q =>
        hmsosTilingCovarianceMagnitude β hthreshold q F G
      have hpoint (q : HmsosPeriodicTilingClass n Θ₁ Θ₂) :
          W q ≤ 100 * M * N * hmsosConditionalLocalityTilingError β c hR A r q := by
        let φq := hmsosPeriodicTilingRepresentative q
        let πq := hmsosPeriodicMarkedCompleteLaw_of_summable β φq
          (hmsosConditionalLocalityWeightSummable_of_largeBeta β φq hthreshold)
        have hevent (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :
            q ∈ hmsosTilingReconstructionWitnessEvent β hR x
                (c * historyRadius β * r) ↔
              φq ∈ hmsosReconstructionWitnessEvent β hR x
                (c * historyRadius β * r) := by
          simp only [hmsosTilingReconstructionWitnessEvent, Set.mem_setOf_eq]
          rw [← Quotient.out_eq q]
          rfl
        have hcard :
            ((A.filter fun x => q ∈ hmsosTilingReconstructionWitnessEvent β hR x
              (c * historyRadius β * r)).card : ℝ) =
            ((A.filter fun x => φq ∈ hmsosReconstructionWitnessEvent β hR x
              (c * historyRadius β * r)).card : ℝ) := by
          apply congrArg (fun S : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) =>
            (S.card : ℝ))
          apply Finset.filter_congr
          intro x hx
          exact hevent x
        have hq := hmsosConditionalLocality_completePairCovariance_le_error
          β c C₀ cw w hC₀ hcw hw hR hL hB hBge hsys hwitness hareaFinal
          h2c hc hcRate hβpos hRlarge hwscale φq r A A' hsep πq
          (by
            intro s hs x hx
            let gasq := hmsosPeriodicMarkedCompleteLaw_of_summable β φq
              (hmsosConditionalLocalityWeightSummable_of_largeBeta β φq hthreshold)
            have hplace : (({x} : HmsosReferenceWindow n Θ₁ Θ₂) : Set _) ⊆
                hmsosReferenceBall x (s / 2) := by
              intro y hy
              have hyx : y = x := by simpa using hy
              subst y
              have hhalf : 0 < s / 2 := Nat.div_pos (by omega) (by omega)
              simp [hmsosReferenceBall, hhalf]
            have hgm := hgood β hβgoodInput n Θ₁ Θ₂ φq
              ({x} : HmsosReferenceWindow n Θ₁ Θ₂) x s hplace
            simpa only [Finset.card_singleton, Nat.cast_one, one_mul] using hgm)
          (by
            intro x hx
            exact hone β hβone n Θ₁ Θ₂ φq x πq)
          (F q) (G q) (hF q) (hG q) M N hM hN (hFb q) (hGb q)
        simpa [W, hmsosTilingCovarianceMagnitude, hmsosConditionalLocalityError,
          hmsosConditionalLocalityTilingError, φq, πq, hcard] using hq
      have hWmeas : Measurable W := by
        intro E hE
        exact MeasurableSpace.measurableSet_top
      have herrorInt := hmsosConditionalLocalityTilingError_integrable
        ν β c hR A r
      have hcoeff : 0 ≤ 100 * M * N := by positivity
      have hmajor : Integrable
          (fun q => 100 * M * N * hmsosConditionalLocalityTilingError β c hR A r q) ν := by
        simpa [mul_assoc] using herrorInt.const_mul (100 * M * N)
      have hWint : Integrable W ν := by
        apply Integrable.mono' hmajor hWmeas.aestronglyMeasurable
        filter_upwards with q
        have hWnonneg : 0 ≤ W q := by simp [W, hmsosTilingCovarianceMagnitude]
        have hmajorNonneg : 0 ≤ 100 * M * N *
            hmsosConditionalLocalityTilingError β c hR A r q :=
          mul_nonneg hcoeff (by
            unfold hmsosConditionalLocalityTilingError
            exact add_nonneg
              (mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _))
              (Nat.cast_nonneg _))
        simpa only [Real.norm_eq_abs, abs_of_nonneg hWnonneg,
          abs_of_nonneg hmajorNonneg] using hpoint q
      have hint := integral_mono hWint hmajor hpoint
      have herrorMean := hmsosConditionalLocalityTilingError_integral_le_allR
        ν hInv β c hR hc hRlarge A r
      have hmean :
          (∫ q, W q ∂ν) ≤
            100 * M * N * (∫ q,
              hmsosConditionalLocalityTilingError β c hR A r q ∂ν) := by
        calc
          (∫ q, W q ∂ν) ≤
              ∫ q, 100 * M * N * hmsosConditionalLocalityTilingError β c hR A r q ∂ν := hint
          _ = 100 * M * N * (∫ q,
              hmsosConditionalLocalityTilingError β c hR A r q ∂ν) := by
            rw [integral_const_mul]
      calc
        (∫ q, W q ∂ν) ≤
            100 * M * N * (∫ q,
              hmsosConditionalLocalityTilingError β c hR A r q ∂ν) := hmean
        _ ≤ 100 * M * N *
              (2 * (A.card : ℝ) * (Real.exp (-c * β * r / historyBudget β) +
                hmsosTilingWitnessAlpha β hR ν (c * historyRadius β * r))) :=
          mul_le_mul_of_nonneg_left herrorMean hcoeff
        _ = 2 * C * M * N * (A.card : ℝ) *
              (Real.exp (-c * β * r / historyBudget β) +
                hmsosTilingWitnessAlpha β hR ν (c * historyRadius β * r)) := by
          dsimp [C]
          ring

end
end TiltedIsing.Impl.Transfer
