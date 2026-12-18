-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Hmsos.ConditionalLocalityMixedComponentBridge
public import TiltedIsing.Impl.Hmsos.ConditionalLocalityMixedThinTail
public import TiltedIsing.Impl.Hmsos.ConditionalLocalityBadCaseNode

/-! # Mixed complete/truncated thin-event union bound

The component split indexes thin events by their rooted union support and copy assignment. The
mixed marked support-assignment mass is the direct event probability under the independent
complete and radius-truncated laws (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Hmsos

open TiltedIsing.Impl.Ising.ContourGas
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.RG
open Filter Topology
open scoped BigOperators Classical
noncomputable section
attribute [local instance] Classical.propDecidable

noncomputable local instance mixedUnionSupportDecidableEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _

/-- ENNReal mass of an event under the product of two independent marked-law PMFs. -/
noncomputable def hmsosPeriodicMarkedPairEventENNMass
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicFootprintReference n Θ₁ Θ₂} {β : ℝ}
    {L M : Set (HmsosPeriodicMarkedDefect φ)}
    (π : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) L)
    (ρ : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) M)
    (E : Set (GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ) L M)) : ENNReal :=
  ∑' p : E, lawPMF π p.1.1 * lawPMF ρ p.1.2

/-- The same product event mass written with the real pair probabilities used by switching. -/
noncomputable def hmsosPeriodicMarkedPairEventRealMass
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicFootprintReference n Θ₁ Θ₂} {β : ℝ}
    {L M : Set (HmsosPeriodicMarkedDefect φ)}
    (π : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) L)
    (ρ : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) M)
    (E : Set (GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ) L M)) : ℝ :=
  ∑' p : E, pairProbability π ρ p.1

/-- Convert an event mass for the independent marked pair to the real probability convention. -/
theorem hmsosPeriodicMarkedPairEventRealMass_eq_toReal
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicFootprintReference n Θ₁ Θ₂} {β : ℝ}
    {L M : Set (HmsosPeriodicMarkedDefect φ)}
    (π : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) L)
    (ρ : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) M)
    (E : Set (GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ) L M)) :
    hmsosPeriodicMarkedPairEventRealMass π ρ E =
      (hmsosPeriodicMarkedPairEventENNMass π ρ E).toReal := by
  unfold hmsosPeriodicMarkedPairEventRealMass hmsosPeriodicMarkedPairEventENNMass
  calc
    _ = ∑' p : E,
          (lawPMF π p.1.1 * lawPMF ρ p.1.2).toReal := by
      apply tsum_congr
      intro p
      simp [pairProbability, probability, ENNReal.toReal_mul]
    _ = (∑' p : E, lawPMF π p.1.1 * lawPMF ρ p.1.2).toReal := by
      exact (ENNReal.tsum_toReal_eq (fun p =>
        ENNReal.mul_ne_top ((lawPMF π).apply_ne_top _)
          ((lawPMF ρ).apply_ne_top _))).symm

/-- The switching join mass is the real form of its ENNReal exceptional-event probability. -/
theorem hmsosPeriodicMarkedJoinMass_eq_toReal_eventENNMass
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicFootprintReference n Θ₁ Θ₂} {β : ℝ}
    {L M : Set (HmsosPeriodicMarkedDefect φ)}
    (π : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) L)
    (ρ : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) M)
    (A : Set (HmsosPeriodicMarkedDefect φ)) :
    hmsosAllowedFamilyJoinMass π ρ A =
      (hmsosPeriodicMarkedPairEventENNMass π ρ
        {p | gasSwitchExceptional
          (G := hmsosPeriodicMarkedDefectCarrier φ) A p}).toReal := by
  rw [← hmsosPeriodicMarkedPairEventRealMass_eq_toReal π ρ
    {p | gasSwitchExceptional (G := hmsosPeriodicMarkedDefectCarrier φ) A p}]
  unfold hmsosAllowedFamilyJoinMass hmsosPeriodicMarkedPairEventRealMass
  calc
    _ = ∑' p : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ) L M,
          ({p | gasSwitchExceptional
            (G := hmsosPeriodicMarkedDefectCarrier φ) A p}).indicator
              (fun p => pairProbability π ρ p) p := by
      apply tsum_congr
      intro p
      by_cases h : gasSwitchExceptional (G := hmsosPeriodicMarkedDefectCarrier φ) A p
      · simp [Set.indicator, h]
      · simp [Set.indicator, h]
    _ = ∑' p : {p : GasAllowedPair
          (G := hmsosPeriodicMarkedDefectCarrier φ) L M //
          gasSwitchExceptional (G := hmsosPeriodicMarkedDefectCarrier φ) A p},
          pairProbability π ρ p.1 :=
      (tsum_subtype _ _).symm

/-- The independent complete/truncated pair has total mass one, so every switching event has
probability at most one. -/
theorem hmsosPeriodicMarkedJoinMass_le_one
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicFootprintReference n Θ₁ Θ₂} {β : ℝ}
    {L M : Set (HmsosPeriodicMarkedDefect φ)}
    (π : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) L)
    (ρ : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) M)
    (A : Set (HmsosPeriodicMarkedDefect φ)) :
    hmsosAllowedFamilyJoinMass π ρ A ≤ 1 := by
  rw [hmsosPeriodicMarkedJoinMass_eq_toReal_eventENNMass]
  have htotal :
      (∑' p : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ) L M,
        lawPMF π p.1 * lawPMF ρ p.2) = 1 := by
    change (∑' p : GasAllowedFamily (G := hmsosPeriodicMarkedDefectCarrier φ) L ×
        GasAllowedFamily (G := hmsosPeriodicMarkedDefectCarrier φ) M,
          lawPMF π p.1 * lawPMF ρ p.2) = 1
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left]
    rw [(lawPMF ρ).tsum_coe]
    simp only [mul_one]
    exact (lawPMF π).tsum_coe
  have hmass : hmsosPeriodicMarkedPairEventENNMass π ρ
      {p | gasSwitchExceptional (G := hmsosPeriodicMarkedDefectCarrier φ) A p} ≤ 1 := by
    unfold hmsosPeriodicMarkedPairEventENNMass
    calc
      _ = ∑' p : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ) L M,
            ({p | gasSwitchExceptional
              (G := hmsosPeriodicMarkedDefectCarrier φ) A p}).indicator
                (fun p => lawPMF π p.1 * lawPMF ρ p.2) p :=
        tsum_subtype _ _
      _ ≤ ∑' p : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ) L M,
            lawPMF π p.1 * lawPMF ρ p.2 := by
        apply ENNReal.tsum_le_tsum
        intro p
        by_cases hp : gasSwitchExceptional
            (G := hmsosPeriodicMarkedDefectCarrier φ) A p
        · simp [Set.indicator, hp]
        · simp [Set.indicator, hp]
      _ = 1 := htotal
  have hnonneg : 0 ≤ 1 := by norm_num
  exact (ENNReal.toReal_mono (by norm_num) hmass).trans_eq (by simp)

/-- Every event under the product PMF of two independent marked laws has mass at most one. -/
theorem hmsosPeriodicMarkedPairEventENNMass_le_one
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicFootprintReference n Θ₁ Θ₂} {β : ℝ}
    {L M : Set (HmsosPeriodicMarkedDefect φ)}
    (π : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) L)
    (ρ : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) M)
    (E : Set (GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ) L M)) :
    hmsosPeriodicMarkedPairEventENNMass π ρ E ≤ 1 := by
  have htotal :
      (∑' p : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ) L M,
        lawPMF π p.1 * lawPMF ρ p.2) = 1 := by
    change (∑' p : GasAllowedFamily (G := hmsosPeriodicMarkedDefectCarrier φ) L ×
        GasAllowedFamily (G := hmsosPeriodicMarkedDefectCarrier φ) M,
          lawPMF π p.1 * lawPMF ρ p.2) = 1
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left]
    rw [(lawPMF ρ).tsum_coe]
    simp only [mul_one]
    exact (lawPMF π).tsum_coe
  unfold hmsosPeriodicMarkedPairEventENNMass
  calc
    _ = ∑' p : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ) L M,
          E.indicator (fun p => lawPMF π p.1 * lawPMF ρ p.2) p :=
      tsum_subtype E _
    _ ≤ ∑' p : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ) L M,
          lawPMF π p.1 * lawPMF ρ p.2 := by
      apply ENNReal.tsum_le_tsum
      intro p
      by_cases hp : p ∈ E
      · simp [Set.indicator, hp]
      · simp [Set.indicator, hp]
    _ = 1 := htotal

/-- Inclusion of pair events bounds their product-law masses. -/
theorem hmsosPeriodicMarkedPairEventENNMass_mono
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicFootprintReference n Θ₁ Θ₂} {β : ℝ}
    {L M : Set (HmsosPeriodicMarkedDefect φ)}
    (π : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) L)
    (ρ : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) M)
    {E F : Set (GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ) L M)}
    (hEF : E ⊆ F) :
    hmsosPeriodicMarkedPairEventENNMass π ρ E ≤
      hmsosPeriodicMarkedPairEventENNMass π ρ F := by
  exact ENNReal.tsum_mono_subtype
    (fun p : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ) L M =>
      lawPMF π p.1 * lawPMF ρ p.2) hEF

/-- If every exceptional switching pair is in an event `E`, its join mass is at most the
product-law probability of `E`. -/
theorem hmsosPeriodicMarkedJoinMass_le_eventMass_of_subset
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicFootprintReference n Θ₁ Θ₂} {β : ℝ}
    {L M : Set (HmsosPeriodicMarkedDefect φ)}
    (π : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) L)
    (ρ : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) M)
    (A : Set (HmsosPeriodicMarkedDefect φ))
    (E : Set (GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ) L M))
    (hsubset : {p | gasSwitchExceptional
        (G := hmsosPeriodicMarkedDefectCarrier φ) A p} ⊆ E) :
    hmsosAllowedFamilyJoinMass π ρ A ≤
      (hmsosPeriodicMarkedPairEventENNMass π ρ E).toReal := by
  rw [hmsosPeriodicMarkedJoinMass_eq_toReal_eventENNMass]
  apply ENNReal.toReal_mono
    (by
      have hle := hmsosPeriodicMarkedPairEventENNMass_le_one π ρ E
      exact ne_of_lt (lt_of_le_of_lt hle (by norm_num)))
  exact hmsosPeriodicMarkedPairEventENNMass_mono π ρ hsubset

/-- A thin mixed-law candidate, rooted at a reference triangle of the window, with its size
offset, connected union support, and three-color copy assignment. -/
abbrev HmsosPeriodicMarkedMixedThinCandidate {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (B r : ℝ)
    (A : HmsosReferenceWindow n Θ₁ Θ₂) :=
  Σ x : {x // x ∈ A},
    Σ k : ℕ,
      Σ U : HmsosPeriodicMarkedThinRootedSupport φ B
        (hmsosPeriodicMixedRootSquares φ x.1)
        (⌈r / (10 * B)⌉₊ + k),
        HmsosGoodCaseAssignments U.1

/-- A mixed candidate occurs when each of its assigned supports is represented by a present
full marked defect in the corresponding copy. -/
def hmsosPeriodicMarkedMixedThinCandidateOccurs
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    {B r : ℝ} {A : HmsosReferenceWindow n Θ₁ Θ₂}
    {L M : Set (HmsosPeriodicMarkedDefect φ)}
    (c : HmsosPeriodicMarkedMixedThinCandidate φ B r A)
    (p : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ)
      L M) : Prop :=
  hmsosPeriodicMarkedSupportFamilyOccurs (c.2.2.2.1 0) p.1.val.val ∧
    hmsosPeriodicMarkedSupportFamilyOccurs (c.2.2.2.1 1) p.2.val.val

/-- The union of all rooted thin support-assignment events under a pair of marked laws. -/
def hmsosPeriodicMarkedMixedThinWindowEvent
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    {B r : ℝ} {L M : Set (HmsosPeriodicMarkedDefect φ)}
    (A : HmsosReferenceWindow n Θ₁ Θ₂) :
    Set (GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ) L M) :=
  ⋃ c : HmsosPeriodicMarkedMixedThinCandidate φ B r A,
    {p | hmsosPeriodicMarkedMixedThinCandidateOccurs c p}

/-- Probability of the rooted thin event under independent complete-activity marked laws. -/
noncomputable def hmsosPeriodicMarkedMixedThinWindowEventMass
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicFootprintReference n Θ₁ Θ₂} {β B r : ℝ}
    {L M : Set (HmsosPeriodicMarkedDefect φ)}
    (π : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) L)
    (ρ : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) M)
    (A : HmsosReferenceWindow n Θ₁ Θ₂) : ENNReal :=
  ∑' p : {p : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ) L M //
      p ∈ hmsosPeriodicMarkedMixedThinWindowEvent (B := B) (r := r) A},
    lawPMF π p.1.1 * lawPMF ρ p.1.2

/-- The rooted thin-event probability is at most the sum of the mixed rooted assignment masses.
This is the mixed-law version of the source union bound; no complete-law assumption is made on
the second copy. -/
theorem hmsosPeriodicMarkedMixedThinWindowEventMass_le_rootMass
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicFootprintReference n Θ₁ Θ₂} {β B r : ℝ}
    {L M : Set (HmsosPeriodicMarkedDefect φ)}
    (π : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) L)
    (ρ : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) M)
    (A : HmsosReferenceWindow n Θ₁ Θ₂) :
    hmsosPeriodicMarkedMixedThinWindowEventMass (B := B) (r := r) π ρ A ≤
      ∑' x : {x // x ∈ A},
        hmsosPeriodicMarkedThinRootedMass φ β B r
          (hmsosPeriodicMixedRootSquares φ x.1) π ρ := by
  classical
  let C := HmsosPeriodicMarkedMixedThinCandidate φ B r A
  let E : C → Set (GasAllowedPair
      (G := hmsosPeriodicMarkedDefectCarrier φ) L M) :=
    fun c => {p | hmsosPeriodicMarkedMixedThinCandidateOccurs c p}
  have hmass (c : C) :
      (∑' p : E c, lawPMF π p.1.1 * lawPMF ρ p.1.2) =
        hmsosPeriodicMarkedSupportAssignmentMass π ρ
          (c.2.2.2.1 0) (c.2.2.2.1 1) := by
    calc
      _ = ∑' p : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ) L M,
            (E c).indicator
              (fun p => lawPMF π p.1 * lawPMF ρ p.2) p :=
          tsum_subtype (E c) _
      _ = hmsosPeriodicMarkedSupportAssignmentMass π ρ
            (c.2.2.2.1 0) (c.2.2.2.1 1) := by
          unfold hmsosPeriodicMarkedSupportAssignmentMass E
            hmsosPeriodicMarkedMixedThinCandidateOccurs
            hmsosPeriodicMarkedSupportFamilyOccurs
          apply tsum_congr
          intro p
          by_cases hp : (∀ S ∈ c.2.2.2.1 0, ∃ d ∈ p.1.val.val, d.support = S) ∧
              ∀ S ∈ c.2.2.2.1 1, ∃ d ∈ p.2.val.val, d.support = S
          · simp [Set.indicator, hp]
          · simp [Set.indicator, hp]
  have hEvent : hmsosPeriodicMarkedMixedThinWindowEvent (B := B) (r := r) A =
      ⋃ c : C, E c := by
    change (⋃ c : C,
      {p | hmsosPeriodicMarkedMixedThinCandidateOccurs c p}) = ⋃ c : C, E c
    rfl
  unfold hmsosPeriodicMarkedMixedThinWindowEventMass
  rw [hEvent]
  calc
    _ ≤ ∑' c : C, ∑' p : E c, lawPMF π p.1.1 * lawPMF ρ p.1.2 :=
      ENNReal.tsum_iUnion_le_tsum
        (fun p : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ) L M =>
          lawPMF π p.1 * lawPMF ρ p.2) E
    _ = ∑' c : C, hmsosPeriodicMarkedSupportAssignmentMass π ρ
        (c.2.2.2.1 0) (c.2.2.2.1 1) := by
      apply tsum_congr
      exact hmass
    _ = ∑' x : {x // x ∈ A},
          hmsosPeriodicMarkedThinRootedMass φ β B r
            (hmsosPeriodicMixedRootSquares φ x.1) π ρ := by
      simp only [C, HmsosPeriodicMarkedMixedThinCandidate,
        hmsosPeriodicMarkedThinRootedMass, ENNReal.tsum_sigma']

/-- For sufficiently large temperature, the mixed thin-event probability has the source
exponential bound with the metric loss absorbed into the constant. -/
theorem hmsosConditionalLocality_mixedThinWindowEventBound :
    ∃ β₀ : ℝ, ∀ (β : ℝ), β₀ ≤ β →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
        (A : HmsosReferenceWindow n Θ₁ Θ₂) (r : ℕ)
        {L M : Set (HmsosPeriodicMarkedDefect φ)}
        (π : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
          (hmsosPeriodicMarkedDefectActivityNNReal φ β) L)
        (ρ : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
          (hmsosPeriodicMarkedDefectActivityNNReal φ β) M),
        hmsosPeriodicMarkedMixedThinWindowEventMass
            (B := historyBudget β) (r := (10 / 156 : ℝ) * r) π ρ A ≤
          ENNReal.ofReal ((A.card : ℝ) * 50 *
            Real.exp (-β * r / (624 * historyBudget β))) := by
  obtain ⟨β₀, hroot⟩ := hmsosConditionalLocality_mixedSupportRootMass_p51Scale
  refine ⟨β₀, ?_⟩
  intro β hβ n Θ₁ Θ₂ φ A r L M π ρ
  have hrooted : ∀ x : {x // x ∈ A},
      hmsosPeriodicMarkedThinRootedMass φ β (historyBudget β)
        ((10 / 156 : ℝ) * r)
        (hmsosPeriodicMixedRootSquares φ x.1) π ρ ≤
        ENNReal.ofReal (50 * Real.exp (-β * r / (624 * historyBudget β))) := by
    intro x
    exact hroot β hβ n Θ₁ Θ₂ φ (hmsosPeriodicMixedRootSquares φ x.1) r π ρ
      (hmsosPeriodicMixedRootSquares_card_le φ x.1)
  letI : Fintype (↥A) := Fintype.ofFinite _
  have hcard : (Fintype.card ↥A : ENNReal) = ENNReal.ofReal (A.card : ℝ) := by simp
  have hmul :
      (Fintype.card ↥A : ENNReal) *
        ENNReal.ofReal (50 * Real.exp (-β * r / (624 * historyBudget β))) =
      ENNReal.ofReal ((A.card : ℝ) * 50 *
        Real.exp (-β * r / (624 * historyBudget β))) := by
    rw [hcard, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (A.card : ℝ))]
    congr 1
    ring
  calc
    hmsosPeriodicMarkedMixedThinWindowEventMass (B := historyBudget β)
        (r := (10 / 156 : ℝ) * r) π ρ A ≤
        ∑' x : {x // x ∈ A},
          hmsosPeriodicMarkedThinRootedMass φ β (historyBudget β)
            ((10 / 156 : ℝ) * r)
            (hmsosPeriodicMixedRootSquares φ x.1) π ρ :=
      hmsosPeriodicMarkedMixedThinWindowEventMass_le_rootMass π ρ A
    _ ≤ (Fintype.card ↥A : ENNReal) *
          ENNReal.ofReal (50 * Real.exp (-β * r / (624 * historyBudget β))) := by
      rw [tsum_fintype]
      calc
        _ ≤ ∑ _x : ↥A,
              ENNReal.ofReal (50 * Real.exp (-β * r / (624 * historyBudget β))) :=
          Finset.sum_le_sum fun x hx => hrooted x
        _ = (Fintype.card ↥A : ENNReal) *
              ENNReal.ofReal (50 * Real.exp (-β * r / (624 * historyBudget β))) := by
          simp [mul_comm]
    _ = ENNReal.ofReal ((A.card : ℝ) * 50 *
          Real.exp (-β * r / (624 * historyBudget β))) := hmul

/-- If the fixed reference has no source bad-witness event in the window, every exceptional
complete/truncated pair realizes one of the rooted mixed thin candidates. -/
theorem hmsosPeriodicMarkedExceptional_mem_mixedThinWindowEvent_of_noWitness
    {n Θ₁ Θ₂ : ℕ+} (C₀ c L R B : ℝ)
    (hC₀ : 0 < C₀) (hc : 0 < c) (hR : 2 ≤ R)
    (hL : C₀ * R ^ 2 ≤ L) (hB : C₀ * L ≤ B) (hBge : 1 ≤ B)
    (hsys : R ≤ c * flatTorusSystole n Θ₁ Θ₂)
    (hwitness : PeriodicFootprintWitnesses C₀ c)
    (harea : C₀ * L / B ≤ c / R ^ 2)
    (w : ℝ) (hwscale : w ≤ min (c / 24) (C₀ ^ 2 / 96))
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A : HmsosReferenceWindow n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (hA : (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) ⊆
      hmsosReferenceBall o (r / 2))
    (hNoWitness : ∀ x ∈ A,
      hmsosReferenceMatchingRGEdges φ ∉
        hmsosBadWitnessEvent C₀ c L R B hR hL hB hsys hwitness φ x
          (Nat.floor (w * R * r)))
    (p : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ)
      Set.univ (hmsosPeriodicMarkedDefectAllowed φ o r))
    (hex : gasSwitchExceptional
      (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectWindowTypes φ A) p) :
    p ∈ hmsosPeriodicMarkedMixedThinWindowEvent (B := B)
      (r := (10 / 156 : ℝ) * r) A := by
  classical
  let p' : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ)
      Set.univ (hmsosPeriodicMarkedDefectInsideBall φ o r) :=
    (p.1, ⟨p.2.1, by
      intro d hd
      have hd' : d ∈ hmsosPeriodicMarkedDefectAllowed φ o r := p.2.2 hd
      change hmsosPeriodicMarkedDefectInsideBall φ o r d
      simpa [hmsosPeriodicMarkedDefectAllowed] using hd'⟩)
  have hallowed : hmsosPeriodicMarkedDefectAllowed φ o r =
      hmsosPeriodicMarkedDefectInsideBall φ o r := rfl
  have hsel : gasSwitchSelection
      (G := hmsosPeriodicMarkedDefectCarrier φ)
      (p'.1.val.val ∪ p'.2.val.val) (hmsosPeriodicMarkedDefectWindowTypes φ A) =
      gasSwitchSelection
      (G := hmsosPeriodicMarkedDefectCarrier φ)
      (p.1.val.val ∪ p.2.val.val) (hmsosPeriodicMarkedDefectWindowTypes φ A) := by
    simp [p']
  have hex' : gasSwitchExceptional
      (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectWindowTypes φ A) p' := by
    unfold TiltedIsing.Impl.Ising.ContourGas.gasSwitchExceptional at hex ⊢
    intro hsub
    apply hex
    intro d hd
    have hd' : d ∈ gasSwitchSelection
        (G := hmsosPeriodicMarkedDefectCarrier φ)
        (p.1.val.val ∪ p.2.val.val) (hmsosPeriodicMarkedDefectWindowTypes φ A) := by
      rw [← hsel]
      exact hd
    have hmem := hsub hd'
    exact ⟨hmem.1, by simpa [hallowed] using hmem.2⟩
  obtain ⟨x₀, hx₀A, hsplit⟩ :=
    hmsosPeriodicMarkedExceptional_goodOrBad C₀ c L R B hC₀ hc hR hL hB
      hBge hsys hwitness harea w hwscale φ A o r hA p' hex'
  rcases hsplit with hfat | hthin
  · exact False.elim ((hNoWitness x₀ hx₀A) hfat)
  · obtain ⟨U, F, hUconn, hUthin, hUsize, hUroot, hfirst, hsecond⟩ := hthin
    obtain ⟨x, hxA, v, hvU, hvRoot⟩ := hUroot
    let N : ℕ := ⌈((10 / 156 : ℝ) * r) / (10 * B)⌉₊
    have hsize : N ≤ U.card := by simpa [N] using hUsize
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hsize
    let Uroot : HmsosPeriodicMarkedThinRootedSupport φ B
        (hmsosPeriodicMixedRootSquares φ x) (N + k) :=
      ⟨U, ⟨⟨hk, hUconn, ⟨v, hvRoot, hvU⟩⟩, hUthin⟩⟩
    let candidate : HmsosPeriodicMarkedMixedThinCandidate φ B
        ((10 / 156 : ℝ) * r) A := ⟨⟨x, hxA⟩, k, Uroot, F⟩
    change p ∈ ⋃ c : HmsosPeriodicMarkedMixedThinCandidate φ B
        ((10 / 156 : ℝ) * r) A,
      {p | hmsosPeriodicMarkedMixedThinCandidateOccurs c p}
    apply Set.mem_iUnion.mpr
    refine ⟨candidate, ?_⟩
    constructor
    · intro D hD
      exact hfirst D hD
    · intro D hD
      exact hsecond D hD

/-- `hthinSubset`: when the source bad-witness event is absent, an exceptional component of
the complete/truncated two-copy pair is contained in the marked thin-assignment event. The
target retains the full defect marks; only the proof of containment forgets them to construct
the connected support assignment (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]). -/
theorem hmsosConditionalLocality_hthinSubset_of_noWitness
    {n Θ₁ Θ₂ : ℕ+} (C₀ c L R B : ℝ)
    (hC₀ : 0 < C₀) (hc : 0 < c) (hR : 2 ≤ R)
    (hL : C₀ * R ^ 2 ≤ L) (hB : C₀ * L ≤ B) (hBge : 1 ≤ B)
    (hsys : R ≤ c * flatTorusSystole n Θ₁ Θ₂)
    (hwitness : PeriodicFootprintWitnesses C₀ c)
    (harea : C₀ * L / B ≤ c / R ^ 2)
    (w : ℝ) (hwscale : w ≤ min (c / 24) (C₀ ^ 2 / 96))
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A : HmsosReferenceWindow n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (hA : (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) ⊆
      hmsosReferenceBall o (r / 2))
    (hNoWitness : ∀ x ∈ A,
      hmsosReferenceMatchingRGEdges φ ∉
        hmsosBadWitnessEvent C₀ c L R B hR hL hB hsys hwitness φ x
          (Nat.floor (w * R * r)))
    (p : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ)
      Set.univ (hmsosPeriodicMarkedDefectAllowed φ o r))
    (hex : gasSwitchExceptional
      (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectWindowTypes φ A) p) :
    p ∈ hmsosPeriodicMarkedMixedThinWindowEvent (B := B)
      (r := (10 / 156 : ℝ) * r) A :=
  hmsosPeriodicMarkedExceptional_mem_mixedThinWindowEvent_of_noWitness
    C₀ c L R B hC₀ hc hR hL hB hBge hsys hwitness harea w hwscale φ A o r hA
    hNoWitness p hex

/-- A thin source event is a union component of the copy-tagged present defects whose footprint
meets the observation window and leaves the radius ball. Its projected support union is thin,
and its two color classes are actual supports of present marked defects in the corresponding
complete samples (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]). -/
def hmsosConditionalLocalityGoodCaseSourceEvent
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicFootprintReference n Θ₁ Θ₂} {B : ℝ}
    {A : HmsosReferenceWindow n Θ₁ Θ₂}
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (p : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ) Set.univ Set.univ) : Prop :=
  ∃ root : {d : HmsosTwoCopyDefect n Θ₁ Θ₂ //
      d ∈ hmsosMarkedCopySupportPresent p.1.val.val p.2.val.val},
    ∃ C : Finset (HmsosTwoCopyDefect n Θ₁ Θ₂),
    C = hmsosBoundaryComponent
      (hmsosMarkedCopySupportPresent p.1.val.val p.2.val.val) root ∧
    hmsosBoundaryComponentMeetsWindow φ C A ∧
      hmsosBoundaryComponentLeavesBall φ C o r ∧
      PeriodicSupportConnected (hmsosBoundaryComponentUnionSupport C) ∧
      ((periodicFootprintPattern φ (hmsosBoundaryComponentUnionSupport C)).card : ℝ) <
        B * (hmsosBoundaryComponentUnionSupport C).card ∧
      ∃ F : HmsosGoodCaseAssignments (hmsosBoundaryComponentUnionSupport C),
        (∀ D ∈ F.1 0, ∃ d ∈ p.1.val.val, d.support = D) ∧
        ∀ D ∈ F.1 1, ∃ d ∈ p.2.val.val, d.support = D

/-- The boundary geometry and thinness force the radius-dependent support-size cutoff. -/
theorem hmsosConditionalLocalityBoundaryComponent_sizeThreshold
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A : HmsosReferenceWindow n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ) (B : ℝ)
    (hBge : 1 ≤ B)
    (hA : (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) ⊆
      hmsosReferenceBall o (r / 2))
    (C : Finset (HmsosTwoCopyDefect n Θ₁ Θ₂))
    (hmeet : hmsosBoundaryComponentMeetsWindow φ C A)
    (hleaves : hmsosBoundaryComponentLeavesBall φ C o r)
    (hconn : PeriodicSupportConnected (hmsosBoundaryComponentUnionSupport C))
    (hthin : ((periodicFootprintPattern φ
      (hmsosBoundaryComponentUnionSupport C)).card : ℝ) <
      B * (hmsosBoundaryComponentUnionSupport C).card) :
    ⌈((10 / 156 : ℝ) * r) / (10 * B)⌉₊ ≤
      (hmsosBoundaryComponentUnionSupport C).card := by
  have hdiamComponent := hmsosBoundaryComponent_diameter_ge φ C A o r hA hmeet hleaves
  have hdiam := hdiamComponent.trans
    (hmsosBoundaryComponent_diameter_le_unionFootprint φ C)
  have hsize := hmsosConditionalLocality_goodCaseFootprintDiameterBound φ
    (hmsosBoundaryComponentUnionSupport C) hconn
  have hsmall : (r : ℝ) / 12 - 8 <
      5 * B * (hmsosBoundaryComponentUnionSupport C).card := by
    have hthin' : 5 * (periodicFootprintPattern φ
        (hmsosBoundaryComponentUnionSupport C)).card <
        5 * B * (hmsosBoundaryComponentUnionSupport C).card := by
      simpa [mul_assoc] using
        (mul_lt_mul_of_pos_left hthin (by norm_num : (0 : ℝ) < 5))
    exact (hdiam.trans hsize).trans_lt hthin'
  have hUpos : 1 ≤ (hmsosBoundaryComponentUnionSupport C).card :=
    Nat.succ_le_of_lt (Finset.card_pos.mpr hconn.1)
  have hUposR : (1 : ℝ) ≤ ((hmsosBoundaryComponentUnionSupport C).card : ℝ) := by
    exact_mod_cast hUpos
  have hlinear : (r : ℝ) < 156 * B * (hmsosBoundaryComponentUnionSupport C).card := by
    have hBmul : 96 ≤ 96 * B * (hmsosBoundaryComponentUnionSupport C).card := by
      have hprod : 1 ≤ B * (hmsosBoundaryComponentUnionSupport C).card :=
        by nlinarith [hBge, hUposR]
      nlinarith [hprod]
    nlinarith [hsmall, hBmul]
  have hcut : ((10 / 156 : ℝ) * (r : ℝ)) / (10 * B) <
      (hmsosBoundaryComponentUnionSupport C).card := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [hlinear]
  exact Nat.ceil_le.mpr hcut.le

/-- Every exceptional connected component contains at least
`max 1 (ceil (r / (156 B)))` support squares. The first term records that the component is
nonempty; the second is the endpoint-diameter count, valid without a small-radius cutoff. -/
theorem hmsosConditionalLocalityBoundaryComponent_positiveSizeThreshold
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A : HmsosReferenceWindow n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ) (B : ℝ)
    (hBge : 1 ≤ B)
    (hA : (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) ⊆
      hmsosReferenceBall o (r / 2))
    (C : Finset (HmsosTwoCopyDefect n Θ₁ Θ₂))
    (hmeet : hmsosBoundaryComponentMeetsWindow φ C A)
    (hleaves : hmsosBoundaryComponentLeavesBall φ C o r)
    (hconn : PeriodicSupportConnected (hmsosBoundaryComponentUnionSupport C))
    (hthin : ((periodicFootprintPattern φ
      (hmsosBoundaryComponentUnionSupport C)).card : ℝ) <
      B * (hmsosBoundaryComponentUnionSupport C).card) :
    max 1 (Nat.ceil ((r : ℝ) / (156 * B))) ≤
      (hmsosBoundaryComponentUnionSupport C).card := by
  have hceil := hmsosConditionalLocalityBoundaryComponent_sizeThreshold
    φ A o r B hBge hA C hmeet hleaves hconn hthin
  have hscaleEq : ((10 / 156 : ℝ) * r) / (10 * B) =
      (r : ℝ) / (156 * B) := by
    have hBpos : 0 < B := lt_of_lt_of_le (by norm_num) hBge
    field_simp [ne_of_gt hBpos]
  rw [hscaleEq] at hceil
  have hnonempty := Nat.succ_le_of_lt (Finset.card_pos.mpr hconn.1)
  exact max_le_iff.mpr ⟨hnonempty, hceil⟩

/-- Every thin boundary component gives one of the rooted support-assignment candidates counted
by the thin Peierls estimate. The additive metric loss is included in the radius factor
`10/156` (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]). -/
theorem hmsosConditionalLocality_hthinSubset
    {n Θ₁ Θ₂ : ℕ+} {B : ℝ} (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A : HmsosReferenceWindow n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (hBge : 1 ≤ B)
    (hA : (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) ⊆
      hmsosReferenceBall o (r / 2))
    {p : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ) Set.univ Set.univ}
    (hp : hmsosConditionalLocalityGoodCaseSourceEvent (B := B)
      (A := A) o r p) :
    p ∈ hmsosPeriodicMarkedMixedThinWindowEvent (B := B)
      (r := (10 / 156 : ℝ) * r) A := by
  classical
  obtain ⟨root, C, hC, hmeet, hleaves, hconnected, hthin, F, hfirst, hsecond⟩ := hp
  let U := hmsosBoundaryComponentUnionSupport C
  have hceil := hmsosConditionalLocalityBoundaryComponent_sizeThreshold
    φ A o r B hBge hA C hmeet hleaves hconnected hthin
  obtain ⟨x, hxA, v, hvU, hvRoot⟩ :=
    hmsosBoundaryComponentUnionSupport_meets_mixedRootSquares φ C A hmeet
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hceil
  let Uroot : HmsosPeriodicMarkedThinRootedSupport φ B
      (hmsosPeriodicMixedRootSquares φ x) ((⌈((10 / 156 : ℝ) * r) /
        (10 * B)⌉₊) + k) :=
    ⟨U, ⟨⟨hk, hconnected, ⟨v, hvRoot, by simpa only [U] using hvU⟩⟩, hthin⟩⟩
  let candidate : HmsosPeriodicMarkedMixedThinCandidate φ B
      ((10 / 156 : ℝ) * r) A := ⟨⟨x, hxA⟩, k, Uroot, F⟩
  change p ∈ ⋃ c : HmsosPeriodicMarkedMixedThinCandidate φ B
      ((10 / 156 : ℝ) * r) A,
    {p | hmsosPeriodicMarkedMixedThinCandidateOccurs c p}
  apply Set.mem_iUnion.mpr
  refine ⟨candidate, ?_⟩
  constructor
  · intro D hD
    obtain ⟨d, hd, hsupport⟩ := hfirst D hD
    exact ⟨d, hd, hsupport⟩
  · intro D hD
    obtain ⟨d, hd, hsupport⟩ := hsecond D hD
    exact ⟨d, hd, hsupport⟩

/-- At radius one, nonemptiness supplies the first rooted-size term. The half-radius open ball
is empty in this case, so this is the direct one-defect source inclusion. -/
theorem hmsosConditionalLocality_hthinSubset_radiusOne
    {n Θ₁ Θ₂ : ℕ+} {B : ℝ} (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A : HmsosReferenceWindow n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
    (hBge : 1 ≤ B)
    {p : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ) Set.univ Set.univ}
    (hp : hmsosConditionalLocalityGoodCaseSourceEvent (B := B)
      (A := A) o 1 p) :
    p ∈ hmsosPeriodicMarkedMixedThinWindowEvent (B := B)
      (r := (10 / 156 : ℝ)) A := by
  classical
  obtain ⟨root, C, hC, hmeet, hleaves, hconnected, hthin, F, hfirst, hsecond⟩ := hp
  let U := hmsosBoundaryComponentUnionSupport C
  have hUpos : 1 ≤ U.card := Nat.succ_le_of_lt (Finset.card_pos.mpr hconnected.1)
  have hBpos : 0 < B := lt_of_lt_of_le (by norm_num) hBge
  have hcut : (10 / 156 : ℝ) / (10 * B) < (U.card : ℝ) := by
    have hsmall : (10 / 156 : ℝ) / (10 * B) < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith [hBge]
    exact hsmall.trans_le (by exact_mod_cast hUpos)
  have hceil : ⌈(10 / 156 : ℝ) / (10 * B)⌉₊ ≤ U.card :=
    Nat.ceil_le.mpr hcut.le
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hceil
  obtain ⟨x, hxA, v, hvU, hvRoot⟩ :=
    hmsosBoundaryComponentUnionSupport_meets_mixedRootSquares φ C A hmeet
  let Uroot : HmsosPeriodicMarkedThinRootedSupport φ B
      (hmsosPeriodicMixedRootSquares φ x)
      (⌈(10 / 156 : ℝ) / (10 * B)⌉₊ + k) :=
    ⟨U, ⟨⟨hk, hconnected, ⟨v, hvRoot, by simpa only [U] using hvU⟩⟩, hthin⟩⟩
  let candidate : HmsosPeriodicMarkedMixedThinCandidate φ B
      (10 / 156 : ℝ) A := ⟨⟨x, hxA⟩, k, Uroot, F⟩
  change p ∈ ⋃ c : HmsosPeriodicMarkedMixedThinCandidate φ B
      (10 / 156 : ℝ) A,
    {p | hmsosPeriodicMarkedMixedThinCandidateOccurs c p}
  apply Set.mem_iUnion.mpr
  refine ⟨candidate, ?_⟩
  constructor
  · intro D hD
    obtain ⟨d, hd, hsupport⟩ := hfirst D hD
    exact ⟨d, hd, hsupport⟩
  · intro D hD
    obtain ⟨d, hd, hsupport⟩ := hsecond D hD
    exact ⟨d, hd, hsupport⟩

/-- The mass of the source thin-component event under two complete marked laws. -/
noncomputable def hmsosConditionalLocalityGoodCaseSourceEventMass
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicFootprintReference n Θ₁ Θ₂} {β B : ℝ}
    (π : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) Set.univ)
    (A : HmsosReferenceWindow n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ) : ENNReal :=
  ∑' p : {p : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ)
      Set.univ Set.univ // hmsosConditionalLocalityGoodCaseSourceEvent
        (B := B) (A := A) o r p},
    lawPMF π p.1.1 * lawPMF π p.1.2

/-- The source thin-component event is bounded by its rooted assignment majorant. -/
theorem hmsosConditionalLocalityGoodCaseSourceEventMass_le_candidateMass
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicFootprintReference n Θ₁ Θ₂} {β B : ℝ}
    (π : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) Set.univ)
    (A : HmsosReferenceWindow n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (hBge : 1 ≤ B)
    (hA : (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) ⊆
      hmsosReferenceBall o (r / 2)) :
    hmsosConditionalLocalityGoodCaseSourceEventMass (B := B) π A o r ≤
      hmsosPeriodicMarkedMixedThinWindowEventMass (B := B)
        (r := (10 / 156 : ℝ) * r) π π A := by
  classical
  unfold hmsosConditionalLocalityGoodCaseSourceEventMass
  exact ENNReal.tsum_mono_subtype (fun p : GasAllowedPair
    (G := hmsosPeriodicMarkedDefectCarrier φ) Set.univ Set.univ =>
      lawPMF π p.1 * lawPMF π p.2)
    (fun p hp => hmsosConditionalLocality_hthinSubset (B := B) φ A o r hBge hA hp)

/-- The radius-one source thin event is dominated by the rooted assignment majorant. -/
theorem hmsosConditionalLocalityGoodCaseSourceEventMass_le_candidateMass_radiusOne
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicFootprintReference n Θ₁ Θ₂} {β B : ℝ}
    (π : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) Set.univ)
    (A : HmsosReferenceWindow n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
    (hBge : 1 ≤ B) :
    hmsosConditionalLocalityGoodCaseSourceEventMass (B := B) π A o 1 ≤
      hmsosPeriodicMarkedMixedThinWindowEventMass (B := B)
        (r := (10 / 156 : ℝ)) π π A := by
  classical
  unfold hmsosConditionalLocalityGoodCaseSourceEventMass
  exact ENNReal.tsum_mono_subtype (fun p : GasAllowedPair
    (G := hmsosPeriodicMarkedDefectCarrier φ) Set.univ Set.univ =>
      lawPMF π p.1 * lawPMF π p.2)
    (fun p hp => hmsosConditionalLocality_hthinSubset_radiusOne φ A o hBge hp)

/-- Source declaration for `prop:hmsos-conditional-locality#good-case` on two independent
copies of the complete periodic marked gas. The support-only rooted event remains available as
the separate helper `hmsosConditionalLocality_goodCaseSurrogate`
(the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]).

Statement

```lean
theorem hmsosConditionalLocality_goodCase:
 ∃ β₀ : ℝ, ∀ (β : ℝ),
 (hβ : max hmsosConditionalLocalityBetaThreshold β₀ ≤ β) →
 ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
 (A: HmsosReferenceWindow n Θ₁ Θ₂)
 (o: QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r: ℕ)
 (hA: (A: Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) ⊆
 hmsosReferenceBall o (r / 2)),
 let gas := hmsosPeriodicMarkedCompleteLaw_of_summable β φ
 (hmsosConditionalLocalityWeightSummable_of_largeBeta β φ
 (le_trans (le_max_left hmsosConditionalLocalityBetaThreshold β₀) hβ))
 hmsosConditionalLocalityGoodCaseSourceEventMass
 (B := historyBudget β) gas A o r ≤
 ENNReal.ofReal ((A.card: ℝ) * 50 *
 Real.exp (-β * r / (624 * historyBudget β)))
```

* Sufficiently large temperature: `β₀`, chosen to dominate the event estimate and the
 complete-fiber summability threshold; `hβ` records this quantifier.
* Periodic reference surface: the quantifiers `n`, `Θ₁`, `Θ₂`, and `φ` range over every
 periodic reference in the statement.
* Two independent complete periodic copies: the two identical `gas` arguments.
* Window, center, radius, and local placement: `A`, `o`, `r`, and `hA: A ⊆ B(o,r/2)`.
* Source thin event: `hmsosConditionalLocalityGoodCaseSourceEvent`, whose definition records
 a thin boundary-reaching component of the copy-tagged union support; the helper
 `hmsosConditionalLocality_hthinSubset` embeds it into the rooted assignment event, with
 the radius conversion explicit.
* `#good-case` assignment bridge: `hmsosPeriodicMarkedExceptional_hasRootedAssignment` extracts
 the rooted marked assignment from the exceptional two-copy configuration used in the source
 event mass bound.
* Exponential estimate: the conclusion with absolute constants `50` and `1/624`.
```
-/
theorem hmsosConditionalLocality_goodCase :
    ∃ β₀ : ℝ, ∀ (β : ℝ),
      (hβ : max hmsosConditionalLocalityBetaThreshold β₀ ≤ β) →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
        (A : HmsosReferenceWindow n Θ₁ Θ₂)
        (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
        (hA : (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) ⊆
          hmsosReferenceBall o (r / 2)),
        let gas := hmsosPeriodicMarkedCompleteLaw_of_summable β φ
          (hmsosConditionalLocalityWeightSummable_of_largeBeta β φ
            (le_trans (le_max_left hmsosConditionalLocalityBetaThreshold β₀) hβ))
        hmsosConditionalLocalityGoodCaseSourceEventMass
          (B := historyBudget β) gas A o r ≤
          ENNReal.ofReal ((A.card : ℝ) * 50 *
            Real.exp (-β * r / (624 * historyBudget β))) := by
  obtain ⟨βthin, hthin⟩ := hmsosConditionalLocality_mixedThinWindowEventBound
  refine ⟨max βthin 1, ?_⟩
  intro β hβ n Θ₁ Θ₂ φ A o r hA
  have hthreshold : hmsosConditionalLocalityBetaThreshold ≤ β :=
    (le_max_left hmsosConditionalLocalityBetaThreshold (max βthin 1)).trans hβ
  have hlarge : max βthin 1 ≤ β :=
    (le_max_right hmsosConditionalLocalityBetaThreshold (max βthin 1)).trans hβ
  have hthinβ : βthin ≤ β := (le_max_left βthin 1).trans hlarge
  have hbetaLower : 1 ≤ β := (le_max_right βthin 1).trans hlarge
  have hβpositive : 0 < β := by linarith
  have hBpositive : 0 < historyBudget β := by
    change 0 < (⌈Real.sqrt β⌉₊ : ℝ)
    exact_mod_cast Nat.ceil_pos.mpr (Real.sqrt_pos.mpr hβpositive)
  have hBge : 1 ≤ historyBudget β := by
    change (1 : ℝ) ≤ (⌈Real.sqrt β⌉₊ : ℝ)
    have hsqrt : (1 : ℝ) ≤ Real.sqrt β :=
      (Real.le_sqrt (by norm_num) hβpositive.le).mpr (by nlinarith [hbetaLower])
    exact le_trans hsqrt (by exact_mod_cast (Nat.le_ceil (Real.sqrt β)))
  let hgas := hmsosConditionalLocalityWeightSummable_of_largeBeta β φ hthreshold
  let gas := hmsosPeriodicMarkedCompleteLaw_of_summable β φ hgas
  have hsource := hmsosConditionalLocalityGoodCaseSourceEventMass_le_candidateMass
    (B := historyBudget β) gas A o r hBge hA
  exact hsource.trans (hthin β hthinβ n Θ₁ Θ₂ φ A r gas gas)

/-- Mixed complete/truncated switching bound for the concrete periodic marked laws. The thin
component term is estimated by the mixed Peierls union bound; the remaining term counts exactly
the source bad-witness indicators. -/
theorem hmsosConditionalLocality_mixedMarkedJoinBound
    {n Θ₁ Θ₂ : ℕ+} (C₀ c L R B β : ℝ)
    (hC₀ : 0 < C₀) (hc : 0 < c) (hR : 2 ≤ R)
    (hL : C₀ * R ^ 2 ≤ L) (hB : C₀ * L ≤ B) (hBge : 1 ≤ B)
    (hsys : R ≤ c * flatTorusSystole n Θ₁ Θ₂)
    (hwitness : PeriodicFootprintWitnesses C₀ c)
    (harea : C₀ * L / B ≤ c / R ^ 2)
    (w : ℝ) (hwscale : w ≤ min (c / 24) (C₀ ^ 2 / 96))
    (hBudget : B = historyBudget β)
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A : HmsosReferenceWindow n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (hA : (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) ⊆
      hmsosReferenceBall o (r / 2))
    (hβ : Summable (quotientFiberBoltzmannWeight β
      (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)) :
    hmsosAllowedFamilyJoinMass
        (hmsosPeriodicMarkedCompleteLaw_of_summable β φ hβ)
        (hmsosPeriodicMarkedTruncatedLaw_of_summable β φ o r
          ⟨β, le_rfl, hβ⟩)
        (hmsosPeriodicMarkedDefectWindowTypes φ A) ≤
      ENNReal.toReal (hmsosPeriodicMarkedMixedThinWindowEventMass
        (B := historyBudget β) (r := (10 / 156 : ℝ) * r)
        (π := hmsosPeriodicMarkedCompleteLaw_of_summable β φ hβ)
        (ρ := hmsosPeriodicMarkedTruncatedLaw_of_summable β φ o r
          ⟨β, le_rfl, hβ⟩) A) +
        50 * ((A.filter fun x => hmsosReferenceMatchingRGEdges φ ∈
          hmsosBadWitnessEvent C₀ c L R B hR hL hB hsys hwitness φ x
            (Nat.floor (w * R * r))).card : ℝ) := by
  classical
  let π := hmsosPeriodicMarkedCompleteLaw_of_summable β φ hβ
  let ρ := hmsosPeriodicMarkedTruncatedLaw_of_summable β φ o r ⟨β, le_rfl, hβ⟩
  let types := hmsosPeriodicMarkedDefectWindowTypes φ A
  let thinEvent : Set (GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ)
      Set.univ (hmsosPeriodicMarkedDefectAllowed φ o r)) :=
    hmsosPeriodicMarkedMixedThinWindowEvent (φ := φ) (B := historyBudget β)
      (r := (10 / 156 : ℝ) * r) (L := Set.univ)
      (M := hmsosPeriodicMarkedDefectAllowed φ o r) A
  let thinMass := hmsosPeriodicMarkedMixedThinWindowEventMass
    (B := historyBudget β) (r := (10 / 156 : ℝ) * r) π ρ A
  let witnessSet := A.filter fun x => hmsosReferenceMatchingRGEdges φ ∈
    hmsosBadWitnessEvent C₀ c L R B hR hL hB hsys hwitness φ x
      (Nat.floor (w * R * r))
  by_cases hw : ∃ x ∈ A, hmsosReferenceMatchingRGEdges φ ∈
      hmsosBadWitnessEvent C₀ c L R B hR hL hB hsys hwitness φ x
        (Nat.floor (w * R * r))
  · obtain ⟨x, hxA, hxw⟩ := hw
    have hcount : 1 ≤ witnessSet.card := by
      apply Finset.card_pos.mpr
      exact ⟨x, Finset.mem_filter.mpr ⟨hxA, hxw⟩⟩
    have hcountR : (1 : ℝ) ≤ (witnessSet.card : ℝ) := by exact_mod_cast hcount
    have htailNonneg : 0 ≤ ENNReal.toReal thinMass := ENNReal.toReal_nonneg
    have hjoin := hmsosPeriodicMarkedJoinMass_le_one π ρ types
    change _ ≤ ENNReal.toReal thinMass + 50 * (witnessSet.card : ℝ)
    linarith
  · have hsubset : {p | gasSwitchExceptional
        (G := hmsosPeriodicMarkedDefectCarrier φ) types p} ⊆ thinEvent := by
      intro p hp
      have hthin := hmsosConditionalLocality_hthinSubset_of_noWitness
        C₀ c L R B hC₀ hc hR hL hB hBge hsys hwitness harea w hwscale φ A o r hA
        (by
          intro x hx hxw
          exact hw ⟨x, hx, hxw⟩)
        p hp
      simpa [thinEvent, hBudget, hmsosPeriodicMarkedDefectAllowed] using hthin
    have hjoin := hmsosPeriodicMarkedJoinMass_le_eventMass_of_subset π ρ types
      thinEvent hsubset
    change _ ≤ ENNReal.toReal thinMass + 50 * (witnessSet.card : ℝ)
    have hzero : witnessSet.card = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.filter_eq_empty_iff.mpr
      intro x hxA hxw
      exact hw ⟨x, hxA, hxw⟩
    simpa [thinMass, hmsosPeriodicMarkedPairEventENNMass,
      hmsosPeriodicMarkedMixedThinWindowEventMass, thinEvent, hzero] using hjoin

noncomputable def hmsosConditionalLocalityTwoCopyDecayConstant : ℝ :=
  min (1 / 624 : ℝ) (min
    (hmsosConditionalLocalityWitnessData.val.2 / 24)
    (hmsosConditionalLocalityWitnessData.val.1 ^ 2 / 96))

theorem hmsosConditionalLocalityTwoCopyDecayConstant_pos :
    0 < hmsosConditionalLocalityTwoCopyDecayConstant := by
  let C₀ := hmsosConditionalLocalityWitnessData.val.1
  let cw := hmsosConditionalLocalityWitnessData.val.2
  have hC₀ : 0 < C₀ := hmsosConditionalLocalityWitnessData.property.1
  have hcw : 0 < cw := hmsosConditionalLocalityWitnessData.property.2.1
  unfold hmsosConditionalLocalityTwoCopyDecayConstant
  apply lt_min
  · norm_num
  · apply lt_min
    · exact div_pos hcw (by norm_num)
    · exact div_pos (sq_pos_of_pos hC₀) (by norm_num)

/-- Source `#two-copy-locality-bound`: the full marked list law and the actual radius-truncated
marked law satisfy the conditional-locality estimate, uniformly over a compact positive slope
set. The same smaller witness constant is used in the exponential and in the possible-witness
event (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]). -/
theorem hmsosConditionalLocality_twoCopyLocalityBound_withUniformDecayConstant
    : ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K),
      ∃ cstar : ℝ,
        0 < cstar ∧
        ∀ β : ℝ, β₀ ≤ β →
        ∀ (hβ : hmsosConditionalLocalityBetaThreshold ≤ β),
          ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+,
          n₀ ≤ (n : ℕ) →
          (((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ∈ K →
          ∀ (r : ℕ),
          ∀ (φ : PeriodicFootprintReference n Θ₁ Θ₂)
            (A : HmsosReferenceWindow n Θ₁ Θ₂)
            (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)),
            (r : ℝ) ≤ cstar * (n : ℕ) →
            (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) ⊆
              hmsosReferenceBall o (r / 2) →
            hmsosAllowedFamilyTV
              (hmsosPeriodicMarkedCompleteLaw_of_summable β φ
                (hmsosConditionalLocalityWeightSummable_of_largeBeta β φ hβ))
              (hmsosPeriodicMarkedTruncatedLaw_of_summable β φ o r
                ⟨β, le_rfl,
                  hmsosConditionalLocalityWeightSummable_of_largeBeta β φ
                    hβ⟩)
              (hmsosPeriodicMarkedDefectView φ A) ≤
            50 * (A.card : ℝ) *
                Real.exp (-hmsosConditionalLocalityTwoCopyDecayConstant * β * r /
                  historyBudget β) +
              50 * ((A.filter fun x => hmsosReferenceMatchingRGEdges φ ∈
                hmsosConditionalLocalityBadWitnessEvent
                  hmsosConditionalLocalityWitnessData.val.1
                  hmsosConditionalLocalityWitnessData.val.2
                  (historyLength β) (historyRadius β) (historyBudget β)
                  hmsosConditionalLocalityWitnessData.property.2.2 φ x
                  (Nat.floor (hmsosConditionalLocalityTwoCopyDecayConstant *
                    historyRadius β * r))).card : ℝ) := by
  classical
  let C₀ := hmsosConditionalLocalityWitnessData.val.1
  let cw := hmsosConditionalLocalityWitnessData.val.2
  have hC₀ : 0 < C₀ := hmsosConditionalLocalityWitnessData.property.1
  have hcw : 0 < cw := hmsosConditionalLocalityWitnessData.property.2.1
  have hwitness : PeriodicFootprintWitnesses C₀ cw :=
    hmsosConditionalLocalityWitnessData.property.2.2
  obtain ⟨βthin, hthin⟩ := hmsosConditionalLocality_mixedThinWindowEventBound
  have hscaleEvent := TiltedIsing.Impl.Sos.historyScales C₀ hC₀
  obtain ⟨βscale, hscale⟩ := Filter.eventually_atTop.mp hscaleEvent
  have hareaEvent := TiltedIsing.Impl.Lozenge.witnessScales_eventually
    hC₀ hcw (by norm_num : (0 : ℝ) < 1)
  obtain ⟨βarea, harea⟩ := Filter.eventually_atTop.mp hareaEvent
  let β₀ := max 1 (max βscale (max βarea βthin))
  have hβ₀ : 0 < β₀ := by
    dsimp [β₀]
    exact lt_of_lt_of_le (by norm_num) (le_max_left 1 _)
  refine ⟨β₀, hβ₀, ?_⟩
  intro K hK
  obtain ⟨cK, hcK, hsystole⟩ := hmsosConditionalLocality_systoleLowerBound K hK
  let dWitness := min (cw / 24) (C₀ ^ 2 / 96)
  let c := hmsosConditionalLocalityTwoCopyDecayConstant
  let cstar := cK / 4
  have hdWitness : 0 < dWitness := by
    apply lt_min
    · exact div_pos hcw (by norm_num)
    · exact div_pos (sq_pos_of_pos hC₀) (by norm_num)
  have hc : 0 < c := hmsosConditionalLocalityTwoCopyDecayConstant_pos
  have hcoef : c ≤ 1 / 624 := by dsimp [c]; exact min_le_left _ _
  have hwbound : c ≤ dWitness := by
    dsimp [c, dWitness, hmsosConditionalLocalityTwoCopyDecayConstant]
    exact min_le_right _ _
  have hcstar : 0 < cstar := by dsimp [cstar]; positivity
  refine ⟨cstar, hcstar, ?_⟩
  intro β hβ₀ hβ
  have hinner : max βscale (max βarea βthin) ≤ β :=
    (le_max_right 1 (max βscale (max βarea βthin))).trans hβ₀
  have hβone : 1 ≤ β := (le_max_left 1 _).trans hβ₀
  have hβscale : βscale ≤ β :=
    (le_max_left βscale (max βarea βthin)).trans hinner
  have hβarea : βarea ≤ β :=
    (le_max_left βarea βthin).trans
      ((le_max_right βscale (max βarea βthin)).trans hinner)
  have hβthin : βthin ≤ β :=
    (le_max_right βarea βthin).trans
      ((le_max_right βscale (max βarea βthin)).trans hinner)
  have hsc := hscale β hβscale
  have hareaSc := harea β hβarea
  let n₀ := max (Nat.ceil (historyRadius β / (cw * cK)))
      (Nat.ceil (8 / cK))
  refine ⟨n₀, ?_⟩
  intro n Θ₁ Θ₂ hn hslopes r φ A o hradius hA
  have hNcast : (n₀ : ℝ) ≤ (n : ℕ) := by exact_mod_cast hn
  have hceilR : historyRadius β / (cw * cK) ≤ (n₀ : ℝ) := by
    exact (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_max_left _ _))
  have hceilConst : 8 / cK ≤ (n₀ : ℝ) := by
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
        mul_le_mul_of_nonneg_left hsysK (le_of_lt hcw)
  rcases hsc with ⟨hβpos, _, _, _, _, hR, hL, hB⟩
  rcases hareaSc with ⟨_, _, _, _, _, _, _, _, harea⟩
  have hBge : 1 ≤ historyBudget β := by
    unfold historyBudget
    exact_mod_cast (Nat.ceil_pos.mpr (Real.sqrt_pos.mpr hβpos))
  have hbudgetEq : historyBudget β = TiltedIsing.Impl.Lozenge.witnessBudget β := by
    unfold historyBudget TiltedIsing.Impl.Lozenge.witnessBudget
      TiltedIsing.Impl.Lozenge.witnessPowerScale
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
        exact harea
      _ = cw / historyRadius β ^ 2 := by rw [← hradiusWitness]
  have hgas : Summable (quotientFiberBoltzmannWeight β
      (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight) :=
    hmsosConditionalLocalityWeightSummable_of_largeBeta β φ hβ
  let π := hmsosPeriodicMarkedCompleteLaw_of_summable β φ hgas
  let ρ := hmsosPeriodicMarkedTruncatedLaw_of_summable β φ o r ⟨β, le_rfl, hgas⟩
  have hTV := hmsosPeriodicMarkedFiberTV_le_joinMass_of_summable β φ o r hgas A
  have hjoin := hmsosConditionalLocality_mixedMarkedJoinBound
    C₀ cw (historyLength β) (historyRadius β) (historyBudget β) β
    hC₀ hcw hR hL hB hBge hsys hwitness hareaFinal c hwbound
    rfl φ A o r hA hgas
  have hthinMass := hthin β hβthin n Θ₁ Θ₂ φ A r π ρ
  have hthinReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hthinMass
  rw [ENNReal.toReal_ofReal (by positivity :
    0 ≤ (A.card : ℝ) * 50 * Real.exp (-β * r / (624 * historyBudget β)))] at hthinReal
  have hBpos : 0 < historyBudget β := by linarith
  have hargNonneg : 0 ≤ β * (r : ℝ) / historyBudget β :=
    div_nonneg (mul_nonneg hβpos.le (Nat.cast_nonneg r)) hBpos.le
  have hcoef : c ≤ 1 / 624 := by dsimp [c]; exact min_le_left _ _
  have harg : -β * (r : ℝ) / (624 * historyBudget β) ≤
      -c * β * r / historyBudget β := by
    have hmul : c * (β * (r : ℝ) / historyBudget β) ≤
        (β * (r : ℝ) / historyBudget β) / 624 := by
      calc
        _ ≤ (1 / 624) * (β * (r : ℝ) / historyBudget β) :=
          mul_le_mul_of_nonneg_right hcoef hargNonneg
        _ = _ := by ring
    have hnormalized : -(β * (r : ℝ) / historyBudget β) / 624 ≤
        -(c * (β * (r : ℝ) / historyBudget β)) := by linarith
    have hleft : -β * (r : ℝ) / (624 * historyBudget β) =
        -(β * (r : ℝ) / historyBudget β) / 624 := by
      field_simp [ne_of_gt hBpos]
    have hright : -c * β * (r : ℝ) / historyBudget β =
        -(c * (β * (r : ℝ) / historyBudget β)) := by ring
    rw [hleft, hright]
    exact hnormalized
  have hexp : Real.exp (-β * (r : ℝ) / (624 * historyBudget β)) ≤
      Real.exp (-c * β * r / historyBudget β) := Real.exp_le_exp.mpr harg
  have hthinReal' : ENNReal.toReal
      (hmsosPeriodicMarkedMixedThinWindowEventMass
        (B := historyBudget β) (r := (10 / 156 : ℝ) * r) π ρ A) ≤
      50 * (A.card : ℝ) * Real.exp (-c * β * r / historyBudget β) := by
    calc
      _ ≤ (A.card : ℝ) * 50 * Real.exp (-β * r / (624 * historyBudget β)) := hthinReal
      _ = 50 * (A.card : ℝ) * Real.exp (-β * r / (624 * historyBudget β)) := by ring
      _ ≤ 50 * (A.card : ℝ) * Real.exp (-c * β * r / historyBudget β) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
  have hevent (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :
      hmsosReferenceMatchingRGEdges φ ∈
          hmsosConditionalLocalityBadWitnessEvent C₀ cw (historyLength β)
            (historyRadius β) (historyBudget β) hwitness φ x
            (Nat.floor (c * historyRadius β * r)) ↔
        hmsosReferenceMatchingRGEdges φ ∈
          hmsosBadWitnessEvent C₀ cw (historyLength β) (historyRadius β)
            (historyBudget β) hR hL hB hsys hwitness φ x
            (Nat.floor (c * historyRadius β * r)) := by
    unfold hmsosConditionalLocalityBadWitnessEvent
    constructor
    · rintro ⟨hR', hL', hB', hsys', hmem⟩
      have hRproof : hR' = hR := Subsingleton.elim _ _
      subst hR'
      have hLproof : hL' = hL := Subsingleton.elim _ _
      subst hL'
      have hBproof : hB' = hB := Subsingleton.elim _ _
      subst hB'
      have hsysproof : hsys' = hsys := Subsingleton.elim _ _
      subst hsys'
      exact hmem
    · intro hmem
      exact ⟨hR, hL, hB, hsys, hmem⟩
  have hfilterEq :
      (A.filter fun x => hmsosReferenceMatchingRGEdges φ ∈
        hmsosConditionalLocalityBadWitnessEvent C₀ cw (historyLength β)
          (historyRadius β) (historyBudget β) hwitness φ x
          (Nat.floor (c * historyRadius β * r))) =
      (A.filter fun x => hmsosReferenceMatchingRGEdges φ ∈
        hmsosBadWitnessEvent C₀ cw (historyLength β) (historyRadius β)
          (historyBudget β) hR hL hB hsys hwitness φ x
          (Nat.floor (c * historyRadius β * r))) := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun hx => ⟨hx.1, (hevent x).mp hx.2⟩,
      fun hx => ⟨hx.1, (hevent x).mpr hx.2⟩⟩
  have hjoinCanonical :
      hmsosAllowedFamilyJoinMass π ρ (hmsosPeriodicMarkedDefectWindowTypes φ A) ≤
        ENNReal.toReal (hmsosPeriodicMarkedMixedThinWindowEventMass
          (B := historyBudget β) (r := (10 / 156 : ℝ) * r) π ρ A) +
        50 * ((A.filter fun x => hmsosReferenceMatchingRGEdges φ ∈
          hmsosConditionalLocalityBadWitnessEvent C₀ cw (historyLength β)
            (historyRadius β) (historyBudget β) hwitness φ x
            (Nat.floor (c * historyRadius β * r))).card : ℝ) := by
    rw [hfilterEq]
    exact hjoin
  calc
    _ ≤ hmsosAllowedFamilyJoinMass π ρ (hmsosPeriodicMarkedDefectWindowTypes φ A) := hTV
    _ ≤ ENNReal.toReal
          (hmsosPeriodicMarkedMixedThinWindowEventMass
            (B := historyBudget β) (r := (10 / 156 : ℝ) * r) π ρ A) +
          50 * ((A.filter fun x => hmsosReferenceMatchingRGEdges φ ∈
            hmsosConditionalLocalityBadWitnessEvent C₀ cw (historyLength β)
              (historyRadius β) (historyBudget β) hwitness φ x
              (Nat.floor (c * historyRadius β * r))).card : ℝ) := by
        exact hjoinCanonical
    _ ≤ 50 * (A.card : ℝ) * Real.exp (-c * β * r / historyBudget β) +
          50 * ((A.filter fun x => hmsosReferenceMatchingRGEdges φ ∈
            hmsosConditionalLocalityBadWitnessEvent C₀ cw (historyLength β)
              (historyRadius β) (historyBudget β) hwitness φ x
              (Nat.floor (c * historyRadius β * r))).card : ℝ) :=
      add_le_add hthinReal' le_rfl

/-- Compatibility form of the source two-copy theorem, exposing its fixed rate existentially. -/
theorem hmsosConditionalLocality_twoCopyLocalityBound
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ c cstar : ℝ,
      0 < c ∧ 0 < cstar ∧
      ∀ᶠ β : ℝ in atTop,
        ∀ (hβ : hmsosConditionalLocalityBetaThreshold ≤ β),
          ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+,
          n₀ ≤ (n : ℕ) →
          (((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ∈ K →
          ∀ (r : ℕ),
          ∀ (φ : PeriodicFootprintReference n Θ₁ Θ₂)
            (A : HmsosReferenceWindow n Θ₁ Θ₂)
            (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)),
            (r : ℝ) ≤ cstar * (n : ℕ) →
            (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) ⊆
              hmsosReferenceBall o (r / 2) →
            hmsosAllowedFamilyTV
              (hmsosPeriodicMarkedCompleteLaw_of_summable β φ
                (hmsosConditionalLocalityWeightSummable_of_largeBeta β φ hβ))
              (hmsosPeriodicMarkedTruncatedLaw_of_summable β φ o r
                ⟨β, le_rfl,
                  hmsosConditionalLocalityWeightSummable_of_largeBeta β φ hβ⟩)
              (hmsosPeriodicMarkedDefectView φ A) ≤
            50 * (A.card : ℝ) * Real.exp (-c * β * r / historyBudget β) +
              50 * ((A.filter fun x => hmsosReferenceMatchingRGEdges φ ∈
                hmsosConditionalLocalityBadWitnessEvent
                  hmsosConditionalLocalityWitnessData.val.1
                  hmsosConditionalLocalityWitnessData.val.2
                  (historyLength β) (historyRadius β) (historyBudget β)
                  hmsosConditionalLocalityWitnessData.property.2.2 φ x
                  (Nat.floor (c * historyRadius β * r))).card : ℝ) := by
  obtain ⟨βtemp, hβtemp, hforall⟩ :=
    hmsosConditionalLocality_twoCopyLocalityBound_withUniformDecayConstant
  obtain ⟨cstar, hcstar, hboundAll⟩ := hforall K hK
  refine ⟨hmsosConditionalLocalityTwoCopyDecayConstant, cstar,
    hmsosConditionalLocalityTwoCopyDecayConstant_pos, hcstar, ?_⟩
  filter_upwards [eventually_ge_atTop βtemp] with β hβtemp
  intro hβ
  exact hboundAll β hβtemp hβ

/-!
## `prop:hmsos-conditional-locality#two-copy-locality-bound`

The Lean statement is the declaration immediately above, verbatim.

* Complete and radius-truncated periodic marked laws: the two arguments of
 `hmsosAllowedFamilyTV` are `hmsosPeriodicMarkedCompleteLaw_of_summable` and
 `hmsosPeriodicMarkedTruncatedLaw_of_summable`.
* Compact positive slope regime fixed first: `K` and `hK` precede all period quantifiers;
 `hslopes` restricts each pair to `K`.
* Large temperature and sufficiently large volume: the eventual-`β`, `hβ`, `n₀`, and `n₀ ≤ n`
 quantifier chain. The radius is quantified after the volume threshold; this `n₀` is independent
 of `r`.
* The local window condition: `hA: A ⊆ B(o,r/2)`.
* Thin-component exponential contribution: `50 * |A| * exp(-c β r / Bβ)`.
* Bad-witness contribution: the count of `x ∈ A` whose reference matching lies in the
 source bad-witness event at `floor(c Rβ r)`.
* `#bad-case` bridge: the no-witness alternative in
 `hmsosConditionalLocality_hthinSubset_of_noWitness` applies the geometric bad-case implication
 to the same boundary component; the component's witness is the source bad-case outcome.
* `#good-case` bridge: `hmsosPeriodicMarkedExceptional_hasRootedAssignment` is the assignment
 extraction used in the rooted candidate estimate recorded above.
* systole scale: `cstar > 0`, with the proof choosing `n₀` from the compact-set
 systole constant so the cutoff ball is below the systole.
-/

end
end TiltedIsing.Impl.Hmsos

end
