-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Hmsos.ConditionalLocalityParent

/-! # Radius-one covariance geometry

At radius one, a connecting component has at least one support square. A fat component therefore
already supplies a witness of the required one-step size; a thin component is counted by the
rooted one-defect tail (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Hmsos

open TiltedIsing.Impl.Ising.ContourGas
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

attribute [local instance] Classical.propDecidable
noncomputable local instance radiusOneTransverseEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _

/-- The radius-one mixed thin event pays for at least one support square. The one-root sum is
therefore bounded by `50 exp(-β/4)`, independent of the torus and reference. -/
theorem hmsosPeriodicMarkedMixedThinWindowEventMass_singleton_radiusOne :
    ∃ β₀ : ℝ, ∀ (β : ℝ), β₀ ≤ β →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
        {L M : Set (HmsosPeriodicMarkedDefect φ)}
        (π : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
          (hmsosPeriodicMarkedDefectActivityNNReal φ β) L)
        (ρ : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
          (hmsosPeriodicMarkedDefectActivityNNReal φ β) M)
        (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)),
      hmsosPeriodicMarkedMixedThinWindowEventMass (B := historyBudget β)
        (r := (10 / 156 : ℝ)) π ρ ({x} : HmsosReferenceWindow n Θ₁ Θ₂) ≤
        ENNReal.ofReal (50 * Real.exp (-β / 4)) := by
  obtain ⟨β₀, hroot⟩ :=
    hmsosConditionalLocality_mixedSupportRootMass_radiusOne
  refine ⟨max 1 β₀, ?_⟩
  intro β hβ n Θ₁ Θ₂ φ L M π ρ x
  have hβroot : β₀ ≤ β := (le_max_right 1 β₀).trans hβ
  let A : HmsosReferenceWindow n Θ₁ Θ₂ := {x}
  letI : Fintype ↥A := Fintype.ofFinite _
  have hrooted : ∀ y : ↥A,
      hmsosPeriodicMarkedThinRootedMass φ β (historyBudget β)
        (10 / 156 : ℝ) (hmsosPeriodicMixedRootSquares φ y.1) π ρ ≤
        ENNReal.ofReal (50 * Real.exp (-β / 4)) := by
    intro y
    exact hroot β hβroot n Θ₁ Θ₂ φ (hmsosPeriodicMixedRootSquares φ y.1)
      π ρ (hmsosPeriodicMixedRootSquares_card_le φ y.1)
  have hsum := hmsosPeriodicMarkedMixedThinWindowEventMass_le_rootMass
    (B := historyBudget β) (r := (10 / 156 : ℝ)) π ρ A
  calc
    hmsosPeriodicMarkedMixedThinWindowEventMass (B := historyBudget β)
        (r := (10 / 156 : ℝ)) π ρ A ≤
      ∑' y : ↥A, hmsosPeriodicMarkedThinRootedMass φ β (historyBudget β)
        (10 / 156 : ℝ) (hmsosPeriodicMixedRootSquares φ y.1) π ρ := hsum
    _ ≤ ENNReal.ofReal (50 * Real.exp (-β / 4)) := by
      rw [tsum_fintype]
      calc
        _ ≤ ∑ _y : ↥A, ENNReal.ofReal (50 * Real.exp (-β / 4)) :=
          Finset.sum_le_sum fun y _ => hrooted y
        _ = ENNReal.ofReal (50 * Real.exp (-β / 4)) := by
          simp [A, Finset.sum_const, nsmul_eq_mul]

/-- The source thin-component mass at radius one has the one-defect exponential bound. -/
theorem hmsosConditionalLocalityGoodCaseSourceEventMass_le_oneDefectTail :
    ∃ β₀ : ℝ, ∀ (β : ℝ), β₀ ≤ β →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
        (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
        (π : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
          (hmsosPeriodicMarkedDefectActivityNNReal φ β) Set.univ),
      hmsosConditionalLocalityGoodCaseSourceEventMass (B := historyBudget β)
        π ({x} : HmsosReferenceWindow n Θ₁ Θ₂) x 1 ≤
        ENNReal.ofReal (50 * Real.exp (-β / 4)) := by
  obtain ⟨β₀, htail⟩ :=
    hmsosPeriodicMarkedMixedThinWindowEventMass_singleton_radiusOne
  refine ⟨max 1 β₀, ?_⟩
  intro β hβ n Θ₁ Θ₂ φ x π
  have hβtail : β₀ ≤ β := (le_max_right 1 β₀).trans hβ
  have hβone : 1 ≤ β := (le_max_left 1 β₀).trans hβ
  have hBge : 1 ≤ historyBudget β := by
    unfold historyBudget
    exact_mod_cast (Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (by linarith)))
  have hmass := hmsosConditionalLocalityGoodCaseSourceEventMass_le_candidateMass_radiusOne
    π ({x} : HmsosReferenceWindow n Θ₁ Θ₂) x hBge
  exact hmass.trans (htail β hβtail n Θ₁ Θ₂ φ π π x)

/-- Pair mass is subadditive over the finite union of rooted thin events. -/
theorem hmsosPeriodicMarkedPairEventENNMass_le_finset_sum_radiusOne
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

/-- Radius-one complete-pair event mass: a connection either realizes a bad reference witness
or is covered by the one-defect thin-event tail. -/
theorem hmsosCompletePairWindowConnectionRealMass_le_of_split
    {n Θ₁ Θ₂ : ℕ+} (C₀ c L R B w β : ℝ)
    (hC₀ : 0 < C₀) (hc : 0 < c) (hR : 2 ≤ R)
    (hL : C₀ * R ^ 2 ≤ L) (hB : C₀ * L ≤ B) (hBge : 1 ≤ B)
    (hsys : R ≤ c * flatTorusSystole n Θ₁ Θ₂)
    (hwitness : PeriodicFootprintWitnesses C₀ c)
    (harea : C₀ * L / B ≤ c / R ^ 2)
    (hw : 0 < w) (hwscale : w ≤ min (c / 24) (C₀ ^ 2 / 96))
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A A' : HmsosReferenceWindow n Θ₁ Θ₂)
    (hsep : ∀ x ∈ (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
      ∀ y ∈ (A' : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
        (1 : ℕ∞) ≤ (honeycombTorus n Θ₁ Θ₂).edist x y)
    (hsplit : ∀ p, hmsosCompletePairWindowConnectionEvent φ A A' p →
      ∃ x ∈ A,
        hmsosReferenceMatchingRGEdges φ ∈
          hmsosBadWitnessEvent C₀ c L R B hR hL hB hsys hwitness φ x
            (Nat.floor (w * R)) ∨
        hmsosConditionalLocalityGoodCaseSourceEvent
          (B := B) (A := ({x} : HmsosReferenceWindow n Θ₁ Θ₂)) x 1 p)
    (π : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) Set.univ)
    (tail : ℝ) (htail : 0 ≤ tail)
    (hthin : ∀ x ∈ A,
      hmsosConditionalLocalityGoodCaseSourceEventMass
        (B := B) π ({x} : HmsosReferenceWindow n Θ₁ Θ₂) x 1 ≤ ENNReal.ofReal tail) :
    hmsosCompletePairEventRealMass π
        {p | hmsosCompletePairWindowConnectionEvent φ A A' p} ≤
      (A.card : ℝ) * tail + ((A.filter fun x =>
        hmsosReferenceMatchingRGEdges φ ∈
          hmsosBadWitnessEvent C₀ c L R B hR hL hB hsys hwitness φ x
            (Nat.floor (w * R))).card : ℝ) := by
  classical
  let W := A.filter fun x => hmsosReferenceMatchingRGEdges φ ∈
    hmsosBadWitnessEvent C₀ c L R B hR hL hB hsys hwitness φ x
      (Nat.floor (w * R))
  by_cases hW : W.Nonempty
  · have hcard : (1 : ℝ) ≤ (W.card : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.card_pos.mpr hW)
    have hmass := hmsosPeriodicMarkedPairEventENNMass_le_one π π
      {p | hmsosCompletePairWindowConnectionEvent φ A A' p}
    have hreal : hmsosCompletePairEventRealMass π
        {p | hmsosCompletePairWindowConnectionEvent φ A A' p} ≤ 1 := by
      dsimp [hmsosCompletePairEventRealMass]
      rw [hmsosPeriodicMarkedPairEventRealMass_eq_toReal π π]
      exact ENNReal.toReal_mono ENNReal.one_ne_top hmass
    have htailNonneg : 0 ≤ (A.card : ℝ) * tail :=
      mul_nonneg (Nat.cast_nonneg _) htail
    have hWcard : (W.card : ℝ) ≤ ((A.filter fun x =>
        hmsosReferenceMatchingRGEdges φ ∈
          hmsosBadWitnessEvent C₀ c L R B hR hL hB hsys hwitness φ x
            (Nat.floor (w * R))).card : ℝ) := by rfl
    change _ ≤ (A.card : ℝ) * tail + _
    have : (1 : ℝ) ≤ (A.card : ℝ) * tail +
        ((A.filter fun x => hmsosReferenceMatchingRGEdges φ ∈
          hmsosBadWitnessEvent C₀ c L R B hR hL hB hsys hwitness φ x
            (Nat.floor (w * R))).card : ℝ) := by
      nlinarith
    exact hreal.trans this
  · have hWempty : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hW
    have hnoBad : ∀ x ∈ A,
        hmsosReferenceMatchingRGEdges φ ∉
          hmsosBadWitnessEvent C₀ c L R B hR hL hB hsys hwitness φ x
            (Nat.floor (w * R)) := by
      intro x hx hxw
      have hxW : x ∈ W := by simp [W, hx, hxw]
      rw [hWempty] at hxW
      simpa using hxW
    have hsubset :
        {p | hmsosCompletePairWindowConnectionEvent φ A A' p} ⊆
        ⋃ x ∈ A, {p | hmsosConditionalLocalityGoodCaseSourceEvent
          (B := B) (A := ({x} : HmsosReferenceWindow n Θ₁ Θ₂)) x 1 p} := by
      intro p hp
      obtain ⟨x, hxA, hcase⟩ := hsplit p hp
      rcases hcase with hbad | hthinCase
      · exact False.elim (hnoBad x hxA hbad)
      · exact Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hxA, hthinCase⟩⟩
    have hsub : ∀ p ∈ {p | hmsosCompletePairWindowConnectionEvent φ A A' p},
        ∃ x ∈ A, p ∈ {p | hmsosConditionalLocalityGoodCaseSourceEvent
          (B := B) (A := ({x} : HmsosReferenceWindow n Θ₁ Θ₂)) x 1 p} := by
      intro p hp
      simpa [Set.mem_iUnion] using hsubset hp
    have hmass := hmsosPeriodicMarkedPairEventENNMass_le_finset_sum_radiusOne π A
      {p | hmsosCompletePairWindowConnectionEvent φ A A' p}
      (fun x => {p | hmsosConditionalLocalityGoodCaseSourceEvent
        (B := B) (A := ({x} : HmsosReferenceWindow n Θ₁ Θ₂)) x 1 p}) hsub
    have hmass' : hmsosPeriodicMarkedPairEventENNMass π π
        {p | hmsosCompletePairWindowConnectionEvent φ A A' p} ≤
          ∑ x ∈ A, ENNReal.ofReal tail :=
      hmass.trans (Finset.sum_le_sum fun x hx => hthin x hx)
    have hsumTop : (∑ x ∈ A, ENNReal.ofReal tail) ≠ ⊤ := by
      exact ENNReal.sum_ne_top.mpr (fun x hx => ENNReal.ofReal_ne_top)
    have hsumReal : (∑ x ∈ A, ENNReal.ofReal tail).toReal =
        (A.card : ℝ) * tail := by
      rw [ENNReal.toReal_sum (fun x hx => ENNReal.ofReal_ne_top)]
      simp [Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_ofReal htail]
    have hreal : hmsosCompletePairEventRealMass π
        {p | hmsosCompletePairWindowConnectionEvent φ A A' p} ≤
          (A.card : ℝ) * tail := by
      dsimp [hmsosCompletePairEventRealMass]
      rw [hmsosPeriodicMarkedPairEventRealMass_eq_toReal π π]
      exact (ENNReal.toReal_mono hsumTop hmass').trans_eq hsumReal
    have hWzero : W.card = 0 := by
      rw [hWempty]
      simp
    have hWreal : ((A.filter fun x => hmsosReferenceMatchingRGEdges φ ∈
        hmsosBadWitnessEvent C₀ c L R B hR hL hB hsys hwitness φ x
          (Nat.floor (w * R))).card : ℝ) = 0 := by
      exact_mod_cast hWzero
    rw [hWreal]
    linarith

/-- Radius-one complete-pair connections split at their nonempty boundary component. -/
theorem hmsosCompletePairWindowConnection_mem_badOrThin_radiusOne
    {n Θ₁ Θ₂ : ℕ+} (C₀ c L R B w : ℝ)
    (hC₀ : 0 < C₀) (hc : 0 < c) (hR : 2 ≤ R)
    (hL : C₀ * R ^ 2 ≤ L) (hB : C₀ * L ≤ B) (hBge : 1 ≤ B)
    (hsys : R ≤ c * flatTorusSystole n Θ₁ Θ₂)
    (hwitness : PeriodicFootprintWitnesses C₀ c)
    (harea : C₀ * L / B ≤ c / R ^ 2)
    (hw : 0 < w)
    (hwscale : w ≤ min (c / 24) (C₀ ^ 2 / 96))
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A A' : HmsosReferenceWindow n Θ₁ Θ₂)
    (hsep : ∀ x ∈ (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
      ∀ y ∈ (A' : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
        (1 : ℕ∞) ≤ (honeycombTorus n Θ₁ Θ₂).edist x y)
    (p : GasAllowedPair (G := hmsosPeriodicMarkedDefectCarrier φ) Set.univ Set.univ)
    (hjoin : hmsosCompletePairWindowConnectionEvent φ A A' p) :
    ∃ x ∈ (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
      hmsosReferenceMatchingRGEdges φ ∈
        hmsosBadWitnessEvent C₀ c L R B hR hL hB hsys hwitness φ x
          (Nat.floor (w * R)) ∨
      hmsosConditionalLocalityGoodCaseSourceEvent
        (B := B) (A := ({x} : HmsosReferenceWindow n Θ₁ Θ₂)) x 1 p := by
  classical
  obtain ⟨x, hxA, C, root, hC, hmeet, hleaves, hCconn, hsupport,
      M, hCM, hMC, hMsubset⟩ := hmsosCompletePairWindowConnection_hasBoundaryComponent
    φ A A' 1 hsep p hjoin
  let U := hmsosBoundaryComponentUnionSupport C
  by_cases hfat : periodicFootprintBad φ B U
  · obtain ⟨d, hdC, t, ht, hendpoint⟩ := hmeet
    have hpatternMember : x ∈
        periodicPatternSupport n Θ₁ Θ₂ (periodicFootprintPattern φ d.2) := by
      rcases hendpoint with hleft | hright
      · have hxEq : t.1 = x := by simpa using hleft
        subst x
        exact Finset.mem_biUnion.mpr ⟨t, ht, by simp⟩
      · have hxEq : quotientNeighbor (diagonalLattice n Θ₁ Θ₂) t.1 t.2 = x := by
          simpa using hright
        subst x
        exact Finset.mem_biUnion.mpr ⟨t, ht, by simp⟩
    have hdsub : d.2 ⊆ U := by
      intro v hv
      change v ∈ hmsosBoundaryComponentUnionSupport C
      exact Finset.mem_biUnion.mpr ⟨d, hdC, hv⟩
    have hxU : x ∈ periodicPatternSupport n Θ₁ Θ₂
        (periodicFootprintPattern φ U) :=
      periodicPatternSupport_mono n Θ₁ Θ₂
        (periodicFootprintPattern_mono φ hdsub) hpatternMember
    have hUpos : 1 ≤ U.card := Nat.succ_le_of_lt (Finset.card_pos.mpr hCconn.1)
    have hC2R2 : C₀ ^ 2 * R ^ 2 ≤ B := by
      calc
        C₀ ^ 2 * R ^ 2 = C₀ * (C₀ * R ^ 2) := by ring
        _ ≤ C₀ * L := mul_le_mul_of_nonneg_left hL hC₀.le
        _ ≤ B := hB
    have hwR : w * R ≤ B := by
      have hwC : w ≤ C₀ ^ 2 / 96 := hwscale.trans (min_le_right _ _)
      have hmul := mul_le_mul_of_nonneg_right hwC (by linarith : 0 ≤ R)
      have hRscaled : R / 96 ≤ R ^ 2 := by nlinarith [hR]
      have hRle : C₀ ^ 2 / 96 * R ≤ C₀ ^ 2 * R ^ 2 := by
        calc
          C₀ ^ 2 / 96 * R = C₀ ^ 2 * (R / 96) := by ring
          _ ≤ C₀ ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_left hRscaled (sq_nonneg C₀)
      exact hmul.trans (hRle.trans hC2R2)
    have hpatternCard : (B * U.card : ℝ) ≤
        (periodicFootprintPattern φ U).card := by
      simpa [periodicFootprintBad] using hfat
    have hBcard : B ≤ (periodicFootprintPattern φ U).card := by
      calc
        B = B * 1 := by ring
        _ ≤ B * U.card := mul_le_mul_of_nonneg_left
          (by exact_mod_cast hUpos) (le_of_lt (lt_of_lt_of_le (by norm_num) hBge))
        _ ≤ (periodicFootprintPattern φ U).card := hpatternCard
    have hwitnessU := hwitness n Θ₁ Θ₂ φ U hCconn R L B hR hL hB hsys hfat
    have hcontain : (periodicFootprintPattern φ U).card ≤
        (periodicFootprintWitness φ U L R hR).card :=
      Finset.card_le_card hwitnessU.contains
    have hsize : (Nat.floor (w * R) : ℝ) ≤
        (periodicFootprintWitness φ U L R hR).card := by
      calc
        (Nat.floor (w * R) : ℝ) ≤ w * R := Nat.floor_le (by positivity)
        _ ≤ B := hwR
        _ ≤ (periodicFootprintPattern φ U).card := hBcard
        _ ≤ (periodicFootprintWitness φ U L R hR).card := by exact_mod_cast hcontain
    have hbad := hmsosBadWitnessEvent_of_witnessCard C₀ c L R B hR hL hB hsys
      hwitness φ U hCconn hfat x hxU (Nat.floor (w * R)) hsize
    exact ⟨x, hxA, Or.inl hbad⟩
  · have hthin : ((periodicFootprintPattern φ U).card : ℝ) < B * U.card := by
      unfold periodicFootprintBad at hfat
      exact lt_of_not_ge hfat
    have hF : (p.1.val.val : Set (HmsosPeriodicMarkedDefect φ)).Pairwise
        hmsosPeriodicMarkedDefectsCompatible := by
      intro d hd e he hde
      exact p.1.val.property hd he hde
    have hG : (p.2.val.val : Set (HmsosPeriodicMarkedDefect φ)).Pairwise
        hmsosPeriodicMarkedDefectsCompatible := by
      intro d hd e he hde
      exact p.2.val.property hd he hde
    let assignments := hmsosMarkedComponentSupportAssignment M
    have hvalid := hmsosMarkedComponentSupportAssignment_valid φ
      p.1.val.val p.2.val.val hF hG M hMsubset
    have hunion : U = (assignments 0).biUnion id ∪ (assignments 1).biUnion id := by
      simpa [U, assignments] using
        (hmsosMarkedComponentSupportAssignment_union C M hCM hMC)
    let assignment : HmsosGoodCaseAssignments U :=
      ⟨assignments, hvalid.1, hvalid.2, hunion⟩
    have hfirst : ∀ D ∈ assignment.1 0, ∃ d ∈ p.1.val.val, d.support = D := by
      intro D hD
      obtain ⟨v, hvM, htag, hsupp⟩ :=
        (hmsosMarkedComponentSupportAssignment_mem_iff M 0 D).mp hD
      have hvP := hMsubset hvM
      rcases v with ⟨tag, d⟩
      have htag' : tag = 0 := htag
      subst tag
      have hd : d ∈ p.1.val.val := by
        simpa [hmsosMarkedCopyPresent] using hvP
      exact ⟨d, hd, hsupp⟩
    have hsecond : ∀ D ∈ assignment.1 1, ∃ d ∈ p.2.val.val, d.support = D := by
      intro D hD
      obtain ⟨v, hvM, htag, hsupp⟩ :=
        (hmsosMarkedComponentSupportAssignment_mem_iff M 1 D).mp hD
      have hvP := hMsubset hvM
      rcases v with ⟨tag, d⟩
      have htag' : tag = 1 := htag
      subst tag
      have hd : d ∈ p.2.val.val := by
        simpa [hmsosMarkedCopyPresent] using hvP
      exact ⟨d, hd, hsupp⟩
    refine ⟨x, hxA, Or.inr ?_⟩
    refine ⟨root, C, hC, hmeet, hleaves, hCconn, hthin, assignment, hfirst, hsecond⟩

/-- The radius-one split and the one-defect tail give the complete-pair connection mass bound. -/
theorem hmsosCompletePairWindowConnectionRealMass_le_radiusOne
    {n Θ₁ Θ₂ : ℕ+} (C₀ c L R B w β : ℝ)
    (hC₀ : 0 < C₀) (hc : 0 < c) (hR : 2 ≤ R)
    (hL : C₀ * R ^ 2 ≤ L) (hB : C₀ * L ≤ B) (hBge : 1 ≤ B)
    (hsys : R ≤ c * flatTorusSystole n Θ₁ Θ₂)
    (hwitness : PeriodicFootprintWitnesses C₀ c)
    (harea : C₀ * L / B ≤ c / R ^ 2)
    (hw : 0 < w) (hwscale : w ≤ min (c / 24) (C₀ ^ 2 / 96))
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A A' : HmsosReferenceWindow n Θ₁ Θ₂)
    (hsep : ∀ x ∈ (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
      ∀ y ∈ (A' : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
        (1 : ℕ∞) ≤ (honeycombTorus n Θ₁ Θ₂).edist x y)
    (π : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) Set.univ)
    (tail : ℝ) (htail : 0 ≤ tail)
    (hthin : ∀ x ∈ A,
      hmsosConditionalLocalityGoodCaseSourceEventMass
        (B := B) π ({x} : HmsosReferenceWindow n Θ₁ Θ₂) x 1 ≤ ENNReal.ofReal tail) :
    hmsosCompletePairEventRealMass π
        {p | hmsosCompletePairWindowConnectionEvent φ A A' p} ≤
      (A.card : ℝ) * tail + ((A.filter fun x =>
        hmsosReferenceMatchingRGEdges φ ∈
          hmsosBadWitnessEvent C₀ c L R B hR hL hB hsys hwitness φ x
            (Nat.floor (w * R))).card : ℝ) := by
  apply hmsosCompletePairWindowConnectionRealMass_le_of_split
    C₀ c L R B w β hC₀ hc hR hL hB hBge hsys hwitness harea hw hwscale
    φ A A' hsep ?_ π tail htail hthin
  intro p hp
  exact hmsosCompletePairWindowConnection_mem_badOrThin_radiusOne
    C₀ c L R B w hC₀ hc hR hL hB hBge hsys hwitness harea hw hwscale
    φ A A' hsep p hp

end
end TiltedIsing.Impl.Hmsos
end
