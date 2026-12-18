-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Hmsos.ConditionalLocalityGoodCase
public import TiltedIsing.Impl.Hmsos.ConditionalLocalityMixedPeierls
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicMixedBudget
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Thin-component tail for a mixed marked pair

The source's connected-support count and activity estimate apply to a complete first marked gas
and a footprint-truncated second marked gas with the same complete activities
(the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]). -/

@[expose] public section
namespace TiltedIsing.Impl.Hmsos

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.ContourGas
open TiltedIsing.Impl.Sos
open Filter Topology
open scoped BigOperators Classical
noncomputable section
attribute [local instance] Classical.propDecidable

private noncomputable instance mixedThinTailSiteFintype (n Θ₁ Θ₂ : ℕ+) :
    Fintype (TransverseTorus n Θ₁ Θ₂) := by
  letI : Finite (TransverseTorus n Θ₁ Θ₂) :=
    transverseQuotientSites_finite (periodicFootprintQuotient n Θ₁ Θ₂)
  exact Fintype.ofFinite _

private noncomputable instance mixedThinTailSiteDecidableEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _

/-- Thin connected supports of a fixed size that meet a prescribed root set. -/
abbrev HmsosPeriodicMarkedThinRootedSupport {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (B : ℝ)
    (W : Finset (TransverseTorus n Θ₁ Θ₂)) (m : ℕ) :=
  {U : Finset (TransverseTorus n Θ₁ Θ₂) //
    hmsosGoodCaseRootedSupports W m U ∧
      ((periodicFootprintPattern φ U).card : ℝ) < B * U.card}

/-- Per-root mass of thin support assignments of size above the radius-derived cutoff, under
two marked laws. The diameter condition is supplied by the component geometry before this mass
is used (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]). -/
noncomputable def hmsosPeriodicMarkedThinRootedMass {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β B r : ℝ)
    (W : Finset (TransverseTorus n Θ₁ Θ₂))
    {L M : Set (HmsosPeriodicMarkedDefect φ)}
    (π : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) L)
    (ρ : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
      (hmsosPeriodicMarkedDefectActivityNNReal φ β) M) : ENNReal := by
  classical
  let N := ⌈r / (10 * B)⌉₊
  exact ∑' k : ℕ,
    ∑' U : HmsosPeriodicMarkedThinRootedSupport φ B W (N + k),
      ∑' F : HmsosGoodCaseAssignments U.1,
        hmsosPeriodicMarkedSupportAssignmentMass π ρ (F.1 0) (F.1 1)

private theorem hmsosMixedTail_tsum_le_card_mul {α : Type*} [Fintype α]
    (f : α → ENNReal) (e : ENNReal) (hf : ∀ a, f a ≤ e) :
    (∑' a : α, f a) ≤ (Fintype.card α : ENNReal) * e := by
  rw [tsum_fintype]
  calc
    (∑ a : α, f a) ≤ ∑ _a : α, e := Finset.sum_le_sum fun a _ => hf a
    _ = (Fintype.card α : ENNReal) * e := by simp [mul_comm]

/-- The source thin-component tail holds under any pair of marked laws with complete activities,
including complete ⊗ radius-truncated. -/
theorem hmsosConditionalLocality_mixedSupportRootMass :
    ∃ β₀ : ℝ, ∀ (β : ℝ), β₀ ≤ β →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
        (W : Finset (TransverseTorus n Θ₁ Θ₂)) (r : ℝ)
        {L M : Set (HmsosPeriodicMarkedDefect φ)}
        (π : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
          (hmsosPeriodicMarkedDefectActivityNNReal φ β) L)
        (ρ : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
          (hmsosPeriodicMarkedDefectActivityNNReal φ β) M),
        W.card ≤ 25 →
        hmsosPeriodicMarkedThinRootedMass φ β (historyBudget β) r W π ρ ≤
          ENNReal.ofReal (50 * Real.exp (-β * r / (40 * historyBudget β))) := by
  obtain ⟨βprod, hprod⟩ := hmsosConditionalLocality_goodCaseActivityProduct
  obtain ⟨βtail, htail⟩ := hmsosConditionalLocality_goodCaseGeometricTail
  let β₀ := max 1 (max βprod βtail)
  refine ⟨β₀, ?_⟩
  intro β hβ n Θ₁ Θ₂ φ W r L M π ρ hW
  have hβ₀ : max 1 (max βprod βtail) ≤ β := by simpa [β₀] using hβ
  have hβhigh : max βprod βtail ≤ β := (le_max_right _ _).trans hβ₀
  have hβprod : βprod ≤ β := (le_max_left _ _).trans hβhigh
  have hβtail : βtail ≤ β := (le_max_right _ _).trans hβhigh
  have hβpos : 0 < β := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hβ₀)
  have hBpos : 0 < historyBudget β := by
    unfold historyBudget
    exact_mod_cast (Nat.ceil_pos.mpr (Real.sqrt_pos.mpr hβpos))
  let N := ⌈r / (10 * historyBudget β)⌉₊
  have hGeom := htail β hβtail (historyBudget β) r hBpos
  have hterm (k : ℕ) :
      (∑' U : HmsosPeriodicMarkedThinRootedSupport φ (historyBudget β) W (N + k),
        ∑' F : HmsosGoodCaseAssignments U.1,
          hmsosPeriodicMarkedSupportAssignmentMass π ρ (F.1 0) (F.1 1)) ≤
        ENNReal.ofReal (25 * (192 : ℝ) ^ (N + k) *
          Real.exp (-β / 2 * ((N + k : ℕ) : ℝ))) := by
    let USet : Set (Finset (TransverseTorus n Θ₁ Θ₂)) :=
      {U | hmsosGoodCaseRootedSupports W (N + k) U ∧
        ((periodicFootprintPattern φ U).card : ℝ) < historyBudget β * U.card}
    let UType := ↥USet
    letI : Fintype UType := Fintype.ofFinite _
    have hUcount : (Fintype.card UType : ℝ) ≤ 25 * 64 ^ (N + k) := by
      have hcardN : Fintype.card UType = USet.ncard := by
        simpa [UType, USet, HmsosPeriodicMarkedThinRootedSupport] using
          (Set.fintypeCard_eq_ncard USet)
      rw [hcardN]
      have hsub : USet ⊆ hmsosGoodCaseRootedSupports W (N + k) := by
        intro U hU
        exact hU.1
      have hfinite := Set.toFinite (hmsosGoodCaseRootedSupports W (N + k))
      have hroot := hmsosGoodCase_rootedSupportCount W (N + k)
      have hn := (Set.ncard_le_ncard hsub hfinite).trans hroot
      have hn' : USet.ncard ≤ 25 * 64 ^ (N + k) :=
        hn.trans (Nat.mul_le_mul_right _ hW)
      exact_mod_cast hn'
    have hsumU : ∀ U : UType,
        (∑' F : HmsosGoodCaseAssignments U.1,
          hmsosPeriodicMarkedSupportAssignmentMass π ρ (F.1 0) (F.1 1)) ≤
          ENNReal.ofReal ((3 : ℝ) ^ (N + k) *
            Real.exp (-β / 2 * ((N + k : ℕ) : ℝ))) := by
      intro U
      letI : Fintype (HmsosGoodCaseAssignments U.1) := Fintype.ofFinite _
      have hAsum := hmsosMixedTail_tsum_le_card_mul
        (fun F : HmsosGoodCaseAssignments U.1 =>
          hmsosPeriodicMarkedSupportAssignmentMass π ρ (F.1 0) (F.1 1))
        (ENNReal.ofReal (Real.exp (-β / 2 * U.1.card))) ?_
      · have hAcountBase : Nat.card (HmsosGoodCaseAssignments U.1) ≤
            3 ^ U.1.card := by
          simpa [HmsosGoodCaseAssignments] using hmsosGoodCase_assignmentCount U.1
        have hAcount : Fintype.card (HmsosGoodCaseAssignments U.1) ≤ 3 ^ (N + k) := by
          have hcard : U.1.card = N + k := U.2.1.1
          rw [← Nat.card_eq_fintype_card]
          simpa [hcard] using hAcountBase
        have hAcast : (Fintype.card (HmsosGoodCaseAssignments U.1) : ENNReal) ≤
            ENNReal.ofReal ((3 : ℝ) ^ (N + k)) := by
          exact_mod_cast hAcount
        have hrealCard : (U.1.card : ℝ) = (N + k : ℕ) := by exact_mod_cast U.2.1.1
        rw [hrealCard] at hAsum
        calc
          _ ≤ (Fintype.card (HmsosGoodCaseAssignments U.1) : ENNReal) *
              ENNReal.ofReal (Real.exp (-β / 2 * ((N + k : ℕ) : ℝ))) := hAsum
          _ ≤ ENNReal.ofReal ((3 : ℝ) ^ (N + k)) *
              ENNReal.ofReal (Real.exp (-β / 2 * ((N + k : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_right hAcast bot_le
          _ = ENNReal.ofReal ((3 : ℝ) ^ (N + k) *
              Real.exp (-β / 2 * ((N + k : ℕ) : ℝ))) := by
              exact (ENNReal.ofReal_mul
                (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ (N + k))).symm
      · intro F
        let hF := F.2
        have hsub (a : Fin 2) (D : Finset (TransverseTorus n Θ₁ Θ₂))
            (hD : D ∈ F.1 a) : D ⊆ U.1 := by
          intro v hv
          have hvUnion : v ∈ (F.1 0).biUnion id ∪ (F.1 1).biUnion id := by
            fin_cases a
            · exact Finset.mem_union.mpr
                (Or.inl (Finset.mem_biUnion.mpr ⟨D, hD, hv⟩))
            · exact Finset.mem_union.mpr
                (Or.inr (Finset.mem_biUnion.mpr ⟨D, hD, hv⟩))
          rw [hF.2.2]
          exact hvUnion
        have hprob := hmsosConditionalLocality_mixedSupportAssignment_le_activityProduct
          β φ π ρ (F.1 0) (F.1 1)
          (fun D hD => hF.1 0 D hD) (fun D hD => hF.1 1 D hD)
        have hactivity := hprod β hβprod n Θ₁ Θ₂ φ U.1 F.1
          hF.1 hF.2.1 hsub hF.2.2 U.2.2
        exact hprob.trans (by simpa only [Fin.prod_univ_two] using hactivity)
    have hsumUtotal := hmsosMixedTail_tsum_le_card_mul
      (fun U : UType => ∑' F : HmsosGoodCaseAssignments U.1,
        hmsosPeriodicMarkedSupportAssignmentMass π ρ (F.1 0) (F.1 1))
      (ENNReal.ofReal ((3 : ℝ) ^ (N + k) *
        Real.exp (-β / 2 * ((N + k : ℕ) : ℝ)))) hsumU
    have hUcast : (Fintype.card UType : ENNReal) ≤
        ENNReal.ofReal (25 * (64 : ℝ) ^ (N + k)) := by exact_mod_cast hUcount
    calc
      _ ≤ (Fintype.card UType : ENNReal) *
            ENNReal.ofReal ((3 : ℝ) ^ (N + k) *
              Real.exp (-β / 2 * ((N + k : ℕ) : ℝ))) := hsumUtotal
      _ ≤ ENNReal.ofReal (25 * (64 : ℝ) ^ (N + k)) *
            ENNReal.ofReal ((3 : ℝ) ^ (N + k) *
              Real.exp (-β / 2 * ((N + k : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right hUcast bot_le
      _ = ENNReal.ofReal ((25 : ℝ) * (64 : ℝ) ^ (N + k)) *
            ENNReal.ofReal ((3 : ℝ) ^ (N + k) *
              Real.exp (-β / 2 * ((N + k : ℕ) : ℝ))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (25 * (192 : ℝ) ^ (N + k) *
            Real.exp (-β / 2 * ((N + k : ℕ) : ℝ))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hpow : (64 : ℝ) ^ (N + k) * (3 : ℝ) ^ (N + k) = (192 : ℝ) ^ (N + k) := by
            rw [← mul_pow]
            norm_num
          calc
            25 * (64 : ℝ) ^ (N + k) *
                ((3 : ℝ) ^ (N + k) * Real.exp (-β / 2 * ((N + k : ℕ) : ℝ))) =
                25 * ((64 : ℝ) ^ (N + k) * (3 : ℝ) ^ (N + k)) *
                  Real.exp (-β / 2 * ((N + k : ℕ) : ℝ)) := by ring
            _ = 25 * (192 : ℝ) ^ (N + k) *
                  Real.exp (-β / 2 * ((N + k : ℕ) : ℝ)) := by rw [hpow]
  unfold hmsosPeriodicMarkedThinRootedMass
  dsimp
  exact (ENNReal.tsum_le_tsum hterm).trans hGeom

/-- The additive diameter loss is absorbed by the elementary implication
`r/12 - 8 < 5 B m`, `B ≥ 1`, `m ≥ 1` ⇒ `r < 156 B m`. The source rooted-tail
bound at radius `10r/156` therefore gives the mixed-law tail at scale `r/(624 B)`.
-/
theorem hmsosConditionalLocality_mixedSupportRootMass_p51Scale :
    ∃ β₀ : ℝ, ∀ (β : ℝ), β₀ ≤ β →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
        (W : Finset (TransverseTorus n Θ₁ Θ₂)) (r : ℕ)
        {L M : Set (HmsosPeriodicMarkedDefect φ)}
        (π : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
          (hmsosPeriodicMarkedDefectActivityNNReal φ β) L)
        (ρ : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
          (hmsosPeriodicMarkedDefectActivityNNReal φ β) M),
        W.card ≤ 25 →
        hmsosPeriodicMarkedThinRootedMass φ β (historyBudget β)
            ((10 / 156 : ℝ) * r) W π ρ ≤
          ENNReal.ofReal
            (50 * Real.exp (-β * r / (624 * historyBudget β))) := by
  obtain ⟨β₀, hroot⟩ := hmsosConditionalLocality_mixedSupportRootMass
  refine ⟨β₀, ?_⟩
  intro β hβ n Θ₁ Θ₂ φ W r L M π ρ hW
  have h := hroot β hβ n Θ₁ Θ₂ φ W ((10 / 156 : ℝ) * r) π ρ hW
  have hexp : -β * ((10 / 156 : ℝ) * (r : ℝ)) /
      (40 * historyBudget β) = -β * (r : ℝ) /
        (624 * historyBudget β) := by ring
  rw [hexp] at h
  exact h

/-- The rooted marked-family tail at radius one starts at support size one. Reindexing its
geometric sum at the equivalent cutoff `10 B` gives an exponential in β, uniformly in the root
and the reference (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]; `cor:activities`). -/
theorem hmsosConditionalLocality_mixedSupportRootMass_radiusOne :
    ∃ β₀ : ℝ, ∀ (β : ℝ), β₀ ≤ β →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
        (W : Finset (TransverseTorus n Θ₁ Θ₂))
        {L M : Set (HmsosPeriodicMarkedDefect φ)}
        (π : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
          (hmsosPeriodicMarkedDefectActivityNNReal φ β) L)
        (ρ : Law (G := hmsosPeriodicMarkedDefectCarrier φ)
          (hmsosPeriodicMarkedDefectActivityNNReal φ β) M),
        W.card ≤ 25 →
        hmsosPeriodicMarkedThinRootedMass φ β (historyBudget β)
          (10 / 156 : ℝ) W π ρ ≤ ENNReal.ofReal (50 * Real.exp (-β / 4)) := by
  obtain ⟨β₀, hroot⟩ := hmsosConditionalLocality_mixedSupportRootMass
  refine ⟨max 1 β₀, ?_⟩
  intro β hβ n Θ₁ Θ₂ φ W L M π ρ hW
  have hβbase : β₀ ≤ β := (le_max_right 1 β₀).trans hβ
  have hβone : 1 ≤ β := (le_max_left 1 β₀).trans hβ
  have hBge : 1 ≤ historyBudget β := by
    unfold historyBudget
    exact_mod_cast (Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (by linarith)))
  have hBpos : 0 < historyBudget β := by linarith
  have hfrac : (10 / 156 : ℝ) / (10 * historyBudget β) =
      1 / (156 * historyBudget β) := by field_simp
  have hcutSmall : ⌈((10 / 156 : ℝ) / (10 * historyBudget β))⌉₊ = 1 := by
    rw [hfrac]
    have hlower : (0 : ℝ) < 1 / (156 * historyBudget β) := by positivity
    have hupper : 1 / (156 * historyBudget β) ≤ (1 : ℝ) := by
      exact (div_le_one (by positivity : 0 < 156 * historyBudget β)).2
        (by nlinarith [hBge])
    apply (Nat.ceil_eq_iff (by norm_num : (1 : ℕ) ≠ 0)).2
    exact ⟨by simpa using hlower, by simpa using hupper⟩
  have hcutLarge : ⌈(10 * historyBudget β) / (10 * historyBudget β)⌉₊ = 1 := by
    rw [div_self (ne_of_gt (by positivity))]
    norm_num
  have hmassEq : hmsosPeriodicMarkedThinRootedMass φ β (historyBudget β)
      (10 / 156 : ℝ) W π ρ =
      hmsosPeriodicMarkedThinRootedMass φ β (historyBudget β)
        (10 * historyBudget β) W π ρ := by
    unfold hmsosPeriodicMarkedThinRootedMass
    rw [hcutSmall, hcutLarge]
  have hlarge := hroot β hβbase n Θ₁ Θ₂ φ W (10 * historyBudget β) π ρ hW
  rw [hmassEq]
  have hexp : -β * (10 * historyBudget β) /
      (40 * historyBudget β) = -β / 4 := by
    field_simp
    ring
  rw [hexp] at hlarge
  exact hlarge

end
end TiltedIsing.Impl.Hmsos

end
