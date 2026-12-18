-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SosMixedEnvelopes
public import TiltedIsing.Impl.Sos.PositiveExpansionCoefficients
public import TiltedIsing.Impl.Lozenge.TorusPatternCount
public import TiltedIsing.Impl.Sos.SosPositiveGrouping

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open scoped Classical

noncomputable local instance mixedThinTileDecidableEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- Convert a reference dot/arrow face orbit to its periodic reference lozenge. -/
noncomputable def sosExpansionPeriodicTile (q : SosExpansionPlaquette φ hφ) :
    PeriodicTile n Θ₁ Θ₂ :=
  sosStackCoverTileToPeriodicTile (hφ := hφ)
    (sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ (Classical.choose φ.2)
      (sosOuterSurfaceReference φ hφ) q)

theorem sosExpansionPeriodicTile_injective :
    Function.Injective (sosExpansionPeriodicTile (φ := φ) (hφ := hφ)) :=
  sosStackCoverTileToPeriodicTile_injective.comp
    (sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ (Classical.choose φ.2)
      (sosOuterSurfaceReference φ hφ)).injective

/-- The actual reference-face window beneath a periodic lozenge pattern. -/
def sosEnlargedBudgetWindow (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    Set (SosExpansionPlaquette φ hφ) :=
  sosExpansionPeriodicTile ⁻¹' (P : Set _)

theorem sosEnlargedBudgetWindow_ncard_le (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    (sosEnlargedBudgetWindow (φ := φ) (hφ := hφ) P).ncard ≤ P.card := by
  rw [← Set.ncard_image_of_injective _ sosExpansionPeriodicTile_injective]
  exact (Set.ncard_le_ncard (Set.image_preimage_subset _ _)
    (Finset.finite_toSet P)).trans_eq (Set.ncard_coe_finset P)

/-- Every enlarged component pattern contains its actual base footprint (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem sosEnlargedComponentPattern_contains {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) :
    sosStackCoverComponentPeriodicTiles h C ⊆ sosEnlargedComponentPattern S h C := by
  by_cases hhigh : ((sosStackCoverComponentPeriodicTiles h C).card : ℝ) / Real.sqrt β ≤
      sosComponentTotalExcess h C
  · simp only [sosEnlargedComponentPattern, dif_pos hhigh]
    exact Finset.Subset.refl _
  · exact (sosEnlargedComponentPattern_isWitness_of_lowExcess S h C
      (lt_of_not_ge hhigh)).contains

/-- If all base footprints are inside `P`, every assigned carried reference face belongs to
the corresponding dot/arrow window. This keeps the finite-period identifications. -/
theorem sosEnlargedHistory_allowed_of_baseFootprints
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hbase : ∀ C, sosStackCoverComponentPeriodicTiles h C ⊆ P) :
    sosRestrictedHistoryAllowed φ hφ (sosEnlargedBudgetWindow P) h := by
  apply (sosExpansionHistoryFootprint_subset_iff h _).mp
  intro q hq
  obtain ⟨d, x, hx, hxe⟩ := Set.mem_iUnion.mp hq
  obtain ⟨r, hr, hxr⟩ := hx
  let C := (historyOverlapGraph h).connectedComponentMk d
  let e := sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ (Classical.choose φ.2)
    (sosOuterSurfaceReference φ hφ)
  have hxq : x = e q := by rw [← hxe]; exact (e.apply_symm_apply x).symm
  have ht : e q ∈ sosStackCoverComponentFaceTiles h C := by
    change e q ∈ (Finset.univ : Finset (SosStackCoverTile n Θ₁ Θ₂ φ)).filter _
    apply Finset.mem_filter.mpr
    refine ⟨@Finset.mem_univ (SosStackCoverTile n Θ₁ Θ₂ φ)
      (sosStackCoverTileFintype φ) (e q), r, ?_, ?_⟩
    · exact historyAssignedFootprint_subset_component h d hr
    · exact hxr.symm.trans (congrArg Subtype.val hxq)
  have htile : sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)
      (e q : SosStackCoverTile n Θ₁ Θ₂ φ) ∈ sosStackCoverComponentPeriodicTiles h C :=
    Finset.mem_image.mpr ⟨(e q : SosStackCoverTile n Θ₁ Θ₂ φ), ht, rfl⟩
  exact hbase C htile

/-- Every history summed by an enlarged coefficient has its base footprints in the prescribed
pattern, so its unrestricted half-temperature weight is covered by the history budget. -/
theorem sosEnlargedSummandIncluded_allowed {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hi : sosEnlargedSummandIncluded S h P) :
    sosRestrictedHistoryAllowed φ hφ (sosEnlargedBudgetWindow P) h := by
  apply sosEnlargedHistory_allowed_of_baseFootprints h P
  intro C q hq
  have hQ := sosEnlargedComponentPattern_contains S h C hq
  have hu : q ∈ sosEnlargedHistoryUnion S h := Set.mem_iUnion.mpr ⟨C, hQ⟩
  rw [hi.2] at hu
  exact hu

/-- The source thin classification pays at least `dβ |P| / √β` in total excess
(the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). No count of internal decompositions is left unsummed. -/
theorem sosEnlargedThin_excess_ge {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (ht : sosEnlargedSummandIsThin β h P) :
    historyThinThreshold β * (P.card : ℝ) / Real.sqrt β ≤ h.excess := by
  have hs : 0 < Real.sqrt β := Real.sqrt_pos.mpr S.betaPositive
  have hC (C : (historyOverlapGraph h).ConnectedComponent) :
      (if ((sosStackCoverComponentPeriodicTiles h C).card : ℝ) / Real.sqrt β ≤
        sosComponentTotalExcess h C then
          ((sosStackCoverComponentPeriodicTiles h C).card : ℝ) else 0) ≤
        Real.sqrt β * sosComponentTotalExcess h C := by
    split_ifs with hhigh
    · exact (div_le_iff₀ hs).mp hhigh |>.trans_eq (mul_comm _ _)
    · exact mul_nonneg hs.le (by
        rw [sosComponentTotalExcess_eq_sum_memberExcess]
        apply Finset.sum_nonneg
        intro d hd
        split_ifs <;> cases d <;> simp [sosHistoryMemberExcess])
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun C _ => hC C)
  rw [← Finset.mul_sum, sosPositiveHistory_excess_eq_sum_componentExcess] at hsum
  exact (div_le_iff₀ hs).mpr ((show _ ≤ sosEnlargedHighExcessFootprintSize β h from ht).trans
    (hsum.trans_eq (mul_comm _ _)))

/-- Pay for the enlarged thin classification with half of each actual Boltzmann weight,
then discard the enlarged-graph and witness tests at the fixed geometric temperature
(the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem sosEnlargedThin_half_temperature {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) S P ≤
      ENNReal.ofReal (Real.exp
        (-β * historyThinThreshold β * (P.card : ℝ) / (2 * Real.sqrt β))) *
      (∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
        if sosRestrictedHistoryAllowed φ hφ (sosEnlargedBudgetWindow P) h then
          ENNReal.ofReal (Real.exp (-(β / 2) * h.excess)) else 0) := by
  unfold sosEnlargedThinCoefficient
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro h
  by_cases hthin : sosEnlargedSummandIncluded S h P ∧ sosEnlargedSummandIsThin β h P
  · rw [if_pos hthin]
    have hall := sosEnlargedSummandIncluded_allowed S h P hthin.1
    rw [if_pos hall, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_left (sosEnlargedThin_excess_ge S h P hthin.2)
      S.betaPositive.le
    change -β * h.excess ≤ _
    have heq : β * (historyThinThreshold β * (P.card : ℝ) / Real.sqrt β) =
        β * historyThinThreshold β * (P.card : ℝ) / Real.sqrt β := by ring
    rw [heq] at hm
    have heq' : -β * historyThinThreshold β * (P.card : ℝ) / (2 * Real.sqrt β) =
        -(β * historyThinThreshold β * (P.card : ℝ) / Real.sqrt β) / 2 := by ring
    rw [heq']
    linarith
  · rw [if_neg hthin]
    exact zero_le

/-- The enlarged thin coefficient has the source exponential envelope with an absolute
threshold and the explicit absolute constant `c = 1/4` (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem sosMixedEnvelopes_thinEnvelope_bound :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
        (hφ : IsMonotoneSurface φ.1)
        (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
        (P : Finset (PeriodicTile n Θ₁ Θ₂)),
        sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) S P ≤
          ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * β ^ (2 / 5 : ℝ) * (P.card : ℝ))) := by
  obtain ⟨C, t₀, ε, hC, hb⟩ := sosPositiveBudget_node
  refine ⟨max (2 * t₀) (max 1 ((4 * C) ^ (5 / 2 : ℝ))), ?_⟩
  intro β hβ n Θ₁ Θ₂ φ hφ S P
  have ht : t₀ ≤ β / 2 := by have := (le_max_left _ _).trans hβ; linarith
  have hβ1 : 1 ≤ β := (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hlarge : (4 * C) ^ (5 / 2 : ℝ) ≤ β :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hlarge
    (by norm_num : (0 : ℝ) ≤ 2 / 5)
  rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 4 * C)] at hpow
  norm_num at hpow
  have hδ : ε (β / 2) + ε (β / 2 - ε (β / 2)) ≤ C := by
    apply ((hb _ ht).2.2.1).trans
    exact mul_le_of_le_one_right hC.le
      (Real.exp_le_one_iff.mpr (by linarith))
  let W := sosEnlargedBudgetWindow (φ := φ) (hφ := hφ) P
  have hbudget := (hb _ ht).2.2.2 n Θ₁ Θ₂ φ hφ W
  have hbudget' :
      (∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
        if sosRestrictedHistoryAllowed φ hφ W h then
          ENNReal.ofReal (Real.exp (-(β / 2) * h.excess)) else 0) ≤
        ENNReal.ofReal (Real.exp (C * (P.card : ℝ))) := by
    apply hbudget.trans
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hcard : (W.ncard : ℝ) ≤ (P.card : ℝ) := by
      exact_mod_cast (sosEnlargedBudgetWindow_ncard_le (φ := φ) (hφ := hφ) P)
    exact (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hcard hC.le)
  have hid : β * historyThinThreshold β / Real.sqrt β = β ^ (2 / 5 : ℝ) := by
    rw [historyThinThreshold, Real.sqrt_eq_rpow]
    conv_lhs => lhs; lhs; rw [← Real.rpow_one β]
    rw [← Real.rpow_add hβpos, ← Real.rpow_sub hβpos]
    norm_num
  apply (sosEnlargedThin_half_temperature S P).trans
  apply (mul_le_mul_of_nonneg_left hbudget' zero_le).trans
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have heq : -β * historyThinThreshold β * (P.card : ℝ) / (2 * Real.sqrt β) =
      -(β * historyThinThreshold β / Real.sqrt β) * (P.card : ℝ) / 2 := by ring
  rw [heq, hid]
  have hm := mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg P.card)
  nlinarith

/-- The enlarged thin envelope and ordinary rooted-pattern count, with all constants
absolute (`prop:sos-mixed-envelopes#thin-envelope`, the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem sosMixedEnvelopes_thinEnvelope_node :
    ∃ (c : ℝ) (C₀ : ℕ) (β₀ : ℝ), 0 < c ∧ 0 < C₀ ∧
      (∀ β : ℝ, β₀ ≤ β →
        ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
          (hφ : IsMonotoneSurface φ.1)
          (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
          (P : Finset (PeriodicTile n Θ₁ Θ₂)),
          sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) S P ≤
            ENNReal.ofReal (Real.exp (-c * β ^ (2 / 5 : ℝ) * (P.card : ℝ)))) ∧
      (∀ (L : AddSubgroup HexCoord) (s : ℕ) (root : QuotientHexVertex L),
        (TorusPatterns.rootedLozengePatterns root s).ncard ≤ C₀ ^ s) := by
  obtain ⟨β₀, hbound⟩ := sosMixedEnvelopes_thinEnvelope_bound
  obtain ⟨C₀, hC₀, hcount⟩ := TorusPatterns.rootedPatternCount_torus
  exact ⟨1 / 4, C₀, β₀, by norm_num, hC₀, hbound, hcount⟩

end TiltedIsing.Impl.Sos

end

/-!
## `prop:sos-mixed-envelopes#thin-envelope` (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`])

```lean
theorem sosMixedEnvelopes_thinEnvelope_node:
 ∃ (c: ℝ) (C₀ : ℕ) (β₀ : ℝ), 0 < c ∧ 0 < C₀ ∧
 (∀ β : ℝ, β₀ ≤ β →
 ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
 (hφ : IsMonotoneSurface φ.1)
 (S: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (P: Finset (PeriodicTile n Θ₁ Θ₂)),
 sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) S P ≤
 ENNReal.ofReal (Real.exp (-c * β ^ (2 / 5 : ℝ) * (P.card: ℝ)))) ∧
 (∀ (L: AddSubgroup HexCoord) (s: ℕ) (root: QuotientHexVertex L),
 (TorusPatterns.rootedLozengePatterns root s).ncard ≤ C₀ ^ s)
```

* Absolute constants and temperature threshold: `∃ c C₀ β₀` precedes all data, with
 `0 < c ∧ 0 < C₀`; the proof takes `c = 1/4`.
* Sufficiently large inverse temperature: `∀ β, β₀ ≤ β →`.
* Reference and periodic setting: every positive period triple and every monotone periodic
 `φ`; `S` is the already established enlarged-coefficient scale regime.
* Summand classification: `sosEnlargedThinCoefficient S P` uses the actual histories whose
 high-excess component footprints sum to at least `historyThinThreshold β * P.card`.
* Excess payment (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]): `sosEnlargedThin_excess_ge` proves
 `historyThinThreshold β * P.card / sqrt β ≤ h.excess` using exact component additivity.
* Half-temperature step (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]): `sosEnlargedThin_half_temperature` holds the
 geometric classification at β and drops its restrictions only after extracting the factor.
 `sosEnlargedSummandIncluded_allowed` places the remaining actual histories in the proved
 finite reference-face window; that window has at most `P.card` faces.
* Envelope conclusion: the first conjunct is the displayed `exp(-c β^(2/5) |P|)` bound.
 The identities `historyThinThreshold β = β^(-1/10)` and `B = sqrt β` are retained.
* Rooted count (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]): the second conjunct bounds all rooted ordinary connected
 lozenge patterns on every quotient by `C₀^s`, hence also the thin subclass. This is
 the `TorusPatterns.rootedPatternCount_torus`.
* Scope: the periodic history branch is the formalized source carrier.
-/
