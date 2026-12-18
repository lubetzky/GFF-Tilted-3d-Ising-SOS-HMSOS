-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorFatPresentation
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorEnlargedBounds
public import TiltedIsing.Impl.RG.MarkedWitnessFamily

/-! # Witness support of the actual regrouped auxiliary fat envelope -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Filter TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical ENNReal
noncomputable section

/-- At the manuscript scales, every nonzero regrouped auxiliary fat envelope
has a six-class witness at the interface size threshold. The enlarged
geometric constant is common to every sector and contact perturbation
(Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryGasRegroupedFatEnvelope_witnessSupport_with_constant :
    ∀ {C₀ : ℕ},
    ∀ᶠ β : ℝ in atTop, ∀ (U : InterfacePerturbation C₀) (s : U.family.Sector)
      (h₃ : AuxiliarySectorVerticalActive (U.sectorEquiv s)),
      let S := U.sectorEquiv s
      let L := ⌈β ^ (1 / 10 : ℝ)⌉₊
      let R := historyRadius β
      ∃ (hL : 2 ≤ L) (hR : 2 ≤ R),
        ∀ (t : ℝ) (P : Finset (U.family.Plaquette (some s))),
        auxiliaryGasRegroupedFatEnvelope U s h₃ β L hL R hR t P ≠ 0 →
        let W := (P.subtype (· ∈ interfacePerturbedContactFaces U s (auxiliaryReference S))).map
          (auxiliaryContactReferenceTile U s)
        let E := periodicTilePattern S.n S.Θ₁ S.Θ₂ W
        E ∈ markedWitnessFamilyAtBudget interfaceAuxiliaryFatWitnessConstant β (interfaceHistoryBudget β) S.n S.Θ₁ S.Θ₂ ∧
        ∀ root ∈ TorusPatterns.lozengePatternSupport E,
          ∃ p : PeriodicSixUnionPresentation S.n S.Θ₁ S.Θ₂ R
            (historyThinThreshold β + interfaceAuxiliaryFatWitnessConstant * historyLength β / interfaceHistoryBudget β)
            (interfaceAuxiliaryFatWitnessConstant * R ^ 2 / historyLength β) E.card root, p.tiles = E := by
  let C := interfaceAuxiliaryExceptionalConstant
  let K := max 40 C
  have hclasses := @auxiliaryGasFatFamily_sixClass_with_constant
  intro C₀
  let m := max 1 (C₀ : ℝ)
  have hm : 1 ≤ m := le_max_left _ _
  filter_upwards [eventually_gt_atTop (1 : ℝ), historyScales m (by linarith)]
    with β hβ hsc
  intro U s h₃ S L R
  have hL' : (L : ℝ) = historyLength β := rfl
  have hR : 2 ≤ R := hsc.2.2.2.2.2.1
  have hlen : m * R ^ 2 ≤ (L : ℝ) := hL'.symm ▸ hsc.2.2.2.2.2.2.1
  have hRsq : (4 : ℝ) ≤ R ^ 2 := by nlinarith
  have hLfour : (4 : ℝ) * m ≤ (L : ℝ) := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hRsq (by linarith)).trans hlen
  have hmL : m ≤ (L : ℝ) := by linarith
  have hL : 2 ≤ L := by
    have h : (2 : ℝ) ≤ (L : ℝ) := by nlinarith
    exact_mod_cast h
  refine ⟨hL, hR, ?_⟩
  intro t P hP W E
  unfold auxiliaryGasRegroupedFatEnvelope at hP
  dsimp only at hP
  let D := auxiliaryNormalizedGasData U s 0
  let G := auxiliaryNormalizedGasData U s t
  let Q := (auxiliaryGas_exists_enlargedGroupWindows U s h₃ β L hL R hR).choose
  let term (F : {F : Finset G.Config // ValidFamily G.ov F}) : ℝ≥0∞ :=
    if mixedComponents Q F.val = {F.val} ∧ mixedFamilyPattern Q F.val = P ∧
      (∑ g ∈ F.val.filter (fun g =>
        ((D.pattern g).card : ℝ) ≤ interfaceHistoryBudget β * auxiliaryGasCost U s g),
          ((D.pattern g).card : ℝ)) < β ^ (-(1 / 10 : ℝ)) * (P.card : ℝ)
    then G.absWeight (familyConfig F.val) else 0
  have hex : ∃ F, term F ≠ 0 := by
    by_contra! h
    exact hP (ENNReal.tsum_eq_zero.mpr h)
  obtain ⟨F, hF⟩ := hex
  unfold term at hF
  split_ifs at hF with h <;> try contradiction
  have hfat := h.2.2
  rw [← h.2.1] at hfat
  obtain ⟨hsize, hp⟩ := hclasses U s h₃ β hβ L hL R hR t F.val F.property h.1 hfat hF
  rw [h.2.1] at hsize hp
  have hWne : W.Nonempty := Finset.card_pos.mp (by
    exact_mod_cast (interfaceHistoryBudget_pos (lt_trans zero_lt_one hβ)).trans hsize)
  obtain ⟨q, hq⟩ := hWne
  have hroot : q.1 ∈ periodicPatternSupport S.n S.Θ₁ S.Θ₂ W :=
    (Lozenge.mem_periodicPatternSupport_iff _ _ _ _ _).mpr ⟨q, hq, Or.inl rfl⟩
  obtain ⟨p, he, _⟩ := hp q.1 hroot
  have hc : E.card = W.card := by
    change p.tiles = E at he
    rw [← he]
    exact p.size_eq
  have hδ : β ^ (-(1 / 10 : ℝ)) +
      max (38 * (L : ℝ) + 3) (2 * (C₀ : ℝ)) / interfaceHistoryBudget β ≤
      historyThinThreshold β + K * historyLength β / interfaceHistoryBudget β := by
    rw [← hL']
    have hB := interfaceHistoryBudget_pos (lt_trans zero_lt_one hβ)
    have hLp : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    have hcoef : max (38 * (L : ℝ) + 3) (2 * (C₀ : ℝ)) ≤ K * (L : ℝ) := by
      have h40 : (40 : ℝ) * L ≤ K * L :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hLp.le
      have hC₀ : (C₀ : ℝ) ≤ L := (le_max_right _ _).trans hmL
      exact (max_le (by linarith [show (2 : ℝ) ≤ L by exact_mod_cast hL])
        (by linarith)).trans h40
    exact add_le_add le_rfl (div_le_div_of_nonneg_right hcoef hB.le)
  have hκ : C * R ^ 2 / (L : ℝ) ≤ K * R ^ 2 / historyLength β := by
    rw [← hL']
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) (by positivity)
  constructor
  · refine ⟨by simpa only [hc] using hsize.le, q.1, ?_⟩
    rw [hc]
    have hd := Real.rpow_nonneg (le_of_lt (lt_trans zero_lt_one hβ)) (-(1 / 10 : ℝ))
    have hKd : historyThinThreshold β ≤ K * historyThinThreshold β := by
      simpa only [one_mul, historyThinThreshold] using
        mul_le_mul_of_nonneg_right ((by norm_num : (1 : ℝ) ≤ 40).trans (le_max_left 40 C)) hd
    refine ⟨p.mono (hδ.trans ?_) hκ, he⟩
    rw [mul_add, ← mul_div_assoc]
    exact add_le_add hKd le_rfl
  · intro root hroot
    change root ∈ TorusPatterns.lozengePatternSupport (periodicTilePattern S.n S.Θ₁ S.Θ₂ W) at hroot
    rw [periodicTilePattern_support] at hroot
    obtain ⟨p', he', _⟩ := hp root hroot
    rw [hc]
    exact ⟨p'.mono hδ hκ, he'⟩

/-- The auxiliary fat envelope is supported by witnesses at an absolute constant. -/
theorem auxiliaryGasRegroupedFatEnvelope_witnessSupport :
    ∃ C : ℝ, 0 < C ∧ ∀ {C₀ : ℕ},
      ∀ᶠ β : ℝ in atTop, ∀ (U : InterfacePerturbation C₀) (s : U.family.Sector)
        (h₃ : AuxiliarySectorVerticalActive (U.sectorEquiv s)),
        let S := U.sectorEquiv s
        let L := ⌈β ^ (1 / 10 : ℝ)⌉₊
        let R := historyRadius β
        ∃ (hL : 2 ≤ L) (hR : 2 ≤ R),
          ∀ (t : ℝ) (P : Finset (U.family.Plaquette (some s))),
          auxiliaryGasRegroupedFatEnvelope U s h₃ β L hL R hR t P ≠ 0 →
          let W := (P.subtype (· ∈ interfacePerturbedContactFaces U s (auxiliaryReference S))).map
            (auxiliaryContactReferenceTile U s)
          let E := periodicTilePattern S.n S.Θ₁ S.Θ₂ W
          E ∈ markedWitnessFamilyAtBudget C β (interfaceHistoryBudget β) S.n S.Θ₁ S.Θ₂ ∧
          ∀ root ∈ TorusPatterns.lozengePatternSupport E,
            ∃ p : PeriodicSixUnionPresentation S.n S.Θ₁ S.Θ₂ R
              (historyThinThreshold β + C * historyLength β / interfaceHistoryBudget β)
              (C * R ^ 2 / historyLength β) E.card root, p.tiles = E :=
  ⟨interfaceAuxiliaryFatWitnessConstant, interfaceAuxiliaryFatWitnessConstant_pos,
    @auxiliaryGasRegroupedFatEnvelope_witnessSupport_with_constant⟩

end
end TiltedIsing.Impl.RG
