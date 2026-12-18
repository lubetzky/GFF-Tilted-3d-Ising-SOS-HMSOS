-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryFatEnvelopeSupport
public import TiltedIsing.Impl.Interface.InterfaceInputWitnessFamily
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorFatCounts

/-! # Witness support and rooted entropy of the revised torus fat envelope -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Filter Topology TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical ENNReal
noncomputable section

/-- At the manuscript scales, every nonzero regrouped auxiliary fat envelope
has a six-class witness at the interface size threshold. The enlarged
geometric constant is common to every sector and contact perturbation
(Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryLiftFirstFatEnvelope_witnessSupport_with_constant :
    ∀ {C₀ : ℕ},
    ∀ᶠ β : ℝ in atTop, ∀ (U : InterfacePerturbation C₀) (s : U.family.Sector)
      (h₃ : AuxiliarySectorVerticalActive (U.sectorEquiv s)),
      let S := U.sectorEquiv s
      let L := ⌈β ^ (1 / 10 : ℝ)⌉₊
      let R := historyRadius β
      ∃ (hL : 2 ≤ L) (hR : 2 ≤ R),
        ∀ (t : ℝ) (P : Finset (U.family.Plaquette (some s))),
        auxiliaryLiftFirstEnlargedSplitEnvelope U s false t β L hL R hR P ≠ 0 →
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
  obtain ⟨hsize, hp⟩ := auxiliaryLiftFirstFatEnvelope_sixClass U s h₃ t β hβ L hL R hR P hP
  have hWne : W.Nonempty := Finset.card_pos.mp (by
    exact_mod_cast (interfaceHistoryBudget_pos (lt_trans zero_lt_one hβ)).trans hsize)
  obtain ⟨q, hq⟩ := hWne
  have hroot : q.1 ∈ periodicPatternSupport S.n S.Θ₁ S.Θ₂ W :=
    (Lozenge.mem_periodicPatternSupport_iff _ _ _ _ _).mpr ⟨q, hq, Or.inl rfl⟩
  obtain ⟨p, he⟩ := hp q.1 hroot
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
    obtain ⟨p', he'⟩ := hp root hroot
    rw [hc]
    exact ⟨p'.mono hδ hκ, he'⟩

-- Statement (§4 [`sec:model-grassmann`]). The actual nonzero
-- fat envelope at the source scales belongs to the interface's enlarged
-- witness family with the doubled history budget.
theorem auxiliaryLiftFirstFatEnvelope_mem_interfaceSixClassFamily {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∀ᶠ β : ℝ in atTop, ∀ (s : U.family.Sector)
      (h₃ : AuxiliarySectorVerticalActive (U.sectorEquiv s)),
      let S := U.sectorEquiv s
      let L := ⌈β ^ (1 / 10 : ℝ)⌉₊
      let R := historyRadius β
      ∃ (hL : 2 ≤ L) (hR : 2 ≤ R),
        ∀ (t : ℝ) (P : Finset (U.family.Plaquette (some s))),
          auxiliaryLiftFirstEnlargedSplitEnvelope U s false t β L hL R hR P ≠ 0 →
          let W := (P.subtype (· ∈ interfacePerturbedContactFaces U s (auxiliaryReference S))).map
            (auxiliaryContactReferenceTile U s)
          periodicTilePattern S.n S.Θ₁ S.Θ₂ W ∈ interfaceSixClassFamily U β S.n S.Θ₁ S.Θ₂ := by
  filter_upwards [auxiliaryLiftFirstFatEnvelope_witnessSupport_with_constant (C₀ := C₀),
    eventually_ge_atTop (0 : ℝ)] with β hsupport hβ
  intro s h₃ S L R
  obtain ⟨hL, hR, hs⟩ := hsupport U s h₃
  refine ⟨hL, hR, fun t P hP => ?_⟩
  exact markedWitnessFamilyAtBudget_mono (interfaceAuxiliaryFatWitnessConstant_le_witnessConstantOf U)
    hβ (interfaceHistoryBudget_nonneg β) (hs t P hP).1

/-- The auxiliary fat envelope is supported by witnesses at an absolute constant. -/
theorem auxiliaryLiftFirstFatEnvelope_witnessSupport :
    ∃ C : ℝ, 0 < C ∧ ∀ {C₀ : ℕ},
      ∀ᶠ β : ℝ in atTop, ∀ (U : InterfacePerturbation C₀) (s : U.family.Sector)
        (h₃ : AuxiliarySectorVerticalActive (U.sectorEquiv s)),
        let S := U.sectorEquiv s
        let L := ⌈β ^ (1 / 10 : ℝ)⌉₊
        let R := historyRadius β
        ∃ (hL : 2 ≤ L) (hR : 2 ≤ R),
          ∀ (t : ℝ) (P : Finset (U.family.Plaquette (some s))),
          auxiliaryLiftFirstEnlargedSplitEnvelope U s false t β L hL R hR P ≠ 0 →
          let W := (P.subtype (· ∈ interfacePerturbedContactFaces U s (auxiliaryReference S))).map
            (auxiliaryContactReferenceTile U s)
          let E := periodicTilePattern S.n S.Θ₁ S.Θ₂ W
          E ∈ markedWitnessFamilyAtBudget C β (interfaceHistoryBudget β) S.n S.Θ₁ S.Θ₂ ∧
          ∀ root ∈ TorusPatterns.lozengePatternSupport E,
            ∃ p : PeriodicSixUnionPresentation S.n S.Θ₁ S.Θ₂ R
              (historyThinThreshold β + C * historyLength β / interfaceHistoryBudget β)
              (C * R ^ 2 / historyLength β) E.card root, p.tiles = E :=
  ⟨interfaceAuxiliaryFatWitnessConstant, interfaceAuxiliaryFatWitnessConstant_pos,
    @auxiliaryLiftFirstFatEnvelope_witnessSupport_with_constant⟩

/-- The actual rooted supports of the regrouped auxiliary fat envelopes obey
the periodic net count and the fatness estimate at the manuscript scales.
The bounds are uniform in the auxiliary matching and the weight temperature
(Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryLiftFirstFatEnvelope_geometry_count :
    ∃ A : ℝ, 0 < A ∧ ∃ ε rate : ℝ → ℝ,
      Tendsto ε atTop (𝓝 0) ∧ Tendsto rate atTop (𝓝 0) ∧ ∀ {C₀ : ℕ},
      ∀ᶠ β : ℝ in atTop, ∀ (U : InterfacePerturbation C₀) (sector : U.family.Sector)
        (h₃ : AuxiliarySectorVerticalActive (U.sectorEquiv sector)),
        let S := U.sectorEquiv sector
        let L := ⌈β ^ (1 / 10 : ℝ)⌉₊
        let R := historyRadius β
        ∃ (hL : 2 ≤ L) (hR : 2 ≤ R) (hε : 0 < ε β) (hr : 0 < R / 2),
          let encode := fun P : Finset (U.family.Plaquette (some sector)) =>
            periodicTilePattern S.n S.Θ₁ S.Θ₂
              ((P.subtype (· ∈ interfacePerturbedContactFaces U sector (auxiliaryReference S))).map
                (auxiliaryContactReferenceTile U sector))
          let live := fun t => encode '' {P | auxiliaryLiftFirstEnlargedSplitEnvelope U sector false t β L hL R hR P ≠ 0}
          (∀ t E, E ∈ live t → interfaceHistoryBudget β ≤ (E.card : ℝ) ∧
            IsFatTorusPattern S.n S.Θ₁ S.Θ₂ (E : Set _) ⟨ε β, hε⟩ ⟨R / 2, hr⟩) ∧
          ∀ t (s : ℕ+) (root : QuotientHexVertex (diagonalLattice S.n S.Θ₁ S.Θ₂)),
            let W := {E : Finset (Sym2 (QuotientHexVertex (diagonalLattice S.n S.Θ₁ S.Θ₂))) //
              E ∈ live t ∧ E.card = s ∧ root ∈ TorusPatterns.lozengePatternSupport E}
            Finite W ∧ (Nat.card W : ℝ) ≤ Real.exp ((rate β + A / (S.n : ℝ)) * (s : ℝ)) := by
  obtain ⟨K, hK, hsupport⟩ := auxiliaryLiftFirstFatEnvelope_witnessSupport
  obtain ⟨A, hA, rate, hrate, hcount⟩ := interfacePeriodicSixUnionPatterns_entropy_allPeriods K hK
  refine ⟨A, hA, mixedTorusGeometryError K, rate, mixedTorusGeometryError_tendsto K, hrate, ?_⟩
  intro C₀
  filter_upwards [hsupport (C₀ := C₀), hcount, eventually_gt_atTop (0 : ℝ)] with β hsupport hcount hβ
  intro U sector h₃ S L R
  obtain ⟨hL, hR, hsupport⟩ := hsupport U sector h₃
  have hB := interfaceHistoryBudget_pos hβ
  have hLo : 0 ≤ historyLength β := by unfold historyLength; positivity
  have hδ : 0 ≤ historyThinThreshold β + K * historyLength β / interfaceHistoryBudget β :=
    add_nonneg (Real.rpow_nonneg hβ.le _) (div_nonneg (mul_nonneg hK.le hLo) hB.le)
  have hB₀ : 0 < historyBudget β := by
    unfold historyBudget
    exact_mod_cast Nat.ceil_pos.mpr (Real.sqrt_pos.2 hβ)
  have hδ' : historyThinThreshold β + K * historyLength β / interfaceHistoryBudget β ≤
      historyThinThreshold β + K * historyLength β / historyBudget β := by
    apply add_le_add le_rfl
    exact div_le_div_of_nonneg_left (mul_nonneg hK.le hLo)
      hB₀ (historyBudget_le_interfaceHistoryBudget β)
  have hε : 0 < mixedTorusGeometryError K β := by
    unfold mixedTorusGeometryError
    exact add_pos_of_pos_of_nonneg (div_pos (by norm_num) (by linarith))
      (mul_nonneg (by norm_num) (hδ.trans hδ'))
  refine ⟨hL, hR, hε, by linarith, ?_⟩
  intro encode live
  constructor
  · rintro t E ⟨P, hP, rfl⟩
    obtain ⟨⟨hsize, root, p, hp⟩, hpre⟩ := hsupport t P hP
    obtain ⟨q, hq⟩ := hpre root (hp ▸ p.rooted)
    have hfat := (q.mono hδ' le_rfl).isFatTorus hR (hδ.trans hδ')
    refine ⟨hsize, ?_⟩
    change q.tiles = encode P at hq
    rw [← hq]
    exact hfat
  · intro t size root W
    by_cases hs : interfaceHistoryBudget β ≤ (size : ℝ)
    · let T := periodicSixUnionPatterns S.n S.Θ₁ S.Θ₂ (witnessRadius β)
        (β ^ (-(1 / 10 : ℝ)) + K * witnessLength β / witnessBudget β)
        (witnessKappa K β) size root
      let f (Q : W) : T := by
        refine ⟨Q.val, ?_⟩
        obtain ⟨P, hP, hE⟩ := Q.property.1
        have hroot := Q.property.2.2
        rw [← hE] at hroot
        obtain ⟨p, hp⟩ := (hsupport t P hP).2 root hroot
        have he := (congrArg Finset.card hE).trans Q.property.2.1
        have hex : ∃ q : PeriodicSixUnionPresentation S.n S.Θ₁ S.Θ₂ R
            (historyThinThreshold β + K * historyLength β / historyBudget β)
            (K * R ^ 2 / historyLength β) (encode P).card root, q.tiles = Q.val :=
          ⟨p.mono hδ' le_rfl, hp.trans hE⟩
        rw [he, mixedHistoryBudget_eq β] at hex
        exact hex
      have hinj : Function.Injective f := fun _ _ h =>
        Subtype.ext (congrArg (fun Q : T => Q.val) h)
      obtain ⟨hf, hc⟩ := hcount S.n S.Θ₁ S.Θ₂ size root hs
      letI : Finite T := hf
      exact ⟨Finite.of_injective f hinj, (Nat.cast_le.mpr (Nat.card_le_card_of_injective f hinj)).trans hc⟩
    · letI : IsEmpty W := ⟨fun Q => hs (by
        obtain ⟨P, hP, hE⟩ := Q.property.1
        have h := (hsupport t P hP).1.1
        change interfaceHistoryBudget β ≤ ((encode P).card : ℝ) at h
        rwa [hE, Q.property.2.1] at h)⟩
      have hzero : Nat.card W = 0 := Nat.card_eq_zero.mpr (Or.inl inferInstance)
      exact ⟨inferInstance, by rw [hzero, Nat.cast_zero]; positivity⟩

end
end TiltedIsing.Impl.RG
