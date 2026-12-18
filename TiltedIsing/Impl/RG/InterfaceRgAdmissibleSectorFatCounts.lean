-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorFatSupport
public import TiltedIsing.Impl.Lozenge.GeometryMixedPeriodicEntropy
public import TiltedIsing.Impl.Interface.InterfaceHistoryBudget
import TiltedIsing.Impl.Lozenge.GeometryMixedTorusGeometry
import TiltedIsing.Impl.Lozenge.GeometryPeriodicWrappingArea
import TiltedIsing.Impl.Lozenge.GeometryPeriodicPresentationFatness

/-! # Uniform count for the six-class interface supports -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Filter Topology TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical ENNReal
noncomputable section

/-- The rooted six-class count at the interface scales is uniform over
positive periods. The systole term becomes an inverse side-length
correction (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem interfacePeriodicSixUnionPatterns_entropy_allPeriods (K : ℝ) (hK : 0 < K) :
    ∃ A : ℝ, 0 < A ∧ ∃ rate : ℝ → ℝ, Tendsto rate atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∀ (n a b : ℕ+) (s : ℕ+)
        (root : QuotientHexVertex (diagonalLattice n a b)),
        interfaceHistoryBudget β ≤ (s : ℝ) →
        let W := periodicSixUnionPatterns n a b (witnessRadius β)
          (β ^ (-(1 / 10 : ℝ)) + K * witnessLength β / witnessBudget β)
          (witnessKappa K β) s root
        Finite W ∧ (Nat.card W : ℝ) ≤
          Real.exp ((rate β + A / (n : ℝ)) * (s : ℝ)) := by
  obtain ⟨D, hD, hcount⟩ := mixedPeriodicSixUnions_entropy K hK
  obtain ⟨Ca, hCa, hanimal⟩ := TorusPatterns.rootedPatternCount_torus
  let A := 6 * D + 6 * |Real.log (Ca : ℝ)| + 1
  let rate := fun β => |mixedRootedEntropyRate K D β|
  have hDp : 0 < D := by linarith
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A, hA, rate, by
    simpa only [rate, abs_zero] using (mixedRootedEntropyRate_tendsto K D).abs, ?_⟩
  filter_upwards [hcount] with β hcount
  intro n a b s root hs W
  have hn : (0 : ℝ) < n := by positivity
  have hsys := flatTorusSystole_ge_third n a b
  by_cases hsys₂ : 2 ≤ flatTorusSystole n a b
  · have hs' := (historyBudget_le_interfaceHistoryBudget β).trans hs
    rw [mixedHistoryBudget_eq β] at hs'
    obtain ⟨hf, hc⟩ := hcount n a b s root hsys₂ hs'
    refine ⟨hf, hc.trans ?_⟩
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have ht : 2 * D / flatTorusSystole n a b ≤ A / (n : ℝ) := by
      calc
        _ ≤ 2 * D / ((n : ℝ) / 3) := div_le_div_of_nonneg_left (by positivity) (by positivity) hsys
        _ = 6 * D / (n : ℝ) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (by dsimp [A]; linarith [abs_nonneg (Real.log (Ca : ℝ))]) hn.le
    exact add_le_add (le_abs_self _) ht
  · let target := TorusPatterns.rootedLozengePatterns root (s : ℕ)
    let f (Q : W) : target := by
      refine ⟨Q.val, ?_⟩
      obtain ⟨p, hp⟩ := Q.property
      change Q.val.card = s ∧ _
      rw [← hp]
      exact ⟨p.size_eq, p.matching, p.connected, p.rooted⟩
    have hinj : Function.Injective f := fun _ _ h =>
      Subtype.ext (congrArg (fun Q : target => Q.val) h)
    have hfin : target.Finite := Set.toFinite _
    letI : Finite target := hfin.to_subtype
    refine ⟨Finite.of_injective f hinj, ?_⟩
    have hc : Nat.card target ≤ Ca ^ (s : ℕ) := by
      rw [Nat.card_coe_set_eq]
      exact hanimal _ s root
    have hlog : Real.log (Ca : ℝ) ≤ A / (n : ℝ) := by
      apply (le_div_iff₀ hn).mpr
      have hn₆ : (n : ℝ) ≤ 6 := by linarith
      calc
        _ ≤ |Real.log (Ca : ℝ)| * n := mul_le_mul_of_nonneg_right (le_abs_self _) hn.le
        _ ≤ |Real.log (Ca : ℝ)| * 6 := mul_le_mul_of_nonneg_left hn₆ (abs_nonneg _)
        _ ≤ A := by dsimp [A]; linarith
    have hcast : (0 : ℝ) < Ca := by exact_mod_cast hCa
    calc
      _ ≤ ((Ca ^ (s : ℕ) : ℕ) : ℝ) :=
        Nat.cast_le.mpr ((Nat.card_le_card_of_injective f hinj).trans hc)
      _ = Real.exp (Real.log (Ca : ℝ) * (s : ℝ)) := by
        rw [Nat.cast_pow, mul_comm, Real.exp_nat_mul, Real.exp_log hcast]
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (hlog.trans (le_add_of_nonneg_left (abs_nonneg _))) (by positivity))

/-- The actual rooted supports of the regrouped auxiliary fat envelopes obey
the periodic net count and the fatness estimate at the manuscript scales.
The bounds are uniform in the auxiliary matching and the weight temperature
(Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryGasRegroupedFatEnvelope_geometry_count :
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
          let live := fun t => encode '' {P | auxiliaryGasRegroupedFatEnvelope U sector h₃ β L hL R hR t P ≠ 0}
          (∀ t E, E ∈ live t → interfaceHistoryBudget β ≤ (E.card : ℝ) ∧
            IsFatTorusPattern S.n S.Θ₁ S.Θ₂ (E : Set _) ⟨ε β, hε⟩ ⟨R / 2, hr⟩) ∧
          ∀ t (s : ℕ+) (root : QuotientHexVertex (diagonalLattice S.n S.Θ₁ S.Θ₂)),
            let W := {E : Finset (Sym2 (QuotientHexVertex (diagonalLattice S.n S.Θ₁ S.Θ₂))) //
              E ∈ live t ∧ E.card = s ∧ root ∈ TorusPatterns.lozengePatternSupport E}
            Finite W ∧ (Nat.card W : ℝ) ≤ Real.exp ((rate β + A / (S.n : ℝ)) * (s : ℝ)) := by
  obtain ⟨K, hK, hsupport⟩ := auxiliaryGasRegroupedFatEnvelope_witnessSupport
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
