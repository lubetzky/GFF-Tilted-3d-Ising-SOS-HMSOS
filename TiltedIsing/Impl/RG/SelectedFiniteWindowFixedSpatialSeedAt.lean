-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryRowsAt
public import TiltedIsing.Impl.RG.SelectedFiniteWindowFixedSpatialCompensatedSeed
import TiltedIsing.Impl.RG.SelectedFiniteWindowCalibratedOrdinaryMask
import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinarySeedWordPrice
import TiltedIsing.Impl.RG.ReferencePlanarQuotientSteiner

/-! # One linear word envelope for the untrimmed ordinary seed -/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The grouped seed evaluates each measurable set by summing the signed
compensated rows with the prescribed ordered word. -/
@[expose] noncomputable def FiniteWindowCompensatedSeedFibres
    (w : Window) (g B : ℝ) (hB : 0 < B)
    (u : ∀ q : SectorWord 0, VM q.1 0) : Prop :=
  let T := packet7InitialRadius w.D/2*B
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) hB⟩
  let U := auxiliaryCompensatedMeasure w g T (zAt w g 0)
  ∀ q F, MeasurableSet F → HasSum
    (fun p : auxiliaryCompensatedSectorWord ⁻¹' {q} =>
      (cast (congrArg (fun y : SectorWord 0 => VM y.1 0) p.property) (U p.val)) F) (u q F)

/-- The compensated depth-zero seed supplies the signed receiving read and
one linear word budget at every positive period of the same physical
window. The spatial exponent precedes the degree weight. -/
theorem selectedFiniteWindow_ordinarySeedAt_withSpatialReserveAndFibres
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ > 0, ∀ ρ : ℝ, 1 ≤ ρ → ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      ∃ E : PlaneInputIndex → ℝ≥0∞, (∀ p, E p < ⊤) ∧
        (∑' p, envelopeActivity ρ 1 0 E p) ≤ ENNReal.ofReal (C*|g|) ∧
        ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
          let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
          ‖zAt w g 0‖ ≤ 1/2 ∧
          ∀ (S : ℝ) (hS : 0 < S), ∃ v : ∀ q : SectorWord 0, VM q.1 0,
            let c := packet7InitialRadius w.D
            let Q := nativeReceivingLowModeProjection c S 0
            let X := gmt20NativeShellInput (packet7C3Parameters w.D) c S (zAt w g 0) (ordinary w g 0 S)
            FiniteWindowCompensatedSeedFibres w g S hS v ∧
            (∀ p, WordMassAt w κ 0 S hS v p ≤ E p) ∧
            nativeJetFamilyMassAt (fun q : SectorWord 0 => q.1) (c/2*S) κ ρ 1 1
              (fun q => selectedPlaneDirections ∘ q.2.1) v ≤ ENNReal.ofReal (C*|g|) ∧
            ∀ u, HasSum (fun p : SelectedScalarInputWord => (basis _).coord u (Q
              (finiteWindowTransferWord ⟨w.D,S,hS,w.M⟩ (Prod.fst ∘ p.2)
                (selectedPlaneDirections ∘ p.2) Fin.elim0
                (v ⟨p.1.val,p.2,Fin.elim0⟩)))) ((basis _).coord u (Q X)) := by
  classical
  obtain ⟨κ,hκ,Hseed⟩ := selectedFiniteWindowCalibratedOrdinarySteinerMass_withSpatialReserve P
  refine ⟨κ,hκ,?_⟩
  intro ρ hρ
  obtain ⟨C,d,hC,hd,H⟩ := Hseed ρ hρ
  refine ⟨C,d,hC,hd,?_⟩
  intro i g hg
  obtain ⟨M,hM,hTail⟩ := H i g hg
  let price (q : SectorWord 0) := ∑' p : auxiliaryCompensatedSectorWord ⁻¹' {q}, M p.val
  have hTotal : (∑' q, price q) ≤ ENNReal.ofReal (C*|g|) := by
    rw [ENNReal.tsum_fiberwise M auxiliaryCompensatedSectorWord]
    exact hM
  have hFinite := hTotal.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨E,hE,hActivity,hWord⟩ := finiteWindowOrdinarySeed_wordPrice_of_engineeringPrice
    ρ (zero_lt_one.trans_le hρ) price hFinite
  have hActivity' : (∑' p, envelopeActivity ρ 1 0 E p) ≤ ∑' q, price q := by
    rw [ENNReal.tsum_mul_left] at hActivity
    exact (ENNReal.mul_le_mul_iff_right (show (2 : ℝ≥0∞) ≠ 0 by norm_num)
      (by finiteness)).mp (by simpa only [mul_comm (2 : ℝ≥0∞)] using hActivity)
  refine ⟨E,hE,hActivity'.trans hTotal,?_⟩
  filter_upwards [hTail,eventually_ge_atTop (1 : ℝ)] with L hL' hLarge
  intro hL
  filter_upwards [hL' hL] with M₀ hPrice
  intro w
  refine ⟨hPrice.1,?_⟩
  intro S hS
  let T := packet7InitialRadius w.D/2*S
  have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) hS
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < ((2 : ℝ)^(0 : ℕ))⁻¹ * T) := ⟨by simpa using hT⟩
  let row := auxiliaryCompensatedMeasure w g T (zAt w g 0)
  let weight (f : ℕ) (x : Pos f 0) :=
    if 0 < f then ENNReal.ofReal (ρ^f) * referenceUV_torusSteinerWeight T κ x else 1
  have hWeight (f : ℕ) (x : Pos f 0) : 1 ≤ weight f x := by
    unfold weight
    split_ifs with hf
    · letI : Nonempty (Slots f 0) := ⟨.inl ⟨0,hf⟩⟩
      rw [← one_mul (1 : ℝ≥0∞)]
      exact mul_le_mul' (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (one_le_pow₀ hρ))
        (referenceUV_torusSteinerWeight_one_le _ _ hκ.le _)
    · exact le_rfl
  have hPos (p : AuxiliaryCompensatedWord) : 0 < auxiliaryCompensatedDegree p := by
    cases p <;> simp [auxiliaryCompensatedDegree]
  have hRow (p : AuxiliaryCompensatedWord) :
      (∫⁻ x, weight (auxiliaryCompensatedDegree p) x ∂(row p).variation) ≤ M p := by
    simpa only [weight, if_pos (hPos p), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      using hPrice.2 T p
  obtain ⟨U,hU⟩ := finiteWindowCalibratedOrdinaryWords_of_seedMass row weight hWeight M
    (hM.trans_lt ENNReal.ofReal_lt_top).ne hRow
  let v (q : SectorWord 0) := U q.1 0 q.2.1 q.2.2
  have hGrouped (q : SectorWord 0) :
      ENNReal.ofReal (ρ^q.1) * (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(v q).variation) ≤
        price q := by
    by_cases hq : 0 < q.1
    · simpa only [weight, if_pos hq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, v]
        using (hU q).1
    · haveI : IsEmpty (auxiliaryCompensatedSectorWord ⁻¹' {q}) :=
        ⟨fun p => hq ((congrArg Sigma.fst (show auxiliaryCompensatedSectorWord p.val = q
          from p.property)) ▸ hPos p.val)⟩
      have hZero : v q = 0 := by
        ext A hA
        rw [← ((hU q).2 A hA).tsum_eq, tsum_empty, VectorMeasure.zero_apply]
      simp [hZero]
  refine ⟨v,fun q => (hU q).2,?_,?_,?_⟩
  · exact hWord T κ v (by simpa only [pow_zero, inv_one, one_mul] using hGrouped)
  · rw [nativeJetFamilyMassAt, dite_eq_left (show 0 < (1 : ℝ)*T by simpa using hT)]
    refine (ENNReal.tsum_le_tsum fun q => ?_).trans hTotal
    simpa only [nativeJetMass, Real.sqrt_one, one_pow, mul_one, one_mul, div_one, one_smul]
      using hGrouped q
  · exact finiteWindowCalibratedOrdinaryMask_of_seedMass w hLarge g ⟨S,hS⟩ κ ρ hκ.le hρ U
      ((ENNReal.tsum_le_tsum (hPrice.2 T)).trans_lt (hM.trans_lt ENNReal.ofReal_lt_top))
      (fun q => (hU q).2)

/-- The common linear envelope and masked seed read. -/
theorem selectedFiniteWindow_ordinarySeedAt_withSpatialReserve
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ > 0, ∀ ρ : ℝ, 1 ≤ ρ → ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      ∃ E : PlaneInputIndex → ℝ≥0∞, (∀ p, E p < ⊤) ∧
        (∑' p, envelopeActivity ρ 1 0 E p) ≤ ENNReal.ofReal (C*|g|) ∧
        ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
          let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
          ‖zAt w g 0‖ ≤ 1/2 ∧
          ∀ (S : ℝ) (hS : 0 < S), ∃ v : ∀ q : SectorWord 0, VM q.1 0,
            let c := packet7InitialRadius w.D
            let Q := nativeReceivingLowModeProjection c S 0
            let X := gmt20NativeShellInput (packet7C3Parameters w.D) c S (zAt w g 0) (ordinary w g 0 S)
            (∀ p, WordMassAt w κ 0 S hS v p ≤ E p) ∧
            nativeJetFamilyMassAt (fun q : SectorWord 0 => q.1) (c/2*S) κ ρ 1 1
              (fun q => selectedPlaneDirections ∘ q.2.1) v ≤ ENNReal.ofReal (C*|g|) ∧
            ∀ u, HasSum (fun p : SelectedScalarInputWord => (basis _).coord u (Q
              (finiteWindowTransferWord ⟨w.D,S,hS,w.M⟩ (Prod.fst ∘ p.2)
                (selectedPlaneDirections ∘ p.2) Fin.elim0
                (v ⟨p.1.val,p.2,Fin.elim0⟩)))) ((basis _).coord u (Q X)) := by
  obtain ⟨κ,hκ,H⟩ := selectedFiniteWindow_ordinarySeedAt_withSpatialReserveAndFibres P
  refine ⟨κ,hκ,?_⟩
  intro ρ hρ
  obtain ⟨C,d,hC,hd,H⟩ := H ρ hρ
  refine ⟨C,d,hC,hd,?_⟩
  intro i g hg
  obtain ⟨E,hE,hA,H⟩ := H i g hg
  refine ⟨E,hE,hA,H.mono fun L hL pL => (hL pL).mono ?_⟩
  intro M h
  refine ⟨h.1,?_⟩
  intro S hS
  obtain ⟨v,_,hv⟩ := h.2 S hS
  exact ⟨v,hv⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
