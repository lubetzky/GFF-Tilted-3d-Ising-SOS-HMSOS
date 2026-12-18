-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryPreparedInduction
public import TiltedIsing.Impl.RG.SelectedFiniteWindowFirstRowsBothPeriods
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliarySeedSpatialPassages
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryGroupedSeedLimit
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedWindingInput

/-! # Depth-one entry for the stopped auxiliary induction -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

private theorem seedMovingWords_of_massLimit
    (w : Window) (κ κ' ρ large : ℝ) (hκ : 0 ≤ κ) (hκ' : κ ≤ κ')
    (hρ : 0 < ρ) (hLarge : ρ ≤ large)
    (u : ℝ → ∀ q : SectorWord 0, VM q.1 0) (v : ∀ q : SectorWord 0, VM q.1 0)
    (E : PlaneInputIndex → ℝ≥0∞) (hEF : ∀ p, E p < ⊤) (bSeed bPlane : ℝ≥0∞) (hbPlane : bPlane < ⊤) :
    let Side := {B : ℝ // 0 < B}
    let l : Filter Side := comap Subtype.val atTop
    let mass (B : Side) := WordMassAt w κ 0 B.val B.property
    (∑' p, envelopeActivity large 1 0 E p) ≤ bSeed →
    (∀ᶠ B in l, ∀ p, mass B (u B.val) p ≤ E p) →
    (∀ q, q.1 = 0 → v q = 0) →
    nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) κ' ρ 1 1
      (fun q => selectedPlaneDirections ∘ q.2.1) v ≤ bPlane →
    Tendsto (fun B : Side =>
      let T := packet7InitialRadius w.D/2*B.val
      letI : Fact (0 < (1 : ℝ)*T) := ⟨by
        simpa using mul_pos (packet7InitialRadius_half_pos w.D) B.property⟩
      nativeJetFamilyMass (fun q : SectorWord 0 => q.1) T κ ρ 1 1
        (fun q => selectedPlaneDirections ∘ q.2.1) (u B.val-v)) l (𝓝 0) →
    ∃ F : PlaneInputIndex → ℝ≥0∞, (∀ p, F p < ⊤) ∧
      (∑' p, envelopeActivity ρ 1 0 F p) ≤ bSeed+bPlane ∧
      (∀ᶠ B in l, ∀ p, mass B (u B.val) p ≤ F p ∧ mass B v p ≤ F p) ∧
      ∀ p, Tendsto (fun B => mass B (u B.val-v) p) l (𝓝 0) := by
  intro Side l mass hE hU hZero hV hDiff
  let M := ordinaryPlaneWordMass κ' 0 v
  obtain ⟨hM,hPrice⟩ := ordinaryPlaneWordMass_activity_le κ' ρ hρ 0 v bPlane hbPlane
    (by simpa [stagedScale] using hV)
  have hBound (B : Side) (p : PlaneInputIndex) : mass B v p ≤ M p := by
    rcases p with ⟨f,m,β,χ⟩
    cases m with
    | succ m =>
      simp only [mass, M, ordinaryPlaneWordMass, WordMassAt, torusReceivingWordMass,
        finiteWindowOrdinaryAsPlaneWords, VectorMeasure.variation_zero, lintegral_zero_measure, le_refl]
    | zero =>
      by_cases hf : f = 0
      · simp only [mass, M, ordinaryPlaneWordMass, WordMassAt, torusReceivingWordMass,
          finiteWindowOrdinaryAsPlaneWords, hZero ⟨f,β,χ⟩ hf, VectorMeasure.variation_zero,
          lintegral_zero_measure, le_refl]
      · let T := packet7InitialRadius w.D/2*B.val
        let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) B.property⟩
        let : Nonempty (Slots f 0) := ⟨.inl ⟨0,Nat.pos_of_ne_zero hf⟩⟩
        simp only [mass,M,ordinaryPlaneWordMass, WordMassAt,torusReceivingWordMass,
          stagedScale, pow_zero, inv_one, one_mul, one_smul, finiteWindowOrdinaryAsPlaneWords]
        exact lintegral_mono fun x => (referencePlanar_torusSteinerWeight_le_planar T κ hκ x).trans
          (referencePlanar_steinerWeight_mono_parameter κ' κ hκ' x)
  refine ⟨E+M,fun p => ENNReal.add_lt_top.mpr ⟨hEF p,hM p⟩,?_,hU.mono (fun B hB p => ⟨(hB p).trans le_self_add,(hBound B p).trans le_add_self⟩),?_⟩
  · have hF (p : PlaneInputIndex) : envelopeActivity ρ 1 0 (E+M) p ≤
        envelopeActivity large 1 0 E p + envelopeActivity ρ 1 0 M p := by
      rcases p with ⟨f,m,β,χ⟩
      by_cases h : Even f ∧ 0 < f ∧ m ≤ 2
      · simp only [envelopeActivity, if_pos h, pow_zero, inv_one, Real.sqrt_one, mul_one,
          one_pow, div_one, Pi.add_apply, mul_add]
        gcongr
      · simp [envelopeActivity,h]
    exact (ENNReal.tsum_le_tsum hF).trans (by rw [ENNReal.tsum_add]; exact add_le_add hE hPrice)
  · rintro ⟨f,m,β,χ⟩
    cases m with
    | succ m =>
      simpa only [mass,WordMassAt,torusReceivingWordMass,finiteWindowOrdinaryAsPlaneWords,
        VectorMeasure.variation_zero,lintegral_zero_measure] using
        (tendsto_const_nhds : Tendsto (fun _ : Side => (0 : ℝ≥0∞)) l (𝓝 0))
    | zero =>
      let q : SectorWord 0 := ⟨f,β,χ⟩
      let c := ENNReal.ofReal (ρ^f)
      have hc : 0 < c := ENNReal.ofReal_pos.mpr (by positivity)
      have h := ENNReal.Tendsto.const_mul (a := c⁻¹) hDiff (Or.inr (ENNReal.inv_ne_top.mpr hc.ne'))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [mul_zero] using h) (fun _ => zero_le) fun B => ?_
      let T := packet7InitialRadius w.D/2*B.val
      let : Fact (0 < (1 : ℝ)*T) := ⟨by simpa using mul_pos (packet7InitialRadius_half_pos w.D) B.property⟩
      have hTerm := mul_le_mul' (le_refl c⁻¹) (ENNReal.le_tsum
        (f := fun p : SectorWord 0 => nativeJetMass T κ ρ 1 1
          (selectedPlaneDirections ∘ p.2.1) ((u B.val-v) p)) q)
      simp only [nativeJetMass, Real.sqrt_one, one_pow, mul_one, one_mul, div_one, one_smul] at hTerm
      change c⁻¹ * (c * _) ≤ _ at hTerm
      rw [← mul_assoc, ENNReal.inv_mul_cancel hc.ne' ENNReal.ofReal_ne_top, one_mul] at hTerm
      simpa only [mass,WordMassAt,torusReceivingWordMass,finiteWindowOrdinaryAsPlaneWords,
        pow_zero,inv_one,one_mul,one_smul,nativeJetFamilyMass,nativeJetMass,Real.sqrt_one,one_pow,
        mul_one,div_one] using hTerm

/-- Signed grouping of the lifted compensated seed at the fixed physical window. -/
@[expose] noncomputable def FiniteWindowCompensatedPlaneSeedFibres
    (w : Window) (g : ℝ) (v : ∀ q : SectorWord 0, VM q.1 0) : Prop :=
  let X (k n : ℕ) (β : Fin (2*(k+1)) → Bool × Bool) :=
    (lift w (n+1) Fin.elim0 β (.inl ⟨0,by omega⟩)).plane.map
      (fun x => (packet7InitialRadius w.D/2) • x)
  let U := auxiliaryCompensatedPlaneSeed w.D g (zAt w g 0) X
  ∀ q F, MeasurableSet F → HasSum
    (fun p : auxiliaryCompensatedSectorWord ⁻¹' {q} =>
      (cast (congrArg (fun y : SectorWord 0 => VM y.1 0) p.property) (U p.val)) F) (v q F)

/-- The actual signed auxiliary seed and its first preparation enter the
reserved stopped state. The first grouped plane step uses the same fixed
window ratios, and the auxiliary period tends to infinity on those rows. -/
theorem selectedAuxiliaryPrepared_first_of_groupedPlaneStep
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData)
    (ηmax : ℝ) (hηmax : 0 < ηmax) :
    ∃ Γ κ₀ η ρmin : ℝ, ∃ θ : ℝ≥0∞,
      1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < η ∧ η ≤ ηmax ∧ 0 < ρmin ∧ θ < ⊤ ∧
      ∀ κ ρ ρplus : ℝ, 0 < κ → κ ≤ κ₀ → 16*Real.sqrt Γ ≤ ρ →
        ρmin ≤ ρplus → 2*(Fintype.card SelectedPlaneLeg : ℝ)*ρ ≤ ρplus → ρ ≤ ρplus →
        ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
          ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), 0 < |g| → |g| < d →
            ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
              let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
              let z := zAt w g 0
              let z' := zAt w g 1
              let ζ := 1+z'
              ∀ (cap bPlane : ℝ≥0∞) (v v' : ∀ q : SectorWord 0, VM q.1 0),
                let t := 2*(cap+cap)+bPlane
                let mass (κ' : ℝ) (j : ℕ) (U : ∀ q : SectorWord 0, VM q.1 0) :=
                  nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) κ' ρ
                    (stagedScale j) (stagedScale j) (fun q => selectedPlaneDirections ∘ q.2.1) U
                let V := finiteWindowOrdinaryAsPlaneWords v
                let atom (p : NativePositionLocalLabel 0) :=
                  (∑' k, finiteWindowGroupedPlaneOrdinaryContact w.D z ζ 0 V p k) -
                    finiteWindowKineticContacts z' 0 p
                ENNReal.ofReal (C*|g|) ≤ cap → cap < ⊤ → bPlane < ⊤ →
                θ*(6*t) ≤ (2 : ℝ≥0∞)⁻¹ → ‖z‖ < 1/4 → ζ ≠ 0 → ‖ζ⁻¹‖ ≤ 201/200 →
                FiniteWindowCompensatedPlaneSeedFibres w g v →
                (∀ q, q.1 = 0 → v q = 0) → mass (κ+η) 0 v ≤ bPlane →
                StagedOrdinaryGroupedPlaneStep w.D z ζ 0 V atom v' →
                (∀ q, q.1 = 0 → v' q = 0) → mass κ 1 v' ≤ bPlane →
                ∃ u u' : ℝ → ∀ q : SectorWord 0, VM q.1 0,
                  StagedOrdinaryAuxiliaryState w g κ ρ ρplus 1 t u' v' ∧
                  ∀ᶠ B : ℝ in atTop, ∃ hB : 0 < B, FiniteWindowCompensatedSeedFibres w g B hB (u B) ∧
                    RowsAt w g κ ρplus 1 B hB cap cap (u' B) ∧
                    StagedOrdinaryAuxiliaryStep w g B hB 0 (u B) (u' B) ∧
                    scalarPart (step w B 0 z (ordinary w g 0 B)) ≠ 0 ∧
                    scalarPart (ordinary w g 1 B) = 0 := by
  classical
  obtain ⟨Γ,κa,η,θ,hΓ,hκa,hη,hηmax',hθ,Hpretrim⟩ :=
    finiteWindowAuxiliaryPretrim_tendsto_and_planeMass_of_movingWords P ηmax hηmax
  obtain ⟨κb,hκb,ρmin,hρmin,Hfirst⟩ :=
    selectedFiniteWindowOrdinaryRowsAt_one_bothPeriods_withFibres_le_linear P
  obtain ⟨κs,hκs,Hseed⟩ := finiteWindowAuxiliaryGroupedSeed_tendsto_of_signedFibres D₀
  refine ⟨Γ,min κa (min κb κs),η,ρmin,θ,hΓ,lt_min hκa (lt_min hκb hκs),hη,hηmax',
    hρmin,hθ,?_⟩
  intro κ ρ ρplus hκ hκcap hρ hρplus hReserve hWeight
  have hρpos : 0 < ρ :=
    (mul_pos (by norm_num : (0 : ℝ) < 16) (Real.sqrt_pos.mpr (zero_lt_one.trans_le hΓ))).trans_le hρ
  have hρplusPos : 0 < ρplus := hρmin.trans_le hρplus
  obtain ⟨C,d,hC,hd,Hfirst⟩ := Hfirst κ ⟨hκ,hκcap.trans ((min_le_right ..).trans (min_le_left ..))⟩
    ρplus hρplus
  refine ⟨C,d,hC,hd,?_⟩
  intro i g hg hg'
  filter_upwards [Hfirst i g hg',eventually_ge_atTop (1 : ℝ)] with L hLtail hLarge
  intro hL
  filter_upwards [hLtail hL] with M hFirst
  intro w z z' ζ cap bPlane v v' t mass V atom hCap hCapFin hbPlane hSmall hz hζ hDiv
    hSeedPlane hZero hMass hStep hZero' hMass'
  obtain ⟨E,hEFin,hE,hFirst⟩ := hFirst
  let Table := ∀ q : SectorWord 0, VM q.1 0
  let good (B : ℝ) (hB : 0 < B) (u u' : Table) :=
    FiniteWindowCompensatedSeedFibres w g B hB u ∧
    (∀ p, WordMassAt w κ 0 B hB u p ≤ E p) ∧ RowsAt w g κ ρplus 1 B hB cap cap u' ∧
    StagedOrdinaryAuxiliaryStep w g B hB 0 u u' ∧
    scalarPart (step w B 0 z (ordinary w g 0 B)) ≠ 0 ∧ scalarPart (ordinary w g 1 B) = 0
  have hExists : ∀ᶠ B : ℝ in atTop, ∃ uv : Table × Table, ∃ hB : 0 < B, good B hB uv.1 uv.2 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with B hB
    have hPos : 0 < B := zero_lt_one.trans_le hB
    obtain ⟨⟨u,u',hSeed,hPrice,hRows,hFibre⟩,hVac,hScalar⟩ := hFirst B hPos hB
    have hRows' := rowsAt_mono_of_degree_and_caps w g κ ρplus ρplus B hPos 1
      hρplusPos.le le_rfl hCap hCap u' hRows
    exact ⟨⟨u,u'⟩,hPos,hSeed,hPrice,hRows',hFibre,hVac,hScalar⟩
  let uv (B : ℝ) : Table × Table :=
    if h : ∃ uv : Table × Table, ∃ hB : 0 < B, good B hB uv.1 uv.2 then h.choose else (0,0)
  let u (B : ℝ) := (uv B).1
  let u' (B : ℝ) := (uv B).2
  have hTail : ∀ᶠ B : ℝ in atTop, ∃ hB : 0 < B, good B hB (u B) (u' B) :=
    hExists.mono fun B h => by simpa only [u,u',uv,dite_eq_left h] using h.choose_spec
  let Side := {B : ℝ // 0 < B}
  let l : Filter Side := comap Subtype.val atTop
  have hOnSide : ∀ᶠ B : Side in l, good B.val B.property (u B.val) (u' B.val) :=
    (hTail.comap Subtype.val).mono fun B ⟨_,h⟩ => h
  have hDiff := Hseed w rfl g κ ρ hκ.le
    (hκcap.trans ((min_le_right ..).trans (min_le_right ..))) hρpos u v
    (hOnSide.mono fun _ h => h.1) hSeedPlane
  have hκ' : κ < κ+η := by linarith
  obtain ⟨F,_,hF,hDom,hConv⟩ := seedMovingWords_of_massLimit w κ (κ+η) ρ (2*ρplus)
    hκ.le hκ'.le hρpos (by linarith) u v E hEFin cap bPlane hbPlane (hE.trans hCap)
    (hOnSide.mono fun _ h => h.2.1) hZero (by simpa only [mass,stagedScale,pow_zero,inv_one] using hMass) hDiff
  have hCapLe : cap+bPlane ≤ t := by
    dsimp only [t]
    rw [two_mul]
    exact add_le_add (le_self_add.trans le_self_add) le_rfl
  have ht : t < ⊤ := by dsimp only [t]; finiteness
  have ht₀ : t ≠ 0 := by
    have hpos := (ENNReal.ofReal_pos.mpr (mul_pos hC hg)).trans_le (hCap.trans (le_self_add.trans hCapLe))
    exact hpos.ne'
  obtain ⟨hPretrim,hPretrimPlane⟩ := Hpretrim i g κ ρ L hL M 0 hκ.le
    (hκcap.trans (min_le_left ..)) hρ hz hζ hDiv t u v ht₀ ht hSmall
    ⟨F,hF.trans hCapLe,hDom,hConv⟩ (hMass.trans (le_add_self.trans hCapLe))
  refine ⟨u,u',?_,hTail.mono fun _ ⟨hB,hSeed,_,hRows,hFibre,hVac,hScalar⟩ =>
    ⟨hB,hSeed,hRows,hFibre,hVac,hScalar⟩⟩
  exact StagedOrdinaryAuxiliaryState.succ_of_groupedPretrim w g κ (κ+η) ρ ρplus
    hκ hκ' hρpos hReserve 0 cap cap bPlane hCapFin hCapFin hbPlane u u' v v'
    hζ hPretrim hPretrimPlane
    (hTail.mono fun _ ⟨hB,_,_,hRows,hFibre,_,_⟩ => ⟨hB,hRows,hFibre⟩) hStep hZero' hMass'

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
