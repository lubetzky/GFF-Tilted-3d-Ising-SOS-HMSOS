-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryWordPeriod
public import TiltedIsing.Impl.RG.SelectedFiniteWindowCutoffRecurrence
public import TiltedIsing.Impl.RG.SelectedFiniteWindowSharedRecurrenceChecklist
import TiltedIsing.Impl.RG.SelectedFiniteWindowCutoffWordUniqueness
public import TiltedIsing.Impl.RG.SelectedFiniteWindowSelectedSeedPeriod
import TiltedIsing.Impl.RG.SelectedFiniteWindowNativeGroupedSeed

/-! # Selected cutoff and period limits of the auxiliary words -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- The plane ordinary seed retains its bare UV orders and the two
interpolated kinetic subtractions in their original receiving fibres. -/
@[expose] noncomputable def finiteWindowCompensatedPlaneSeedRead
    (D : AdaptedInfraredCutoffData) (g : ℝ)
    (X : ∀ q : SectorWord 0, VM q.1 0) : Prop :=
  let t := packet7InitialRadius D/2
  let z := nativeStepRatio D (g : ℂ) 0
  let Q := packet7C3Parameters D
  let a : ℂ := (Real.sqrt (t^3*Q.sqrtDisc) : ℂ)⁻¹
  let kin v := (volume.withDensityᵥ (shellInverseFourierInterpolation
    (fun q => a^2 * (t : ℂ)^3 * nativeCenteredKineticSymbol Q 2 0 z v q))).map
      nativeCenteredKineticPositions
  ∃ A B : ∀ f : ℕ, 2 ≤ f → (Fin f → Bool × Bool) → ℕ → VM f 0,
    (∀ f hf β, OrdinaryUVSeedOrderLimits t (packet7InitialRadius_half_pos D) f hf β
      (A f hf β) (B f hf β)) ∧
    let Y := nativeSeedOnAuxiliaryWords (nativeCenteredZeroMeasure z
      ((g : ℂ)/(Q.discriminant : ℂ)) A kin)
    ∀ q F, MeasurableSet F → HasSum (fun p : auxiliaryCompensatedSectorWord ⁻¹' {q} =>
      (cast (congrArg (fun y : SectorWord 0 => VM y.1 0) p.property) (Y p.val)) F) (X q F)

/-- The selected auxiliary period limit forms one signed grouped ordinary
trajectory. Uniqueness on positive words identifies the overlapping prefixes
before the next grouped cut is read. -/
theorem selectedStagedAuxiliaryWordPeriod_withPlaneSteps_of_flatBeta_and_ratioPassages
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData)
    (κmax Cflat rFlat dZ : ℝ) (hκmax : 0 < κmax) (hCflat : 0 ≤ Cflat) (hrFlat : 0 < rFlat) (hdZ : 0 < dZ)
    (hFlat : ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (a : ℂ), ‖a‖ < rFlat →
      ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => a)‖ ≤
        Cflat*‖a‖^2*((2 : ℝ)^(-(1/2 : ℝ)))^j)
    (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ)
    (hCut : P267RatioCutoffPassage P dZ Z) (hPeriod : P267RatioPeriodPassage P dZ Z) :
    ∃ η d : ℝ, 0 < η ∧ η ≤ κmax ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), 0 < |g| → |g| < d →
        let D := packet7C3SelectedChart P i
        let w (L : ℝ) (hL : 0 < L) (N : ℕ) : Window := ⟨D,L,hL,N⟩
        let word (p : SelectedScalarInputWord) : SectorWord 0 := ⟨p.1.val,p.2,Fin.elim0⟩
        let mass (j : ℕ) {f : ℕ} (μ : VM f 0) :=
          ∫⁻ x, referencePlanar_steinerWeight η (stagedScale j • x) ∂μ.variation
        ∃ (v : ∀ L : ℝ, 0 < L → ℕ → ℕ → ∀ q : SectorWord 0, VM q.1 0)
          (V : ℕ → ℝ → SelectedPlaneWords) (Y : ℕ → ∀ q : SectorWord 0, VM q.1 0),
          (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
            FiniteWindowCompensatedPlaneSeedFibres (w L hL N) g (v L hL N 0) ∧
            ∃ κ' ρ A K, StagedOrdinaryGroupedPlaneBudget (w L hL N) g κ' ρ A K (v L hL N)) ∧
          (∀ j, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ q : SelectedScalarInputWord,
            Tendsto (fun N => mass j (v L hL N j (word q) - V j L q.1.val 0 q.2 Fin.elim0)) atTop (𝓝 0)) ∧
          finiteWindowCompensatedPlaneSeedRead D g (Y 0) ∧
          (∀ j,
            let U := finiteWindowOrdinaryAsPlaneWords (Y j)
            let z := nativeStepRatio D (g : ℂ)
            StagedOrdinaryGroupedPlaneStep D (z j) (1+z (j+1)) j U
              (fun l => (∑' p, finiteWindowGroupedPlaneOrdinaryContact D (z j) (1+z (j+1)) j U l p) -
                finiteWindowKineticContacts (z (j+1)) 0 l) (Y (j+1))) ∧
          ∀ j (q : SelectedScalarInputWord),
            Tendsto (fun L => mass j (V j L q.1.val 0 q.2 Fin.elim0 - Y j (word q))) atTop (𝓝 0) := by
  classical
  obtain ⟨κ₀,Γ,θ,hκ₀,_,hθ,HPeriod⟩ := selectedStagedAuxiliaryWordPeriod_of_cutoffSteps P
  obtain ⟨κ,hκ,hκcap,HR⟩ := selectedStagedCutoffRecurrence_of_flatBeta_withFixedSpatialExponent_and_groupedBudget
    P D₀ (min κ₀ κmax) (lt_min hκ₀ hκmax) Cflat rFlat hCflat hrFlat hFlat
  obtain ⟨η,dS,hη,hηκ,hdS,HS⟩ := selectedFiniteWindow_groupedSeed_period_of_cutoffLimits P κ hκ
  obtain ⟨κS,hκS,HUV⟩ := selectedFiniteWindow_nativeGroupedSeed_of_cutoffLimits_withFixedSpatialCeiling P
  let ε := 1/(4*(1+θ))
  obtain ⟨dR,A,hdR,_,hFloor,HR⟩ := HR (max 1 (16*Real.sqrt Γ)) ε (by positivity)
  obtain ⟨dU,_,hdU,_,HUV⟩ := HUV A ((le_max_left ..).trans hFloor)
  let d := min (min dR dS) (min dU dZ)
  refine ⟨η,d,hη,hηκ.trans (hκcap.trans (min_le_right ..)),lt_min (lt_min hdR hdS) (lt_min hdU hdZ),?_⟩
  intro i g hg₀ hg D w word mass
  have hgR := hg.trans_le ((min_le_left ..).trans (min_le_left ..))
  have hgS := hg.trans_le ((min_le_left ..).trans (min_le_right ..))
  have hgZ := hg.trans_le ((min_le_right ..).trans (min_le_right ..))
  have hgU : ‖(g : ℂ)‖ < dU := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hg.trans_le ((min_le_right ..).trans (min_le_left ..))
  obtain ⟨M,E,v,V,hM,hME,hSeed,hRows,hEdge⟩ := HR i g hgR hg₀
  obtain ⟨A₀,B₀,hOrders,_,_,_,_,_,_⟩ := HUV i (g : ℂ) hgU (κS/2) (half_pos hκS) (half_le_self hκS.le)
  obtain ⟨seed,hSeedRead,HSeed⟩ := HS i g hgS A₀ B₀ hOrders
  let z (j : ℕ) (L : ℝ) := if hL : 0 < L then limUnder atTop (fun N => zAt (w L hL N) g j) else 0
  let n := nativeStepRatio D (g : ℂ)
  have hAlign (j : ℕ) : z j =ᶠ[atTop] Z i g j := by
    filter_upwards [hCut i g hgZ j,eventually_gt_atTop (0 : ℝ)] with L hL hpos
    exact by simpa only [z,dite_eq_left hpos] using (hL hpos).limUnder_eq
  have hZ (j : ℕ) : Tendsto (z j) atTop (𝓝 (n j)) := (hPeriod i g hgZ j).congr' (hAlign j).symm
  let s₀ := packet7InitialRadius D/2
  let base := max 1 s₀⁻¹
  let Side := Ici base
  have hSide : (atTop : Filter Side) = comap (Subtype.val : Side → ℝ) atTop := atTop_Ici_eq base
  have hL : Tendsto (Subtype.val : Side → ℝ) atTop atTop := by rw [hSide]; exact tendsto_comap
  let J (L : ℝ) : Side := ⟨max base L,le_max_left ..⟩
  have hJ : Tendsto J atTop atTop := tendsto_atTop.2 fun B =>
    (eventually_ge_atTop B.val).mono fun _ h => h.trans (le_max_right ..)
  let pos (L : Side) : 0 < L.val := zero_lt_one.trans_le ((le_max_left _ _).trans L.property)
  have hMono (j : ℕ) (q : SelectedScalarInputWord) (μ : VM q.1.val 0) :
      mass j μ ≤ ∫⁻ x, referencePlanar_steinerWeight κ (stagedScale j • x) ∂μ.variation := by
    let : Nonempty (Slots q.1.val 0) := ⟨.inl ⟨0,q.1.property.2⟩⟩
    exact lintegral_mono fun x => referencePlanar_steinerWeight_mono_parameter κ η hηκ (stagedScale j • x)
  have hCut' : ∀ j, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ q : SelectedScalarInputWord,
      Tendsto (fun N => mass j (v L hL N j (word q) - V j L q.1.val 0 q.2 Fin.elim0)) atTop (𝓝 0) := by
    intro j
    filter_upwards [hRows j] with L hL hpos q
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ((hL hpos).2.2.2.1 q)
      (fun _ => bot_le) (fun N => hMono j q _)
  have hSeedAux : ∀ᶠ x : Side × ℕ in (atTop : Filter Side).curry atTop,
      FiniteWindowCompensatedPlaneSeedFibres (w x.1.val (pos x.1) x.2) g (v x.1.val (pos x.1) x.2 0) :=
    eventually_curry_iff.mpr ((hL.eventually hSeed).mono fun L hL => (hL (pos L)).mono fun _ h => h.1)
  have hSeedVol (q : SelectedScalarInputWord) : Tendsto
      (fun L : ℝ => mass 0 (V 0 L q.1.val 0 q.2 Fin.elim0 - seed (word q))) atTop (𝓝 0) := by
    have h := HSeed (fun x => v x.1.val (pos x.1) x.2 0) (fun L => V 0 L.val) hSeedAux
      ((hL.eventually (hCut' 0)).mono fun L hL q => by
        simpa only [mass,stagedScale,pow_zero,inv_one,one_smul] using hL (pos L) q) q
    refine (h.comp hJ).congr' ?_
    filter_upwards [eventually_ge_atTop base] with L hL
    change (∫⁻ y, referencePlanar_steinerWeight η y ∂(V 0 (J L).val q.1.val 0 q.2 Fin.elim0 - seed (word q)).variation) = _
    rw [show (J L).val = L from max_eq_right hL]
    simp only [mass,stagedScale,pow_zero,inv_one,one_smul]
  have hPrice (j : ℕ) : (∑' p, envelopeActivity A 1 j (M j) p) < ⊤ ∧
      ENNReal.ofReal θ * (2 * ∑' p, envelopeActivity A 1 j (M j) p) ≤ (2 : ℝ≥0∞)⁻¹ := by
    have hP := (hME j).1
    refine ⟨lt_of_le_of_lt hP ENNReal.ofReal_lt_top,(mul_le_mul' le_rfl (mul_le_mul' le_rfl hP)).trans ?_⟩
    rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul hθ.le,← ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2 : ℝ))]
    apply ENNReal.ofReal_le_ofReal
    dsimp [ε]
    field_simp
    <;> linarith
  have hBounds (j : ℕ) : ∀ᶠ L : ℝ in atTop, ‖z j L‖ ≤ 1/201 ∧
      ∀ q : SelectedScalarInputWord, mass j (V j L q.1.val 0 q.2 Fin.elim0) ≤ M j ⟨q.1.val,0,q.2,Fin.elim0⟩ := by
    filter_upwards [hRows j,eventually_gt_atTop (0 : ℝ)] with L hR hpos
    exact ⟨(hR hpos).2.1,fun q => (hMono j q _).trans ((hR hpos).2.2.1 q)⟩
  have hLimit := HPeriod i η A hη (hηκ.trans (hκcap.trans (min_le_left ..)))
    ((le_max_right ..).trans hFloor) z n V M seed hM hPrice hZ hSeedVol hBounds hEdge
  choose Y hY using hLimit
  let U (j k : ℕ) := finiteWindowOrdinaryAsPlaneWords (Y j k)
  refine ⟨v, V, fun j => Y j j, hSeed, hCut', ?_, ?_, fun j q => (hY j).2.2 j le_rfl q⟩
  · change finiteWindowCompensatedPlaneSeedRead D g (Y 0 0)
    rw [(hY 0).1]
    exact ⟨A₀, B₀, hOrders, hSeedRead⟩
  intro j
  have hSame (q : SelectedScalarInputWord) :
      U (j+1) j q.1.val 0 q.2 Fin.elim0 = U j j q.1.val 0 q.2 Fin.elim0 :=
    preparedOrdinaryWordLimit_eq_of_weightedVariation η η (stagedScale j) hη.le hη.le
      (V j) (U (j+1) j) (U j j) q
      ((hY (j+1)).2.2 j (Nat.le_succ j) q) ((hY j).2.2 j le_rfl q)
  exact StagedOrdinaryGroupedPlaneStep.congr_words D (n j) (n (j+1)) j (U (j+1) j) (U j j)
    hSame (Y (j+1) (j+1)) ((hY (j+1)).2.1 j (Nat.lt_succ_self j))

/-- On the selected nonzero-coupling disc the actual auxiliary signed words
converge through the UV cutoff and then through the period. The same
finite-cutoff words retain the compensated seed and the grouped budget
needed to align them with the physical winding comparison. -/
theorem selectedStagedAuxiliaryWordPeriod_of_flatBeta_and_ratioPassages
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData)
    (κmax Cflat rFlat dZ : ℝ) (hκmax : 0 < κmax) (hCflat : 0 ≤ Cflat) (hrFlat : 0 < rFlat) (hdZ : 0 < dZ)
    (hFlat : ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (a : ℂ), ‖a‖ < rFlat →
      ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => a)‖ ≤
        Cflat*‖a‖^2*((2 : ℝ)^(-(1/2 : ℝ)))^j)
    (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ)
    (hCut : P267RatioCutoffPassage P dZ Z) (hPeriod : P267RatioPeriodPassage P dZ Z) :
    ∃ η d : ℝ, 0 < η ∧ η ≤ κmax ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), 0 < |g| → |g| < d →
        let D := packet7C3SelectedChart P i
        let w (L : ℝ) (hL : 0 < L) (N : ℕ) : Window := ⟨D,L,hL,N⟩
        let word (p : SelectedScalarInputWord) : SectorWord 0 := ⟨p.1.val,p.2,Fin.elim0⟩
        let mass (j : ℕ) {f : ℕ} (μ : VM f 0) :=
          ∫⁻ x, referencePlanar_steinerWeight η (stagedScale j • x) ∂μ.variation
        ∃ (v : ∀ L : ℝ, 0 < L → ℕ → ℕ → ∀ q : SectorWord 0, VM q.1 0)
          (V : ℕ → ℝ → SelectedPlaneWords) (Y : ℕ → ∀ q : SectorWord 0, VM q.1 0),
          (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
            FiniteWindowCompensatedPlaneSeedFibres (w L hL N) g (v L hL N 0) ∧
            ∃ κ' ρ A K, StagedOrdinaryGroupedPlaneBudget (w L hL N) g κ' ρ A K (v L hL N)) ∧
          (∀ j, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ q : SelectedScalarInputWord,
            Tendsto (fun N => mass j (v L hL N j (word q) - V j L q.1.val 0 q.2 Fin.elim0)) atTop (𝓝 0)) ∧
          ∀ j (q : SelectedScalarInputWord),
            Tendsto (fun L => mass j (V j L q.1.val 0 q.2 Fin.elim0 - Y j (word q))) atTop (𝓝 0) := by
  obtain ⟨η, d, hη, hηmax, hd, H⟩ :=
    selectedStagedAuxiliaryWordPeriod_withPlaneSteps_of_flatBeta_and_ratioPassages
      P D₀ κmax Cflat rFlat dZ hκmax hCflat hrFlat hdZ hFlat Z hCut hPeriod
  refine ⟨η, d, hη, hηmax, hd, ?_⟩
  intro i g hg₀ hg D w word mass
  obtain ⟨v, V, Y, hRows, hUV, _, _, hVol⟩ := H i g hg₀ hg
  exact ⟨v, V, Y, hRows, hUV, hVol⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
