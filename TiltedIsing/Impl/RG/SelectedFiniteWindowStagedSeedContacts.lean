-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedSeedMeshLimits
public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneContactSymmetry
public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneContactForcing
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedWindingInput
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryVacuumLog
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkDegreeSum

/-! # Signed first-shell cancellations on the selected seed fibres -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

private theorem compensatedSeedFibres_wordMass_mono
    (w : Window) (g κ κ' B : ℝ) (hB : 0 < B) (hκ : κ ≤ κ')
    (u : ∀ p : SectorWord 0, VM p.1 0) (hu : FiniteWindowCompensatedSeedFibres w g B hB u)
    (p : PlaneInputIndex) :
    WordMassAt w κ 0 B hB u p ≤ WordMassAt w κ' 0 B hB u p := by
  rcases p with ⟨f,m,β,χ⟩
  cases m with
  | succ m =>
      simp only [WordMassAt, torusReceivingWordMass, finiteWindowOrdinaryAsPlaneWords,
        VectorMeasure.variation_zero, lintegral_zero_measure, le_refl]
  | zero =>
      by_cases hf : f = 0
      · subst f
        let q : SectorWord 0 := ⟨0,β,χ⟩
        have hZero : u q = 0 := by
          apply VectorMeasure.ext
          intro F hF
          have hNo (p : AuxiliaryCompensatedWord) : 0 < (auxiliaryCompensatedSectorWord p).1 := by
            cases p <;> simp [auxiliaryCompensatedSectorWord, auxiliaryCompensatedDegree]
          letI emptyFibre : IsEmpty (auxiliaryCompensatedSectorWord ⁻¹' {q}) := ⟨fun x =>
            (hNo x.val).ne' (congrArg Sigma.fst (show auxiliaryCompensatedSectorWord x.val = q
              from x.property))⟩
          simpa only [tsum_empty, VectorMeasure.zero_apply] using (hu q F hF).tsum_eq.symm
        simp only [WordMassAt, torusReceivingWordMass, finiteWindowOrdinaryAsPlaneWords,
          show u ⟨0,β,χ⟩ = 0 from hZero, VectorMeasure.variation_zero, lintegral_zero_measure, le_refl]
      · let T := packet7InitialRadius w.D/2*B
        letI positivePeriod : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) hB⟩
        letI nonemptySlots : Nonempty (Slots f 0) := ⟨.inl ⟨0,Nat.pos_of_ne_zero hf⟩⟩
        simp only [WordMassAt, torusReceivingWordMass, pow_zero, inv_one, one_mul, one_smul]
        exact lintegral_mono (referenceTorus_torusSteinerWeight_mono T hκ)

/-- The first grouped plane contacts satisfy all signed quadratic
cancellations on the selected compensated seed, before any positive-depth
auxiliary rows are required. -/
theorem selectedStagedSeedContacts_cancellation_of_planeFibres
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData) :
    ∃ κ₀ ρ₀ : ℝ, 0 < κ₀ ∧ 1 ≤ ρ₀ ∧
    ∀ κ κ' ρ A : ℝ, 0 < κ → κ < κ' → κ' ≤ κ₀ → ρ₀ ≤ ρ → 0 ≤ A →
      ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
        ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
          let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
          let z := zAt w g 0
          let z' := zAt w g 1
          let c := packet7InitialRadius w.D
          ∀ (v : ∀ p : SectorWord 0, VM p.1 0),
          let V := finiteWindowOrdinaryAsPlaneWords v
          let read (lab : NativePositionLocalLabel 0) :=
            ∑' p, finiteWindowGroupedPlaneOrdinaryContact w.D z (1+z') 0 V lab p
          let slope (χ : Bool) (a : Fin 2) := read (nativePositionKineticLabel χ a)
          let Aout (lab : NativePositionLocalLabel 0) := read lab - finiteWindowKineticContacts z' 0 lab
          let q₁ := ((packet7C3Parameters w.D).sqrtDisc : ℂ)^2 * Aout (.inr nativePositionLocalQuarticColors)
          ‖z‖ < 1/4 → FiniteWindowCompensatedPlaneSeedFibres w g v →
          (∀ p, p.1 = 0 → v p = 0) →
          nativeJetPlaneFamilyMass (fun p : SectorWord 0 => p.1) κ' ρ 1 1
            (fun p => selectedPlaneDirections ∘ p.2.1) v ≤ ENNReal.ofReal (A*|g|) →
          Tendsto (fun B : ℝ => nativeKineticTestTwo c B (ordinary w g 1 B))
            atTop (𝓝 (∑' p, finiteWindowGroupedKineticPlaneRead w.D z 0 V p)) ∧
          (∀ χ, read (.inl (nativePositionLocalPairColors χ, none)) -
            finiteWindowKineticContacts z' 0 (.inl (nativePositionLocalPairColors χ, none)) = 0) ∧
          slope true 1 - finiteWindowKineticContacts z' 0 (nativePositionKineticLabel true 1) = 0 ∧
          (∀ χ, slope χ 0 = (-Complex.I * (if χ then 1 else -1)) * slope χ 1) ∧
          slope false 1 = -slope true 1 ∧
          Aout = nativePositionPrescribedQuarticContacts w.D q₁ 0 := by
  classical
  obtain ⟨κS,hκS,HS⟩ := selectedFiniteWindow_ordinarySeedAt_withSpatialReserveAndFibres P
  obtain ⟨θ,Γ,κM,hθ,hΓ,hκM,HM⟩ := selectedStagedAuxiliary_quadraticMeshLimits_of_seedFibres P D₀
  obtain ⟨dV,hdV,HV⟩ := selectedFiniteWindowFirstAuxiliaryVacuumLog_summable P
  obtain ⟨κN,hκN,HN⟩ := selected_auxiliaryPlaneCuts_neutral_or_zero_of_weightedWords P
  refine ⟨min κS (min κM κN),max 1 (16*Real.sqrt Γ),lt_min hκS (lt_min hκM hκN),le_max_left ..,?_⟩
  intro κ κ' ρ A hκ hκκ' hκ' hρ hA
  have hκS' := hκκ'.le.trans (hκ'.trans (min_le_left ..))
  obtain ⟨C,dS,hC,hdS,HS⟩ := HS ρ ((le_max_left ..).trans hρ)
  let d₀ : ℝ := (1+4*θ*(C+A))⁻¹
  have hd₀ : 0 < d₀ := by positivity
  refine ⟨min dV (min dS d₀), lt_min hdV (lt_min hdS hd₀),?_⟩
  intro i g hg
  obtain ⟨E,hEF,hE,HS⟩ := HS i g (hg.trans_le ((min_le_right ..).trans (min_le_left ..)))
  filter_upwards [HS, HV i g (hg.trans_le (min_le_left ..)), eventually_ge_atTop (1 : ℝ)]
    with L hSeed hVac hLarge
  intro hL
  filter_upwards [hSeed hL,hVac hL] with M hSeed hVac
  intro w z z' c v V read slope Aout q₁ hz hFibre hZero hMass
  let Side := {S : ℝ // 0 < S}
  let l : Filter Side := comap Subtype.val atTop
  have hSeedRows (S : Side) := hSeed.2 S.val S.property
  choose u hu using hSeedRows
  let U (B : ℝ) := if hB : 0 < B then u ⟨B,hB⟩ else fun _ => 0
  have hRows (S : Side) : U S.val = u S := dif_pos S.property
  let bSeed := ENNReal.ofReal (C*|g|)
  let bPlane := ENNReal.ofReal (A*|g|)
  have ht : bSeed+bPlane < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,ENNReal.ofReal_lt_top⟩
  have hSmall : ENNReal.ofReal θ * (2*(bSeed+bPlane)) ≤ (1/2 : ℝ≥0∞) := by
    have hg₀ := (lt_div_iff₀ (by positivity : 0 < 1+4*θ*(C+A))).mp
      (show |g| < 1/(1+4*θ*(C+A)) from (hg.trans_le ((min_le_right ..).trans (min_le_right ..))).trans_eq
        (one_div _).symm)
    have hReal : θ*(2*(C*|g|+A*|g|)) ≤ 1/2 := by
      nlinarith only [hg₀,abs_nonneg g]
    have h := ENNReal.ofReal_le_ofReal hReal
    rw [ENNReal.ofReal_mul hθ.le, ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_add (by positivity) (by positivity)] at h
    have hHalf : ENNReal.ofReal (1/2 : ℝ) = (1/2 : ℝ≥0∞) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2 : ℝ)), ENNReal.ofReal_ofNat, one_div]
    exact h.trans_eq hHalf
  have hMesh := HM i g κ κ' ρ L hL M bSeed bPlane U v hκ hκκ'
    (hκ'.trans ((min_le_right ..).trans (min_le_left ..))) ((le_max_right ..).trans hρ) hz ht hSmall hFibre hZero hMass
    ⟨E,hEF,hE,.of_forall fun S p => by
      rw [hRows S]
      exact (compensatedSeedFibres_wordMass_mono w g κ κS S.val S.property hκS' _ (hu S).1 p).trans
        ((hu S).2.1 p)⟩
    (.of_forall fun S => by
      rw [hRows S]
      exact ⟨(hu S).1,(hu S).2.2.2⟩) hVac
  have hMeshK := hMesh 1 (some 1)
  have hCanonical := finiteWindowStagedCanonicalContact_sub_kinetic_eq_of_meshLimit w g 0 V hMeshK
  obtain ⟨hBare,hRot,hReflect⟩ :=
    finiteWindowAuxiliaryPlaneContact_symmetries_of_quadraticMeshLimits w hLarge g 0 V
      (fun χ axis => by
        cases χ
        · simpa only [Bool.false_eq_true, ite_false, show decide ((-1 : ℤˣ) = 1) = false by decide]
            using hMesh (-1) axis
        · simpa only [ite_true, decide_true] using hMesh 1 axis)
  have hLimit := finiteWindowStagedKineticLimit_of_canonicalMeshLimit w g 0 V hMeshK
  have hρpos : 0 < ρ := zero_lt_one.trans_le ((le_max_left ..).trans hρ)
  obtain ⟨hWord,_⟩ := ordinaryPlaneWordMass_activity_le κ' ρ hρpos 0 v bPlane ENNReal.ofReal_lt_top
    (by simpa only [stagedScale, pow_zero, inv_one] using hMass)
  have hNeutral := HN i g L hL M 0 κ' (hκ.le.trans hκκ'.le)
    (hκ'.trans ((min_le_right ..).trans (min_le_right ..))) V hz.le
    (fun p => finiteWindowCompensatedPlaneSeedFibres_neutral w g v hFibre ⟨p.1.val,p.2,Fin.elim0⟩)
    (fun p => hWord ⟨p.1.val,0,p.2,Fin.elim0⟩)
  exact ⟨hLimit,hBare,hCanonical,hRot,hReflect,
    finiteWindowStagedPlaneContacts_eq_quartic_of_cancellation w g 0 V q₁ hNeutral
      hBare hCanonical hRot hReflect rfl⟩

/-- The first signed auxiliary quartic converges on the actual compensated
seed fibres with their common seed price. -/
theorem selectedStagedFirstAuxiliaryQuartic_of_planeSeedFibres
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData) :
    ∃ κ₀ ρ₀ : ℝ, 0 < κ₀ ∧ 1 ≤ ρ₀ ∧
    ∀ κ κ' ρ A : ℝ, 0 < κ → κ < κ' → κ' ≤ κ₀ → ρ₀ ≤ ρ → 0 ≤ A →
      ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
        ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
          let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
          ∀ (v : ∀ p : SectorWord 0, VM p.1 0), ‖zAt w g 0‖ < 1/4 →
          FiniteWindowCompensatedPlaneSeedFibres w g v →
          (∀ p, p.1 = 0 → v p = 0) →
          nativeJetPlaneFamilyMass (fun p : SectorWord 0 => p.1) κ' ρ 1 1
            (fun p => selectedPlaneDirections ∘ p.2.1) v ≤ ENNReal.ofReal (A*|g|) →
          ∃ q : ℂ, Tendsto (fun B : ℝ => (finiteLocalValues (packet7InitialRadius w.D)
            B (ordinary w g 1 B)).quartic) atTop (𝓝 q) := by
  classical
  obtain ⟨κS,hκS,HS⟩ := selectedFiniteWindow_ordinarySeedAt_withSpatialReserveAndFibres P
  obtain ⟨θ,Γ,κM,hθ,hΓ,hκM,HM⟩ := selectedStagedAuxiliary_localMeshLimits_of_seedFibres P D₀
  obtain ⟨dV,hdV,HV⟩ := selectedFiniteWindowFirstAuxiliaryVacuumLog_summable P
  refine ⟨min κS κM,max 1 (16*Real.sqrt Γ),lt_min hκS hκM,le_max_left ..,?_⟩
  intro κ κ' ρ A hκ hκκ' hκ' hρ hA
  have hκS' := hκκ'.le.trans (hκ'.trans (min_le_left ..))
  obtain ⟨C,dS,hC,hdS,HS⟩ := HS ρ ((le_max_left ..).trans hρ)
  let d₀ : ℝ := (1+4*θ*(C+A))⁻¹
  have hd₀ : 0 < d₀ := by positivity
  refine ⟨min dV (min dS d₀), lt_min hdV (lt_min hdS hd₀),?_⟩
  intro i g hg
  obtain ⟨E,hEF,hE,HS⟩ := HS i g (hg.trans_le ((min_le_right ..).trans (min_le_left ..)))
  filter_upwards [HS, HV i g (hg.trans_le (min_le_left ..))] with L hSeed hVac
  intro hL
  filter_upwards [hSeed hL,hVac hL] with M hSeed hVac
  intro w v hz hFibre hZero hMass
  let Side := {S : ℝ // 0 < S}
  let l : Filter Side := comap Subtype.val atTop
  have hSeedRows (S : Side) := hSeed.2 S.val S.property
  choose u hu using hSeedRows
  let U (B : ℝ) := if hB : 0 < B then u ⟨B,hB⟩ else fun _ => 0
  have hRows (S : Side) : U S.val = u S := dif_pos S.property
  let bSeed := ENNReal.ofReal (C*|g|)
  let bPlane := ENNReal.ofReal (A*|g|)
  have ht : bSeed+bPlane < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,ENNReal.ofReal_lt_top⟩
  have hSmall : ENNReal.ofReal θ * (2*(bSeed+bPlane)) ≤ (1/2 : ℝ≥0∞) := by
    have hg₀ := (lt_div_iff₀ (by positivity : 0 < 1+4*θ*(C+A))).mp
      (show |g| < 1/(1+4*θ*(C+A)) from (hg.trans_le ((min_le_right ..).trans (min_le_right ..))).trans_eq
        (one_div _).symm)
    have hReal : θ*(2*(C*|g|+A*|g|)) ≤ 1/2 := by
      nlinarith only [hg₀,abs_nonneg g]
    have h := ENNReal.ofReal_le_ofReal hReal
    rw [ENNReal.ofReal_mul hθ.le, ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_add (by positivity) (by positivity)] at h
    have hHalf : ENNReal.ofReal (1/2 : ℝ) = (1/2 : ℝ≥0∞) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2 : ℝ)), ENNReal.ofReal_ofNat, one_div]
    exact h.trans_eq hHalf
  have hQuartic := (HM i g κ κ' ρ L hL M bSeed bPlane U v hκ hκκ'
    (hκ'.trans (min_le_right ..)) ((le_max_right ..).trans hρ) hz ht hSmall hFibre hZero hMass
    ⟨E,hEF,hE,.of_forall fun S p => by
      rw [hRows S]
      exact (compensatedSeedFibres_wordMass_mono w g κ κS S.val S.property hκS' _ (hu S).1 p).trans
        ((hu S).2.1 p)⟩
    (.of_forall fun S => by
      rw [hRows S]
      exact ⟨(hu S).1,(hu S).2.2.2⟩) hVac).2
  let q := ((packet7C3Parameters w.D).sqrtDisc : ℂ)^2 * ∑' p,
    finiteWindowGroupedPlaneOrdinaryContact w.D (zAt w g 0) 1 0 (finiteWindowOrdinaryAsPlaneWords v)
      (.inr nativePositionLocalQuarticColors) p
  have hLimit : Tendsto (fun S : Side => (finiteLocalValues (packet7InitialRadius w.D)
      S.val (ordinary w g 1 S.val)).quartic) l (𝓝 q) := hQuartic
  exact ⟨q, (tendsto_dite_pos_of_subtype hLimit).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hB => dite_eq_left hB)⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
