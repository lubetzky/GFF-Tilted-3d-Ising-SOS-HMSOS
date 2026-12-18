-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedPeriodInduction
public import TiltedIsing.Impl.RG.SelectedFiniteWindowNativeGroupedSeed
import TiltedIsing.Impl.RG.SelectedFiniteWindowNativeGroupedPeriodStep
import TiltedIsing.Impl.RG.SelectedFiniteWindowFlatBetaCeiling
import TiltedIsing.Impl.Reference.SelectedReceivingVacua
import all TiltedIsing.Impl.Reference.SelectedUVStart
import all TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.RG.SelectedFiniteWindowFirstRatioLinear
import TiltedIsing.Impl.RG.SelectedFiniteWindowSelectedSeedPeriod
import TiltedIsing.Impl.RG.SelectedFiniteWindowFirstRatioRealPeriod
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryRatioCutoff
import all TiltedIsing.Impl.Reference.PositionOrdinarySeedIdentification

/-! # Both physical ratio passages on the same prepared recurrence -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

private theorem zero_of_grouped_ordinary_support {I : Type*} (tag : I → SectorWord 0)
    (hTag : ∀ p, Even (tag p).1 ∧ 0 < (tag p).1)
    (row : ∀ p, VM (tag p).1 0) (v : ∀ q : SectorWord 0, VM q.1 0)
    (hFibre : ∀ q E, MeasurableSet E → HasSum (fun p : tag ⁻¹' {q} =>
      (cast (congrArg (fun y : SectorWord 0 => VM y.1 0) p.property) (row p.val)) E) (v q E))
    (q : SectorWord 0) (hq : ¬ (Even q.1 ∧ 0 < q.1)) :
    v q = 0 := by
  letI : IsEmpty (tag ⁻¹' {q}) := ⟨fun p => hq (p.property ▸ hTag p.val)⟩
  ext E hE
  rw [VectorMeasure.zero_apply]
  exact (hFibre q E hE).unique hasSum_empty

private theorem StagedOrdinaryGroupedPlaneStep.zero_of_unsupported
    {D : AdaptedInfraredCutoffData} {z ζ : ℂ} {j : ℕ} {U : SelectedPlaneWords}
    {a : NativePositionLocalLabel 0 → ℂ} {v : ∀ q : SectorWord 0, VM q.1 0}
    (h : StagedOrdinaryGroupedPlaneStep D z ζ j U a v) (q : SectorWord 0)
    (hq : ¬ (Even q.1 ∧ 0 < q.1)) : v q = 0 := by
  have emptySum {I : Type} {row : I → ℂ} {x : ℂ}
      (hs : HasSum row x) (he : I → False) : x = 0 := by
    letI : IsEmpty I := ⟨he⟩
    exact hs.unique hasSum_empty
  ext E hE
  rw [VectorMeasure.zero_apply]
  unfold StagedOrdinaryGroupedPlaneStep at h
  refine emptySum (h q E hE) fun p => hq ?_
  obtain ⟨b,hb⟩ := p
  have heq : _ = q := hb
  rw [← heq]
  rcases b with ⟨⟨r,p,S⟩, t⟩ | l
  · exact ⟨(finiteWindowGroupedCut p S).degree_even,(finiteWindowGroupedCut p S).degree_pos⟩
  · exact ⟨nativePositionLocalWordLabels.even 0 l,nativePositionLocalWordLabels.positive 0 l⟩

private theorem grouped_plane_mass_le_of_word_envelope
    (κ A : ℝ) (j : ℕ) (M : PlaneInputIndex → ℝ≥0∞) (v : ∀ q : SectorWord 0, VM q.1 0)
    (hZero : ∀ q, ¬ (Even q.1 ∧ 0 < q.1) → v q = 0)
    (hWord : ∀ p : SelectedScalarInputWord,
      (∫⁻ y, referencePlanar_steinerWeight κ (stagedScale j • y)
        ∂(v ⟨p.1.val,p.2,Fin.elim0⟩).variation) ≤ M ⟨p.1.val,0,p.2,Fin.elim0⟩) :
    nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) κ A (stagedScale j) (stagedScale j)
      (fun q => selectedPlaneDirections ∘ q.2.1) v ≤ ∑' p, envelopeActivity A 1 j M p := by
  classical
  let ix (p : SelectedScalarInputWord) : SectorWord 0 := ⟨p.1.val,p.2,Fin.elim0⟩
  let key (p : SelectedScalarInputWord) : PlaneInputIndex := ⟨p.1.val,0,p.2,Fin.elim0⟩
  have hix : Function.Injective ix := by
    rintro ⟨⟨f,hf⟩,β⟩ ⟨⟨f',hf'⟩,β'⟩ h
    have hff : f = f' := congrArg Sigma.fst h
    subst f'
    have hβ : β = β' := congrArg Prod.fst (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    subst β'
    rfl
  have hkey : Function.Injective key := by
    intro p p' h
    apply hix
    exact congrArg (fun q : PlaneInputIndex =>
      (⟨q.1,q.2.2.1,Fin.elim0⟩ : SectorWord 0)) h
  let mass (q : SectorWord 0) :=
    ENNReal.ofReal (A^q.1 * (Real.sqrt (stagedScale j))^q.1 *
      (stagedScale j)^(ordinaryJetOrder (selectedPlaneDirections ∘ q.2.1)+0) / (stagedScale j)^2) *
      ∫⁻ y, referencePlanar_steinerWeight κ (stagedScale j • y) ∂(v q).variation
  have hSupport : Function.support mass ⊆ range ix := by
    rintro ⟨f,β,χ⟩ hq
    have h : Even f ∧ 0 < f := by
      by_contra hn
      apply hq
      simp only [mass,hZero ⟨f,β,χ⟩ hn,VectorMeasure.variation_zero,lintegral_zero_measure,mul_zero]
    exact ⟨⟨⟨f,h⟩,β⟩,by rw [show χ = Fin.elim0 from Subsingleton.elim _ _]⟩
  change (∑' q, mass q) ≤ _
  rw [← tsum_subtype_eq_of_support_subset hSupport, ← (Equiv.ofInjective ix hix).tsum_eq]
  refine (ENNReal.tsum_le_tsum fun p => ?_).trans
    (ENNReal.tsum_comp_le_tsum_of_injective hkey (envelopeActivity A 1 j M))
  change mass (ix p) ≤ envelopeActivity A 1 j M (key p)
  have hp : Even p.1.val ∧ 0 < p.1.val ∧ (0:ℕ) ≤ 2 :=
    ⟨p.1.property.1,p.1.property.2,by decide⟩
  simpa only [mass,ix,key,envelopeActivity,if_pos hp,mul_pow,stagedScale,
    ordinaryJetOrder,Function.comp_apply,Nat.add_zero,pow_zero,mul_one,Nat.factorial_zero,
    Nat.cast_one,div_one] using mul_le_mul' (le_refl _) (hWord p)

/-- The cutoff and period passages on the same ratio, with native
vacuum and ratio guards on a common disc. -/
theorem selectedP267RatioPassages_of_flatBeta_and_nativeVacua
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData)
    (Cflat rFlat dNative : ℝ) (hCflat : 0 ≤ Cflat) (hrFlat : 0 < rFlat) (hdNative : 0 < dNative)
    (hFlat : ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (a : ℂ), ‖a‖ < rFlat →
      ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => a)‖ ≤
        Cflat*‖a‖^2*((2 : ℝ)^(-(1/2 : ℝ)))^j)
    (hNative : ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < dNative →
      let D := packet7C3SelectedChart P i
      (∀ j, ‖nativeStepRatio D g j‖ ≤ 1/201) ∧
      ∀ j, ∀ᶠ L : ℝ in atTop, nativeReceivingVacuum D g L j ≠ 0) :
    ∃ d > 0, ∃ Z, P267RatioCutoffPassage P d Z ∧ P267RatioPeriodPassage P d Z := by
  classical
  obtain ⟨κ₀,Γ,θ,hκ₀,_,hθ,HPeriod⟩ := selectedStagedRatioPeriod_of_groupedNativeKinetic P
  obtain ⟨κ,hκ,hκCap,HR⟩ := selectedStagedCutoffRecurrence_of_flatBeta_withFixedSpatialExponent
    P D₀ κ₀ hκ₀ Cflat rFlat hCflat hrFlat hFlat
  obtain ⟨η,dS,hη,hηκ,hdS,HS⟩ := selectedFiniteWindow_groupedSeed_period_of_cutoffLimits P κ hκ
  obtain ⟨κSeed,hκSeed,HNativeSeed⟩ :=
    selectedFiniteWindow_nativeGroupedSeed_of_cutoffLimits_withFixedSpatialCeiling P
  obtain ⟨κWork,ρmin,ε,dStep,hκWork,_,hκSeedWork,hε,hdStep,HStep⟩ :=
    selectedNativeGroupedPlaneComparison_step_of_planeBudget P η κSeed hη hκSeed
  let δ := min ε (1/(4*(1+θ)))
  have hδ : 0 < δ := lt_min hε (by positivity)
  let floor := max 1 (max ρmin (16*Real.sqrt Γ))
  obtain ⟨dR,A,hdR,_,hFloor,HR⟩ := HR floor δ hδ
  have hA₁ : 1 ≤ A := (le_max_left ..).trans hFloor
  have hA : 16*Real.sqrt Γ ≤ A := (le_max_right ..).trans ((le_max_right ..).trans hFloor)
  have hAmin : ρmin ≤ A := (le_max_left ..).trans ((le_max_right ..).trans hFloor)
  obtain ⟨dU,_,hdU,_,HNativeSeed⟩ := HNativeSeed A hA₁
  obtain ⟨dUV,hdUV,L₀,HUV⟩ := selectedNativeUV_vacuum_eventually_ne_zero P
  obtain ⟨d₁,hd₁,H₁⟩ := selectedFiniteWindow_zAt_one_cutoff_then_realPeriod P
  let widths := Icc (s.val/(4*(1+b*s.val))) (1/2 : ℝ)
  have hWidths : widths ⊆ Ioi 0 := fun _ hx => lt_of_lt_of_le
    (div_pos s.property (mul_pos (by norm_num)
      (add_pos_of_pos_of_nonneg one_pos (mul_nonneg P.hb.le s.property.le)))) hx.1
  obtain ⟨γ,hγ,H₀⟩ := finiteWindow_zAt_zero_cutoff_then_period_on_compact widths isCompact_Icc hWidths
  let dN := min dNative (min dStep dUV)
  have hdN : 0 < dN := lt_min hdNative (lt_min hdStep hdUV)
  let d := min (min (min dR dS) dU) (min (min (γ*s.val^2) d₁) dN)
  let Z (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ) (L : ℝ) : ℂ :=
    if hL : 0 < L then limUnder atTop (fun N : ℕ => zAt ⟨packet7C3SelectedChart P i,L,hL,N⟩ g j) else 0
  refine ⟨d,lt_min (lt_min (lt_min hdR hdS) hdU)
    (lt_min (lt_min (mul_pos hγ (pow_pos s.property _)) hd₁) hdN),Z,?_⟩
  suffices h : ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      (∀ j, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
        Tendsto (fun N : ℕ => zAt ⟨packet7C3SelectedChart P i,L,hL,N⟩ g j) atTop (𝓝 (Z i g j L))) ∧
      ∀ j, Tendsto (Z i g j) atTop (𝓝 (nativeStepRatio (packet7C3SelectedChart P i) (g : ℂ) j)) by
    exact ⟨fun i g hg => (h i g hg).1,fun i g hg => (h i g hg).2⟩
  intro i g hg
  let D := packet7C3SelectedChart P i
  let t := packet7InitialRadius D/2
  let n := nativeStepRatio D (g : ℂ)
  let w (L : ℝ) (hL : 0 < L) (N : ℕ) : Window := ⟨D,L,hL,N⟩
  let word (U : SelectedPlaneWords) (q : SelectedScalarInputWord) := U q.1.val 0 q.2 Fin.elim0
  rcases eq_or_ne g 0 with rfl | hne
  · have hFree (j : ℕ) (L : ℝ) (hL : 0 < L) :
        Tendsto (fun N => zAt (w L hL N) 0 j) atTop (𝓝 0) := by
      simpa only [zAt,localAt,finiteWindow_ordinary_zero_coupling,scalarRatio_zero_potential] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
    have hZFree (j : ℕ) (L : ℝ) : Z i 0 j L = 0 := by
      by_cases hL : 0 < L
      · rw [show Z i 0 j L = limUnder atTop (fun N => zAt (w L hL N) 0 j) from dite_eq_left hL]
        exact (hFree j L hL).limUnder_eq
      · simp only [Z,dite_eq_right hL]
    refine ⟨fun j => .of_forall fun L hL => by rw [hZFree]; exact hFree j L hL,?_⟩
    intro j
    have h : 1 + nativeStepRatio D 0 j = 1 := nativeDivisor_zero_coupling D j
    rw [add_eq_left] at h
    simp only [Complex.ofReal_zero,show packet7C3SelectedChart P i = D from rfl,h]
    exact tendsto_const_nhds.congr fun L => (hZFree j L).symm
  have hgR := hg.trans_le ((min_le_left ..).trans ((min_le_left ..).trans (min_le_left ..)))
  have hgS := hg.trans_le ((min_le_left ..).trans ((min_le_left ..).trans (min_le_right ..)))
  have hgU : ‖(g : ℂ)‖ < dU := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hg.trans_le ((min_le_left ..).trans (min_le_right ..))
  have hgWidth : ‖(g : ℂ)/((packet7C3Parameters D).discriminant : ℂ)‖ < γ := by
    have h := norm_selected_div_discriminant_le P i (g : ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs] at h
    exact h.trans_lt ((div_lt_iff₀ (pow_pos s.property _)).mpr
      (hg.trans_le ((min_le_right ..).trans ((min_le_left ..).trans (min_le_left ..)))))
  obtain ⟨Z₀,hCut₀,hVol₀⟩ := H₀ D (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2 g hgWidth
  obtain ⟨Z₁,hCut₁,hVol₁⟩ := H₁ i g
    (hg.trans_le ((min_le_right ..).trans ((min_le_left ..).trans (min_le_right ..))))
  have hAlign (j : ℕ) (S : ℝ → ℂ)
      (hCut : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
        Tendsto (fun N => zAt (w L hL N) g j) atTop (𝓝 (S L))) :
      S =ᶠ[atTop] Z i g j := by
    filter_upwards [hCut,eventually_gt_atTop (0 : ℝ)] with L hL hpos
    rw [show Z i g j L = limUnder atTop (fun N => zAt (w L hpos N) g j) from dite_eq_left hpos]
    exact (hL hpos).limUnder_eq.symm
  obtain ⟨M,E,v,V,hM,hME,hSeed,hRows,hEdge⟩ := HR i g hgR (abs_pos.mpr hne)
  refine ⟨fun j => (hRows j).mono fun _ h hL => (h hL).1,?_⟩
  obtain ⟨A₀,B₀,hOrders,uNative,vNative,hFibreNative,_,hCompareNative,hReadNative⟩ :=
    HNativeSeed i (g : ℂ) hgU κWork hκWork hκSeedWork
  have hgN : ‖(g : ℂ)‖ < dN := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hg.trans_le ((min_le_right ..).trans (min_le_right ..))
  obtain ⟨hRatios,hVacs⟩ := hNative i (g : ℂ) (hgN.trans_le (min_le_left ..))
  have hNativeGuards (j : ℕ) : ∀ᶠ L : ℝ in atTop,
      (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
        packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian (g : ℂ) L N) ≠ 0) ∧
      ∀ k ≤ j, nativeReceivingVacuum D (g : ℂ) L k ≠ 0 := by
    have hPrefix : ∀ᶠ L : ℝ in atTop, ∀ k : Fin (j+1), nativeReceivingVacuum D (g : ℂ) L k.val ≠ 0 :=
      eventually_all.mpr fun k => hVacs k.val
    filter_upwards [eventually_ge_atTop L₀,hPrefix] with L hL hP
    exact ⟨HUV i (g : ℂ) (hgN.le.trans ((min_le_right ..).trans (min_le_right ..))) L hL,
      fun k hk => hP ⟨k,Nat.lt_succ_of_le hk⟩⟩
  let base := max 1 t⁻¹
  let Side := Ici base
  have hSide : (atTop : Filter Side) = comap (Subtype.val : Side → ℝ) atTop := atTop_Ici_eq base
  have hL : Tendsto (Subtype.val : Side → ℝ) atTop atTop := by rw [hSide]; exact tendsto_comap
  let J (L : ℝ) : Side := ⟨max base L,le_max_left ..⟩
  have hJ : Tendsto J atTop atTop := tendsto_atTop.2 fun B =>
    (eventually_ge_atTop B.val).mono fun _ h => h.trans (le_max_right ..)
  let pos (x : Side) : 0 < x.val := zero_lt_one.trans_le ((le_max_left _ _).trans x.property)
  have hMono (j : ℕ) (q : SelectedScalarInputWord) (μ : VM q.1.val 0) :
      (∫⁻ x, referencePlanar_steinerWeight η (stagedScale j • x) ∂μ.variation) ≤
      ∫⁻ x, referencePlanar_steinerWeight κ (stagedScale j • x) ∂μ.variation := by
    let : Nonempty (Slots q.1.val 0) := ⟨.inl ⟨0,q.1.property.2⟩⟩
    exact lintegral_mono fun x => referencePlanar_steinerWeight_mono_parameter κ η hηκ (stagedScale j • x)
  obtain ⟨seed,hSeedRows,HSeed⟩ := HS i g hgS A₀ B₀ hOrders
  have hSeedFiber : ∀ᶠ x : Side × ℕ in (atTop : Filter Side).curry atTop,
      FiniteWindowCompensatedPlaneSeedFibres (w x.1.val (pos x.1) x.2) g (v x.1.val (pos x.1) x.2 0) := by
    apply eventually_curry_iff.mpr
    exact (hL.eventually hSeed).mono fun L hL => hL (pos L)
  have hSeedCut : ∀ᶠ L : Side in atTop, ∀ q : SelectedScalarInputWord,
      Tendsto (fun N => ∫⁻ y, referencePlanar_steinerWeight η y
        ∂(v L.val (pos L) N 0 ⟨q.1.val,q.2,Fin.elim0⟩ - word (V 0 L.val) q).variation)
          atTop (𝓝 0) := by
    filter_upwards [hL.eventually (hRows 0)] with L hL q
    have hCut := (hL (pos L)).2.2.2.1 q
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [stagedScale,pow_zero,inv_one,one_smul,word,finiteWindowOrdinaryAsPlaneWords] using hCut)
      (fun _ => zero_le) (fun N => ?_)
    simpa only [stagedScale,pow_zero,inv_one,one_smul] using
      hMono 0 q (v L.val (pos L) N 0 ⟨q.1.val,q.2,Fin.elim0⟩ - word (V 0 L.val) q)
  have hSeedVol (q : SelectedScalarInputWord) : Tendsto (fun L : ℝ =>
      ∫⁻ y, referencePlanar_steinerWeight η (stagedScale 0 • y)
        ∂(word (V 0 L) q - word (finiteWindowOrdinaryAsPlaneWords seed) q).variation) atTop (𝓝 0) := by
    have h := HSeed (fun x => v x.1.val (pos x.1) x.2 0) (fun L => V 0 L.val)
      hSeedFiber hSeedCut q
    refine (h.comp hJ).congr' ?_
    filter_upwards [eventually_ge_atTop base] with L hL
    change (∫⁻ y, referencePlanar_steinerWeight η y
      ∂(word (V 0 (J L).val) q - word (finiteWindowOrdinaryAsPlaneWords seed) q).variation) = _
    rw [show (J L).val = L from max_eq_right hL]
    simp only [stagedScale,pow_zero,inv_one,one_smul]
  apply HPeriod i g η A hη (hηκ.trans hκCap) hA (Z i g) V M E seed hM ?_
    (hVol₀.congr' (hAlign 0 Z₀ hCut₀)) (hVol₁.congr' (hAlign 1 Z₁ hCut₁)) hSeedVol ?_ hEdge ?_
  · intro j
    obtain ⟨hAct,hE⟩ := hME j
    refine ⟨hAct.trans_lt ENNReal.ofReal_lt_top,?_,hE⟩
    refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hAct)).trans ?_
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul hθ.le, ← ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2 : ℝ))]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (min_le_right ε (1/(4*(1+θ)))) (by norm_num)) hθ.le).trans ?_
    rw [← mul_assoc θ, mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  · intro j
    filter_upwards [hRows j,eventually_gt_atTop (0 : ℝ)] with L hL hpos
    exact ⟨(hL hpos).2.1,fun q => (hMono j q _).trans ((hL hpos).2.2.1 q),(hL hpos).2.2.2.2⟩
  · intro j hj X hX hStep hMass
    have hSeedEq : seed = vNative := by
      funext q
      ext E hE
      exact (hSeedRows q E hE).unique (hFibreNative q E hE)
    have hSeedCmp : NativeGroupedPlaneComparison D (g : ℂ) κWork A 0 seed := by
      have hTop : Tendsto (Subtype.val : {L : ℝ // 0 < L} → ℝ)
          (comap Subtype.val atTop) atTop := tendsto_comap
      refine ⟨fun L => uNative L.val, ?_, ?_⟩
      · rw [hSeedEq]
        simpa only [stagedScale,pow_zero,inv_one,Function.comp_def] using hCompareNative.comp hTop
      · exact (hTop.eventually hReadNative).mono fun L h => h L.property
    have hZero (k : ℕ) (hk : k ≤ j) (q : SectorWord 0)
        (hq : ¬ (Even q.1 ∧ 0 < q.1)) : X k q = 0 := by
      cases k with
      | zero =>
        rw [hX]
        exact zero_of_grouped_ordinary_support auxiliaryCompensatedSectorWord
          (fun p => by cases p <;> simp [auxiliaryCompensatedSectorWord,auxiliaryCompensatedDegree])
          _ seed hSeedRows q hq
      | succ k =>
        exact (hStep k (by omega)).zero_of_unsupported q hq
    have hAdvance (k : ℕ) (hk : k ≤ j)
        (hCmp : NativeGroupedPlaneComparison D (g : ℂ) κWork A k (X k)) :=
      HStep A hAmin i (g : ℂ) (hgN.trans_le ((min_le_right ..).trans (min_le_left ..)))
        k (X k) (hRatios k) (hRatios (k+1)) (hNativeGuards k)
        (fun q hq => hZero k hk q (by simp [hq]))
        ((grouped_plane_mass_le_of_word_envelope η A k (M k) (X k) (hZero k hk)
          (hMass k hk)).trans ((hME k).1.trans (ENNReal.ofReal_le_ofReal (min_le_left ..)))) hCmp
    have hCmp : ∀ k ≤ j, NativeGroupedPlaneComparison D (g : ℂ) κWork A k (X k) := by
      intro k
      induction k with
      | zero => intro _; rwa [hX]
      | succ k ih =>
        intro hk
        exact (hAdvance k (by omega) (ih (by omega))).2 (X (k+1)) (hStep k (by omega))
    exact (hAdvance j le_rfl (hCmp j le_rfl)).1

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT17Printed

namespace TiltedIsing.Impl.RG.Weak51

open FiniteWindow.TwoRun.PlaneContract Packet7R1

/-- The canonical ShortLag member has both ratio passages on its common
cutoff-free ratio. -/
theorem packet8_selectedShortLagFamily_ratioPassages
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    let hε : 0 < ε := by dsimp [ε]; positivity
    let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    let hSelected (F : Family) (hF : Admissible F) :=
      packet8_shortLagSelected_of_approvedInputs
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted ε hε hsmall
    ∀ (F : Family) (hF : Admissible F) (D₀ : AdaptedInfraredCutoffData),
      let P := (hSelected F hF).choose.hRun.selection.P
      ∃ d > 0, ∃ Z, P267RatioCutoffPassage P d Z ∧ P267RatioPeriodPassage P d Z := by
  intro ε hε hsmall hSelected F hF D₀ P
  let I := (hSelected F hF).choose
  let sel := I.hRun.selection
  have hScale := packet10_selectedShortLagFamily_scale_le_flatBetaCap hBulk hL hksw hPrinted F hF
  obtain ⟨r,C,hr,hC,hFlat⟩ := (packet8SelectedFiniteWindow_flatBeta_of_scaleCeiling
    I.hRun.support hPrinted).choose_spec.2 sel hScale
  have hVacCap := (hSelected F hF).choose_spec.2.2.2.1
  obtain ⟨d,hd,HV⟩ := (selectedNativeReceivingVacua_of_proposition10
    I.hRun.support.val I.hRun.support.property hPrinted).choose_spec.2 sel.P hVacCap
  exact selectedP267RatioPassages_of_flatBeta_and_nativeVacua P D₀ C r d hC hr hd hFlat
    (fun i g hg => by
      have hMem : g ∈ Metric.ball (0 : ℂ) d := by simpa only [Metric.mem_ball,dist_zero_right] using hg
      exact ⟨fun j => (HV i).1 g hMem j,fun j => ((HV i).2 j).mono fun L h => h g hMem⟩)

end TiltedIsing.Impl.RG.Weak51
