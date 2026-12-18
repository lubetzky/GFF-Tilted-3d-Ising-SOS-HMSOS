-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowJointPhysicalSuccessor
import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedRawPrice
public import TiltedIsing.Impl.RG.SelectedFiniteWindowMixedPreparedIterated

/-! # The priced marked successor tables from the incoming prepared words -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1
open MarkedSuccessor

private theorem wordFinite_of_torusMass {f m : ℕ} (T R κ : ℝ) [Fact (0 < R*T)]
    (hκ : 0 ≤ κ) (hf : 0 < f) (μ : VM f m)
    (h : (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂μ.variation) < ⊤) :
    IsFiniteMeasure μ.variation := by
  letI : Nonempty (Slots f m) := ⟨.inl ⟨0,hf⟩⟩
  refine ⟨?_⟩
  rw [← lintegral_one]
  exact (lintegral_mono (fun x => referenceUV_torusSteinerWeight_one_le (R*T) κ hκ (R • x))).trans_lt h

private theorem allocationDegree_le_sources {m k : ℕ} (alloc : Fin m → Fin k) (i : Fin k) :
    finiteWindowAllocationDegree alloc i ≤ m := by
  simpa only [Fintype.card_fin] using
    Fintype.card_le_of_injective (Subtype.val : {l : Fin m // alloc l = i} → Fin m) Subtype.val_injective

private theorem mixedCutToAllocation_injective :
    Function.Injective (fun p : Σ r : ℕ, FiniteWindowMixedCutIndex r =>
      (⟨p.1, ![p.2.1.2,p.2.1.1], p.2.2⟩ :
        Σ r : ℕ, (Fin 2 → Fin (r+1)) × FiniteWindowGroupedCutIndex r)) := by
  rintro ⟨r,⟨i,l⟩,p⟩ ⟨r',⟨i',l'⟩,p'⟩ h
  have hr : r = r' := congrArg Sigma.fst h
  subst r'
  change (⟨r, ![l,i], p⟩ : Σ r, (Fin 2 → Fin (r+1)) × FiniteWindowGroupedCutIndex r) =
    ⟨r, ![l',i'], p'⟩ at h
  have hpair := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have halloc := congrArg Prod.fst hpair
  have hl : l = l' := congrFun halloc (0 : Fin 2)
  have hi : i = i' := congrFun halloc (1 : Fin 2)
  have hp : p = p' := congrArg Prod.snd hpair
  subst i'
  subst l'
  subst p'
  rfl

/-- Setwise read of the one-mark plane successor, including the signed
restored contact in its outgoing receiving fibre. -/
@[expose] noncomputable def finiteWindowUnarySuccessorPlaneSigned
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (Y : SelectedPlaneWords)
    (col : Fin 1 → Fin 3) (v : ∀ q : SectorWord 1, VM q.1 1) : Prop :=
  let G := nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j)
  let ζ := 1 + nativeStepRatio D g (j+1)
  ∀ q F, MeasurableSet F → HasSum (fun p : label col ⁻¹' {q} =>
    (cast (congrArg (fun q : SectorWord 1 => VM q.1 1) p.property)
      (row G nativePositionTrimGeometryP ζ Y col p.val)) F) (v q F)

/-- From the same incoming words and moving ratios, produce both priced
successors with their signed plane reads on the actual limit tables. -/
theorem selectedFiniteWindow_markedSuccessorPassages_withPlaneReads_of_incomingWords
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ C Γ κ₀ : ℝ, 0 < C ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
      (κ κ' ρ B : ℝ) (hκ : 0 < κ) (hκ' : κ < κ') (hκ₀ : κ' ≤ κ₀)
      (hρ : 0 < ρ) (hρΓ : 16*Real.sqrt Γ ≤ ρ) (a : Fin 3 → Bool → ℂ)
      (Z : ℕ → ℝ → ℂ),
      let D := packet7C3SelectedChart P i
      ∀ (I : FiniteWindowIncomingWordPassages D g κ κ' ρ B j a) (cap : ℝ≥0∞),
      cap < ⊤ → ENNReal.ofReal (2*C)*(2*cap) ≤ (2 : ℝ≥0∞)⁻¹ →
      (∑' p, envelopeActivity ρ 0 j I.price p) < cap →
      (∀ k, ‖nativeStepRatio D (g : ℂ) k‖ ≤ 1/201) →
      (∀ k, Tendsto (Z k) atTop (𝓝 (nativeStepRatio D (g : ℂ) k))) →
      (∀ k, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
        Tendsto (fun N => zAt ⟨D,L,hL,N⟩ g k) atTop (𝓝 (Z k L))) →
      (∀ col, ∃ S : FiniteWindowSuccessorSectorPassage D j κ κ' ρ 1
        (fun w => finiteWindowUnarySuccessorPriced w g j κ' ρ (I.cutoff w) col),
          finiteWindowUnarySuccessorPlaneSigned D g j I.plane col S.plane) ∧
      ∀ col, ∃ S : FiniteWindowSuccessorSectorPassage D j κ κ' ρ 2
        (fun w => finiteWindowMixedSuccessorPriced w g j κ' ρ (I.cutoff w) col),
          finiteWindowMixedPreparedSignedRows col (nativeStepRatio D g (j+1))
            (finiteWindowMixedPreparedRawPlaneAtRatio D j (nativeStepRatio D g j) col I.plane) S.plane := by
  classical
  obtain ⟨C₁,Γ₁,K₁,hC₁,hΓ₁,hK₁,H₁⟩ := exists_iteratedWords_of_wordEnvelope_and_ratioPassages P
  obtain ⟨C₂,Γ₂,K₂,hC₂,hΓ₂,hK₂,H₂⟩ := selectedFiniteWindowGroupedRawPrice_of_fullDegreeEnvelope P
  obtain ⟨K₃,hK₃,H₃⟩ := finiteWindowMixedPreparedIterated_withPlaneReads_of_wordPassages P
  refine ⟨max C₁ C₂, max Γ₁ Γ₂, min K₁ (min K₂ K₃),hC₁.trans_le (le_max_left ..),
    hΓ₁.trans (le_max_left ..),lt_min hK₁ (lt_min hK₂ hK₃),?_⟩
  intro i g j κ κ' ρ B hκ hκ' hκ₀ hρ hρΓ a Z D I cap hCap hSmall hOrd hNative hPeriod hCut
  let R := ((2 : ℝ)^j)⁻¹
  let Side := {L : ℝ // 0 < L}
  let ell : Filter Side := comap Subtype.val atTop
  let T (L : Side) := packet7InitialRadius D/2*L.val
  let cut (L : Side) (N : ℕ) := I.cutoff ⟨D,L.val,L.property,N⟩
  let word (U : SelectedPlaneWords) (p : PlaneInputIndex) := U p.1 p.2.1 p.2.2.1 p.2.2.2
  let active (p : PlaneInputIndex) := Even p.1 ∧ 0 < p.1 ∧ p.2.1 ≤ 2
  let mass (η : ℝ) (L : Side) (W : SelectedPlaneWords) (p : PlaneInputIndex) :=
    letI : Fact (0 < R*T L) := ⟨mul_pos (stagedScale_pos j)
      (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
    torusReceivingWordMass (T L) η j W p
  have hVal : Tendsto (Subtype.val : Side → ℝ) ell atTop := tendsto_comap
  have hΓ : ∀ γ, γ ≤ max Γ₁ Γ₂ → 16*Real.sqrt γ ≤ ρ :=
    fun γ hγ => (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hγ) (by norm_num)).trans hρΓ
  have hBudget {C γ : ℝ} (hC : 0 ≤ C) (hγ : 1 ≤ γ) (hCmax : C ≤ max C₁ C₂) :
      ENNReal.ofReal (2*(C/γ))*(2*cap) ≤ (2 : ℝ≥0∞)⁻¹ :=
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      ((div_le_self hC hγ).trans hCmax) (by norm_num))) le_rfl).trans hSmall
  have hFinite (L : Side) (p : PlaneInputIndex) (hp : active p) :
      IsFiniteMeasure (word (I.physical L) p).variation := by
    letI : Fact (0 < R*T L) := ⟨mul_pos (stagedScale_pos j)
      (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
    exact wordFinite_of_torusMass (T L) R κ' (hκ.trans hκ').le hp.2.1 _
      ((I.physical_le L p hp.1 hp.2.1 hp.2.2).trans_lt (I.price_lt_top p))
  have hPlane (p : PlaneInputIndex) (hp : active p) :
      (∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂(word I.plane p).variation) < ⊤ :=
    (I.plane_le p hp.1 hp.2.1 hp.2.2).trans_lt (I.price_lt_top p)
  have hPlaneWeak (p : PlaneInputIndex) (hp : active p) :
      (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(word I.plane p).variation) < ⊤ := by
    letI : Nonempty (Slots p.1 p.2.1) := ⟨.inl ⟨0,hp.2.1⟩⟩
    exact (lintegral_mono (fun x => referencePlanar_steinerWeight_mono_parameter κ' κ hκ'.le
      (R • x))).trans_lt (hPlane p hp)
  have hBound (L : Side) (p : PlaneInputIndex) (hp : active p) :
      mass κ L (I.physical L) p ≤ I.price p ∧ mass κ L I.plane p ≤ I.price p := by
    letI : Nonempty (Slots p.1 p.2.1) := ⟨.inl ⟨0,hp.2.1⟩⟩
    letI : Fact (0 < R*T L) := ⟨mul_pos (stagedScale_pos j)
      (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
    refine ⟨(lintegral_mono (fun x => referenceTorus_torusSteinerWeight_mono (R*T L) hκ'.le (R • x))).trans
      (I.physical_le L p hp.1 hp.2.1 hp.2.2),?_⟩
    refine (lintegral_mono (fun x => (referencePlanar_torusSteinerWeight_le_planar (R*T L) κ hκ.le (R • x)).trans
      (referencePlanar_steinerWeight_mono_parameter κ' κ hκ'.le (R • x)))).trans
        (I.plane_le p hp.1 hp.2.1 hp.2.2)
  have hPeriodWord (p : PlaneInputIndex) (hp : active p) :
      Tendsto (fun L => mass κ L (I.physical L - I.plane) p) ell (𝓝 0) :=
    I.period_tendsto p hp.1 hp.2.1 hp.2.2
  have hCutWord : ∀ᶠ L in ell,
      (∀ᶠ N : ℕ in atTop, ∀ p, active p → IsFiniteMeasure (word (cut L N) p).variation) ∧
      ∀ p, active p → Tendsto (fun N => VectorMeasure.etvDist (word (cut L N) p) (word (I.physical L) p)) atTop (𝓝 0) := by
    filter_upwards [I.cutoff_rows] with L hL
    letI : Fact (0 < R*T L) := ⟨mul_pos (stagedScale_pos j)
      (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
    exact ⟨hL.1.mono fun N hN p hp => wordFinite_of_torusMass (T L) R κ' (hκ.trans hκ').le hp.2.1 _
      ((hN.1 p hp.1 hp.2.1 hp.2.2).trans_lt (I.price_lt_top p)),fun p hp => hL.2 p hp.1 hp.2.1 hp.2.2⟩
  constructor
  · intro col
    let Pidx (p : Cut) (k : Fin (p.1+1)) :=
      finiteWindowAllocatedInputIndex col (fun _ => p.2.1) k (p.2.2.1 k)
    have hIdx (p : Cut) (k : Fin (p.1+1)) : active (Pidx p k) := by
      exact ⟨(p.2.2.1 k).1.property.1,(p.2.2.1 k).1.property.2,
        (allocationDegree_le_sources (fun (_ : Fin 1) => p.2.1) k).trans (by decide)⟩
    obtain ⟨e,he,hRaw,u,v,y,E,hE,_,hPlaneRead,hSign,hV,hY,hU,hPer⟩ :=
      H₁ i g j κ κ' ρ hκ hκ' (hκ₀.trans (min_le_left ..)) hρ (hΓ Γ₁ (le_max_left ..))
        cut I.physical I.plane col Z I.price I.price_lt_top cap hCap (hBudget hC₁.le hΓ₁ (le_max_left ..))
        hOrd I.activity_lt_top hNative hPeriod hCut
        (fun L p k => hFinite L (Pidx p k) (hIdx p k))
        (fun p k => hPlaneWeak (Pidx p k) (hIdx p k))
        (fun p k => hPlane (Pidx p k) (hIdx p k))
        (fun p => by
          refine ⟨∑ k, I.price (Pidx p k), ENNReal.sum_lt_top.mpr (fun k _ => I.price_lt_top _), .of_forall ?_⟩
          intro L k
          have hk : I.price (Pidx p k) ≤ ∑ k, I.price (Pidx p k) :=
            Finset.single_le_sum (f := fun k => I.price (Pidx p k)) (fun _ _ => bot_le) (Finset.mem_univ k)
          exact ⟨(hBound L (Pidx p k) (hIdx p k)).1.trans hk,(hBound L (Pidx p k) (hIdx p k)).2.trans hk⟩)
        (fun p k => hPeriodWord (Pidx p k) (hIdx p k))
        (I.cutoff_rows.mono fun L hL => hL.1.mono fun N hN p he hf hm =>
          hN.1 p he hf (hm.trans (by decide)))
        (hCutWord.mono fun L hL p =>
          ⟨hL.1.mono fun N hN k => hN (Pidx p k) (hIdx p k),fun k => hL.2 (Pidx p k) (hIdx p k)⟩)
    refine ⟨⟨u,v,y,E,hE,hY,?_,hPer⟩,hPlaneRead⟩
    filter_upwards [hRaw,hSign,hV,hU] with L hL hS hV hU
    refine ⟨hV,?_ ,?_⟩
    · exact (hL.and (hS.and hU.1)).mono fun N hN => ⟨⟨e,he,hN.1,hN.2.1⟩,hN.2.2⟩
    · intro q hq
      letI : Nonempty (Slots q.1 1) := ⟨.inl ⟨0,hq⟩⟩
      letI : Fact (0 < (R/2)*T L) := ⟨mul_pos (half_pos (stagedScale_pos j))
        (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hU.2 q hq)
        (fun _ => bot_le) fun N => ?_
      rw [VectorMeasure.etvDist,← lintegral_one]
      exact lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le ((R/2)*T L) κ' (hκ.trans hκ').le _
  · intro col
    obtain ⟨e,he,HE⟩ := H₂ i j κ' ρ (hκ.trans hκ') (hκ₀.trans ((min_le_right ..).trans (min_le_left ..)))
      hρ (hΓ Γ₂ (le_max_right ..)) I.price cap I.price_lt_top hCap (hBudget hC₂.le hΓ₂ (le_max_right ..))
      hOrd I.activity_lt_top (m := 2) le_rfl col
    let ix (p : Σ r : ℕ, FiniteWindowMixedCutIndex r) :
        Σ r : ℕ, (Fin 2 → Fin (r+1)) × FiniteWindowGroupedCutIndex r :=
      ⟨p.1, ![p.2.1.2,p.2.1.1],p.2.2⟩
    have he' : (∑' p, e (ix p)) < ⊤ :=
      (ENNReal.tsum_comp_le_tsum_of_injective mixedCutToAllocation_injective e).trans_lt he
    have hSize : ∀ᶠ L in ell, 1 ≤ R*L.val :=
      (hVal.const_mul_atTop (stagedScale_pos j)).eventually_ge_atTop 1
    have hGuards := hVal.eventually (cutoff_guards_of_ratioPassages D g j Z hNative hPeriod hCut)
    have hPrice' : ∀ᶠ L in ell, ∀ᶠ N : ℕ in atTop,
        let w : Window := ⟨D,L.val,L.property,N⟩
        letI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
        letI : Fact (0 < R*T L) := ⟨mul_pos (stagedScale_pos j) Fact.out⟩
        ∀ p : Σ r, FiniteWindowMixedCutIndex r, nativeJetMass (T L) κ' (3*ρ/4) R R
          ((finiteWindowGroupedCut p.2.2.1 p.2.2.2).directions (fun k => selectedPlaneDirections ∘ (p.2.2.1 k).2))
          (finiteWindowMixedPreparedRawAtRatio D L.val j (zAt w g j) col (cut L N) p) ≤ e (ix p) := by
      filter_upwards [hSize,hGuards,I.cutoff_rows] with L hL hG hI
      filter_upwards [(hG L.property).2.2.2.2,hI.1] with N hN hU
      let w : Window := ⟨D,L.val,L.property,N⟩
      exact fun p => (HE L.val L.property (zAt w g j) (1+zAt w g (j+1)) (cut L N)
        hN.1 hL hN.2 hU.1).2 (ix p) |>.2
    obtain ⟨u,v,y,E,hE,hV,hY,hPlaneRead,hPer⟩ :=
      H₃ i g j κ κ' ρ hκ hκ' (hκ₀.trans ((min_le_right ..).trans (min_le_right ..))) hρ
        cut I.physical I.plane col Z hNative hPeriod hCut hFinite hPlane
        (fun p hp => ⟨I.price p,I.price_lt_top p,.of_forall fun L => hBound L p hp⟩)
        hPeriodWord hCutWord (e ∘ ix) he' hPrice'
    refine ⟨⟨u,v,y,E,hE,hY,?_,hPer⟩,hPlaneRead⟩
    filter_upwards [hV,hPrice'] with L hL hPrice
    exact ⟨hL.2.1,(hL.2.2.1.and hPrice).mono fun N hN => ⟨⟨e ∘ ix,he',hN.2,hN.1.1⟩,hN.1.2⟩,hL.2.2.2⟩

/-- Both marked sectors have priced successors from the same incoming
word tables and the same moving ratios. The one-mark table includes the
restored atoms, and the two-mark cuts retain the order of the allocation. -/
theorem selectedFiniteWindow_markedSuccessorPassages_of_incomingWords
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ C Γ κ₀ : ℝ, 0 < C ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
      (κ κ' ρ B : ℝ) (hκ : 0 < κ) (hκ' : κ < κ') (hκ₀ : κ' ≤ κ₀)
      (hρ : 0 < ρ) (hρΓ : 16*Real.sqrt Γ ≤ ρ) (a : Fin 3 → Bool → ℂ)
      (Z : ℕ → ℝ → ℂ),
      let D := packet7C3SelectedChart P i
      ∀ (I : FiniteWindowIncomingWordPassages D g κ κ' ρ B j a) (cap : ℝ≥0∞),
      cap < ⊤ → ENNReal.ofReal (2*C)*(2*cap) ≤ (2 : ℝ≥0∞)⁻¹ →
      (∑' p, envelopeActivity ρ 0 j I.price p) < cap →
      (∀ k, ‖nativeStepRatio D (g : ℂ) k‖ ≤ 1/201) →
      (∀ k, Tendsto (Z k) atTop (𝓝 (nativeStepRatio D (g : ℂ) k))) →
      (∀ k, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
        Tendsto (fun N => zAt ⟨D,L,hL,N⟩ g k) atTop (𝓝 (Z k L))) →
      (∀ col, Nonempty (FiniteWindowSuccessorSectorPassage D j κ κ' ρ 1
        (fun w => finiteWindowUnarySuccessorPriced w g j κ' ρ (I.cutoff w) col))) ∧
      ∀ col, Nonempty (FiniteWindowSuccessorSectorPassage D j κ κ' ρ 2
        (fun w => finiteWindowMixedSuccessorPriced w g j κ' ρ (I.cutoff w) col)) := by
  obtain ⟨C, Γ, κ₀, hC, hΓ, hκ₀, H⟩ :=
    selectedFiniteWindow_markedSuccessorPassages_withPlaneReads_of_incomingWords P
  refine ⟨C, Γ, κ₀, hC, hΓ, hκ₀, ?_⟩
  intro i g j κ κ' ρ B hκ hκ' hκ₀ hρ hρΓ a Z D I cap hCap hSmall hOrd hNative hPeriod hCut
  obtain ⟨H₁, H₂⟩ :=
    H i g j κ κ' ρ B hκ hκ' hκ₀ hρ hρΓ a Z I cap hCap hSmall hOrd hNative hPeriod hCut
  exact ⟨fun col => ⟨(H₁ col).choose⟩, fun col => ⟨(H₂ col).choose⟩⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
