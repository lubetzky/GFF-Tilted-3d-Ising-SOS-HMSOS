-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardSelectedGroupedOrdinaryLimit
public import TiltedIsing.Impl.RG.DensityWardEarlierJoinTrackPlaneLimit
public import TiltedIsing.Impl.RG.DensityWardEarlierJoinTrackEnvelope
import TiltedIsing.Impl.RG.DensityWardHistoryWordInputs
import TiltedIsing.Impl.Reference.W4DepthZeroRemaining
import all TiltedIsing.Impl.Reference.NativeKineticForcingAssembly

public section

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

set_option backward.isDefEq.respectTransparency false in
/-- The selected centered ordinary rows propagate a signed two-source
birth limit through every prefix on the same receiving disc and spatial
cap. The finite retained fibres and the ordinary activity bound are
carried on the same labels as the per-word limits. The ordinary input
is priced at twice the outgoing degree weight for births. -/
theorem selectedWardGroupedJoinedTrackLimit_of_retainedCaps
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input)
    (hR0 : s.val ≤
      (packet7C3SelectedR0WithIncrementRate_of_proposition10 support hsupport hPrinted).choose_spec.2.choose)
    (hVac : s.val ≤ (selectedNativeReceivingVacua_of_proposition10 support hsupport hPrinted).choose)
    (κMax ρMin θMin : ℝ) (hκMax : 0 < κMax) :
    ∃ δ κOrd ρ θ : ℝ, 0 < δ ∧ 0 < κOrd ∧ κOrd ≤ κMax ∧ 0 < ρ ∧ ρMin ≤ ρ ∧ 0 < θ ∧ θMin ≤ θ ∧
      ∀ κ ∈ Ioc 0 κOrd, ∀ i, let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let Side := Ioi (0 : ℝ)
        let l : Filter Side := comap Subtype.val atTop
        let T (L : Side) := c/2*L.val
        let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
        let mass (j : ℕ) (L : Side) {f m : ℕ} (μ : VM f m) :=
          let : Fact (0 < R j*T L) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two j))
            (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
          ∫⁻ x, referenceUV_torusSteinerWeight (R j*T L) κ (R j • x) ∂μ.variation
        let planeMass (j : ℕ) {f m : ℕ} (μ : VM f m) :=
          ∫⁻ x, referencePlanar_steinerWeight κ (R j • x) ∂μ.variation
        ∀ g ∈ ball (0 : ℂ) δ,
          ∃ (ordinary : ∀ j, SelectedScalarInputWord → NativeEarlierJoinWord 0)
            (O : Side → ∀ j k, VM (ordinary j k).degree 0) (E : SelectedScalarInputWord → ℝ≥0∞),
            (∑' q, E q) < ⊤ ∧ ENNReal.ofReal θ * (∑' q, E q) ≤ ENNReal.ofReal (1/4096 : ℝ) ∧
            (∀ j, ‖nativeStepRatio D g j‖ ≤ 1/201) ∧
            (∀ j, ∀ᶠ L : Side in l, nativeReceivingVacuum D g L.val j ≠ 0) ∧
            (∀ j k, planeMass j (ordinary j k).measure < ⊤ ∧
              Tendsto (fun L => mass j L (O L j k - (ordinary j k).measure)) l (𝓝 0)) ∧
            (∀ j, ∀ᶠ L : Side in l, let w : Window := ⟨D,L.val,L.property,0⟩
              let Q := nativeReceivingLowModeProjection c L.val j
              let X := nativePositionTorusTrackTarget D g 1 0 j L.val 0
              let row (q : SelectedScalarInputWord) := {ordinary j q with measure := O L j q}
              let eval (q : SelectedScalarInputWord) : Alg (irDim c L.val) :=
                earlierJoinEval w (Fin.elim0 : Fin 0 → ℤ × ℤ) (row q)
              let : Fact (0 < R j*T L) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two j))
                (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
              (∀ k, HasSum (fun q => (basis (irDim c L.val)).coord k (Q (eval q)))
                ((basis (irDim c L.val)).coord k (Q X))) ∧
              ∀ q, nativeJetMass (T L) κ (2*ρ) (R j) (R j) (row q).dirs (row q).measure ≤ E q) ∧
            ∀ {H J : Type} {K : J → Type} [∀ a, Finite (K a)] (e : (Σ a, K a) ≃ H)
              (birth : H → NativeEarlierJoinWord 2) (start : ℕ)
              (A : Side → ∀ a, VM (birth a).degree 2) (B : J → ℝ≥0∞), (∑' a, B a) < ⊤ →
              (∀ a, Tendsto (fun L => mass start L (A L a - (birth a).measure)) l (𝓝 0)) →
              (∀ a, planeMass start (birth a).measure < ⊤) →
              let wordMass (L : Side) (j : ℕ) (v : NativeEarlierJoinWord 2) :=
                let : Fact (0 < R j*T L) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two j))
                  (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
                nativeJetMass (T L) κ ρ (R j) (R j) v.dirs v.measure
              (∀ᶠ L in l, ∀ a, (∑' k : K a, wordMass L start
                {birth (e ⟨a,k⟩) with measure := A L (e ⟨a,k⟩)}) ≤ B a) →
              let V := nativeEarlierJoinPlaneTrack birth D g start ordinary
              let U (L : Side) (n : ℕ) :=
                let : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
                nativeEarlierJoinMovingTrack birth D g L.val start ordinary (A L) (O L) n
              ∀ n, (∀ a, Tendsto (fun L => mass (start+n) L (U L n a - ((V n).2 a).measure)) l (𝓝 0) ∧
                planeMass (start+n) ((V n).2 a).measure < ⊤) ∧
                ∃ (J' : Type) (K' : J' → Type) (_ : ∀ a, Finite (K' a))
                  (e' : (Σ a, K' a) ≃ (V n).1) (B' : J' → ℝ≥0∞),
                  (∑' a, B' a) ≤ ENNReal.ofReal (9/16 : ℝ)^n * (∑' a, B a) ∧
                  ∀ᶠ L in l, ∀ a, (∑' k : K' a, wordMass L (start+n)
                    {(V n).2 (e' ⟨a,k⟩) with measure := U L n (e' ⟨a,k⟩)}) ≤ B' a := by
  classical
  obtain ⟨θP, Γ, κP, hθP, hΓ, hκP, hProp⟩ := selectedEarlierJoinMovingTrack_groupedEnvelope P
  obtain ⟨κL, hκL, hLimit⟩ := nativeEarlierJoinMovingTrack_tendsto_plane P
  let cap := min (min κP κL) κMax
  let θ := max θP θMin
  have hθ : 0 < θ := hθP.trans_le (le_max_left ..)
  obtain ⟨δ, κOrd, ρRaw, η, C, hδ, hκOrd, hCap, hρRaw, hρRawMin, hη, hC, hRows⟩ :=
    selectedWardGroupedOrdinaryLimit_of_retainedCaps P hsupport hPrinted hR0 hVac
      θ (1/4096) cap (2*max ρMin (100*Real.sqrt Γ)) hθ (by norm_num)
      (lt_min (lt_min hκP hκL) hκMax)
  let ρ := ρRaw/2
  have hρ : 0 < ρ := half_pos hρRaw
  have hρDouble : 2*ρ = ρRaw := by dsimp [ρ]; ring
  have hρRaw' : ρ ≤ ρRaw := by rw [← hρDouble]; linarith
  have hρMin : max ρMin (100*Real.sqrt Γ) ≤ ρ := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    simpa only [mul_comm] using hρRawMin
  have hρP : 100*Real.sqrt Γ ≤ ρ := (le_max_right ..).trans hρMin
  refine ⟨δ,κOrd,ρ,θ,hδ,hκOrd,hCap.trans (min_le_right ..),hρ,(le_max_left ..).trans hρMin,
    hθ,le_max_right ..,?_⟩
  intro κ hκ i D c Side l T R mass planeMass g hg
  have hκP' : κ ≤ κP := hκ.2.trans (hCap.trans ((min_le_left ..).trans (min_le_left ..)))
  have hκL' : κ ≤ κL := hκ.2.trans (hCap.trans ((min_le_left ..).trans (min_le_right ..)))
  have hPull : Tendsto (Subtype.val : Side → ℝ) l atTop := tendsto_comap
  obtain ⟨E,hE,hActivity,hRatios,hVacuum,hGroup⟩ := hRows i
  choose u v hV hDiff hRead using hGroup g hg
  let toSector (q : SelectedScalarInputWord) : SectorWord 0 := ⟨q.1.val,q.2,Fin.elim0⟩
  have hToSector : Function.Injective toSector := by
    intro q q' h
    rcases q with ⟨⟨f,hf⟩,z⟩
    rcases q' with ⟨⟨f',hf'⟩,z'⟩
    change (⟨f,z,Fin.elim0⟩ : SectorWord 0) = ⟨f',z',Fin.elim0⟩ at h
    obtain ⟨hDegree,hLeg⟩ := Sigma.mk.inj_iff.mp h
    subst f'
    congr 1
    exact congrArg Prod.fst (eq_of_heq hLeg)
  let ordinary j := wardGroupedOrdinaryHistoryWord (v j)
  let O (L : Side) (j : ℕ) (k : SelectedScalarInputWord) := u j L.val (toSector k)
  have hRead' (j : ℕ) := hPull.eventually (hRead j)
  have hR (j : ℕ) : 0 < R j := inv_pos.mpr (pow_pos zero_lt_two j)
  have hT (L : Side) : 0 < T L := mul_pos (packet7InitialRadius_half_pos D) L.property
  let Tpos (L : Side) := (⟨T L,hT L⟩ : Ioi (0 : ℝ))
  let f (q : SelectedScalarInputWord) := q.1.val
  let dirs (q : SelectedScalarInputWord) := selectedPlaneDirections ∘ q.2
  let a := (2 * (Fintype.card SelectedPlaneLeg : ℝ)) * ρRaw
  have ha : ρRaw ≤ a := by
    let : Nonempty SelectedPlaneLeg := ⟨((false,false),JetMultiIndex.zero)⟩
    have hCard : (1 : ℝ) ≤ Fintype.card SelectedPlaneLeg := by exact_mod_cast Fintype.card_pos
    exact le_mul_of_one_le_left hρRaw.le (by linarith)
  have hSlots (q : SelectedScalarInputWord) : Nonempty (Fin (f q) ⊕ Fin 0) :=
    ⟨.inl ⟨0,q.1.property.2⟩⟩
  have hBirthEnvelope (j : ℕ) : ∀ᶠ L : Side in l,
      let : Fact (0 < R j*T L) := ⟨mul_pos (hR j) (hT L)⟩
      ∀ q, nativeJetMass (T L) κ (2*ρ) (R j) (R j) (ordinary j q).dirs (O L j q) ≤ E q := by
    filter_upwards [hRead' j] with L hL
    intro _ q
    let : Fact (0 < R j*T L) := ⟨mul_pos (hR j) (hT L)⟩
    refine le_trans ?_ ((hL L.property).2 q)
    let : Nonempty (Fin (ordinary j q).degree ⊕ Fin 0) := ⟨.inl ⟨0,(ordinary j q).positive⟩⟩
    rw [hρDouble]
    unfold nativeJetMass
    exact mul_le_mul' le_rfl (lintegral_mono fun x => referenceTorus_torusSteinerWeight_mono _ hκ.2 _)
  have hEnvelope (j : ℕ) : ∀ᶠ L : Side in l,
      let : Fact (0 < R j*T L) := ⟨mul_pos (hR j) (hT L)⟩
      ∀ q, nativeJetMass (T L) κ ρ (R j) (R j) (ordinary j q).dirs (O L j q) ≤ E q := by
    filter_upwards [hBirthEnvelope j] with L hL
    intro hRT q
    refine le_trans ?_ (hL q)
    rw [hρDouble]
    unfold nativeJetMass
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    gcongr
  have hU (j : ℕ) : ∀ᶠ L in l, nativeEarlierJoinFamilyMass
      (fun k => {ordinary j k with measure := O L j k}) (T L) κ ρ (R j) ≤ ∑' q, E q := by
    filter_upwards [hEnvelope j] with L hL
    rw [nativeEarlierJoinFamilyMass, nativeJetFamilyMassAt, dite_eq_left (mul_pos (hR j) (hT L))]
    exact ENNReal.tsum_le_tsum hL
  let M := ENNReal.ofReal (C*‖g‖) + ∑' q, E q
  have hM : M < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,hE⟩
  have hPlane (j : ℕ) :
      nativeJetPlaneFamilyMass f κ ρ (R j) (R j) dirs (fun q => (ordinary j q).measure) ≤ M := by
    apply le_trans _ ((hV j).trans le_self_add)
    unfold nativeJetPlaneFamilyMass
    refine (ENNReal.tsum_le_tsum (fun q => ?_)).trans (ENNReal.tsum_comp_le_tsum_of_injective hToSector _)
    let := hSlots q
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (lintegral_mono fun x =>
      referencePlanar_steinerWeight_mono_parameter (κOrd+η) κ (hκ.2.trans (le_add_of_nonneg_right hη.le)) _)
    have := hρRaw'.trans ha
    gcongr
  have hDiff' (j : ℕ) : Tendsto (fun L => nativeJetFamilyMassAt f (T L) κ ρ (R j) (R j) dirs
      (fun q => O L j q - v j (toSector q))) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((hDiff j).comp hPull) (fun _ => bot_le) ?_
    intro L
    refine (nativeJetFamilyMassAt_mono_degreeWeight f (T L) κ ρ ρRaw (R j) (R j)
      hρ.le hρRaw' (hR j).le dirs (fun q => O L j q - v j (toSector q))).trans ?_
    refine (nativeJetFamilyMassAt_mono_spatial f hSlots (T L) hκ.2 ρRaw (R j) (R j) dirs
      (fun q => O L j q - v j (toSector q))).trans ?_
    have hRT := mul_pos (hR j) (hT L)
    let : Fact (0 < R j*T L) := ⟨hRT⟩
    change _ ≤ nativeJetFamilyMassAt (fun q : SectorWord 0 => q.1) (T L) κOrd ρRaw (R j) (R j)
      (fun q => selectedPlaneDirections ∘ q.2.1) (u j L.val - v j)
    simp only [nativeJetFamilyMassAt, dite_eq_left hRT, nativeJetFamilyMass]
    exact ENNReal.tsum_comp_le_tsum_of_injective hToSector (fun q : SectorWord 0 =>
      nativeJetMass (T L) κOrd ρRaw (R j) (R j) (selectedPlaneDirections ∘ q.2.1) ((u j L.val - v j) q))
  have hInputs (j : ℕ) (k : SelectedScalarInputWord) :=
    nativeHistoryWordInputs_of_familyMass l f hSlots dirs (fun _ : Fin 1 => k)
      Tpos κ ρ (R j) hκ.1.le hρ (hR j) (fun L => O L j) (fun q => (ordinary j q).measure)
      M hM.ne (hPlane j) ((hU j).mono fun _ h => h.trans le_add_self) (hDiff' j)
  refine ⟨ordinary, O, E, hE, hActivity, hRatios g hg,
    fun j => hPull.eventually (hVacuum j) |>.mono (fun L hL => hL g hg),
    fun j k => ⟨(hInputs j k).1 0, (hInputs j k).2.2 0⟩,
    fun j => (hRead' j).and (hBirthEnvelope j) |>.mono (fun L h => ⟨(h.1 L.property).1,h.2⟩), ?_⟩
  intro H J K hK e birth start A B hB hBirth hPlaneBirth wordMass hBirthMass V U n
  have hGrouped := hProp i g start κ ρ hκ.1.le hκP' hρP e birth ordinary A O B (fun _ => E)
    hB (fun j _ => ⟨hRatios g hg j,
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left θP θMin)) le_rfl).trans hActivity⟩) (fun j _ => hEnvelope j) hBirthMass
  have hLimits := hLimit i g start κ hκ.1.le hκL'
    (fun j _ => (hRatios g hg j).trans_lt (by norm_num)) birth ordinary A O hBirth hPlaneBirth
    (fun j k => (hInputs j k).1 0) (fun j k => (hInputs j k).2.2 0)
    (fun j k => by
      obtain ⟨C,hC,hAt⟩ := (hInputs j k).2.1
      exact ⟨C,hC.lt_top,hAt.mono fun _ h => h 0⟩)
    ρ hρ (fun lag => by
      obtain ⟨J',K',_,e',B',hTotal,hDom⟩ := hGrouped lag
      refine ⟨∑' a, B' a, hTotal.trans_lt
        (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hB), ?_⟩
      exact nativeEarlierJoinTrack_familyMass_le_of_groupedEnvelope D g κ ρ start lag
        birth ordinary A O e' B' hDom)
  exact ⟨hLimits n, hGrouped n⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
