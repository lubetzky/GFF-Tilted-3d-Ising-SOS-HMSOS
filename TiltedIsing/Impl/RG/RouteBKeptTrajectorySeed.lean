-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBKeptTrajectoryLevel
public import TiltedIsing.Impl.RG.RouteBKeptTrajectoryOrdinaryZero
public import TiltedIsing.Impl.RG.SelectedFiniteWindowJointPhysicalSuccessor

public import TiltedIsing.Impl.RG.FiniteWindowMarkedSeedEnvelope
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPhysicalOrdinaryIterated
public import TiltedIsing.Impl.RG.FiniteWindowMarkedRowsUpTo
import all TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedRowsSeed
import TiltedIsing.Impl.RG.FiniteWindowMarkedActivityReserve
import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedSuccessorIterated
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput

/-! # The signed prepared occurrence invariant at depth zero -/

public section

open Filter MeasureTheory Set Metric
open scoped ENNReal NNReal Topology SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.RG.Packet3

/-- The plane word at the initial depth carries the compensated ordinary
read and the same positive marked seed as the pinned UV producer. -/
@[expose] noncomputable def RouteBKeptSeedRead
    (D : AdaptedInfraredCutoffData) (g : ℝ) (cap : ℕ)
    (a : Fin 3 → Bool → ℂ) (Y : SelectedPlaneWords) : Prop :=
  (let X (q : SectorWord 0) := Y q.1 0 q.2.1 q.2.2
   (g = 0 ∧ X = 0) ∨ finiteWindowCompensatedPlaneSeedRead D g X) ∧
  ∀ (orders : RouteBReferenceOrders) hfin, orders.PinnedViaUV D →
    ∀ c : Fin 3 → Fin 2 → ℂ, a = packet9ChiralityTransport D c →
    ∀ f m β col, Even f → 0 < f → 0 < m → m ≤ cap →
      Y f m β col = prepared D g 0 (packet9RouteBReferencePlaneSeed D g c orders hfin)
        f m β col

/-- The actual ordinary and marked UV fibres give the depth-zero
occurrence invariant on the same finite-cutoff, cutoff-free and plane
tables. The ordinary price is small before the auxiliary source
weight is chosen. -/
theorem routeB_keptSeedAndOrdinary_of_flatBeta_and_uvGuards
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData)
    (κmax B Cflat rFlat dZ ε : ℝ) (hκmax : 0 < κmax) (hB : 0 < B)
    (hε : 0 < ε) (hεB : ε ≤ 1/(4*B))
    (hCflat : 0 ≤ Cflat) (hrFlat : 0 < rFlat) (hdZ : 0 < dZ)
    (hFlat : ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (a : ℂ), ‖a‖ < rFlat →
      ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => a)‖ ≤
        Cflat*‖a‖^2*((2 : ℝ)^(-(1/2 : ℝ)))^j)
    (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ)
    (hCut : P267RatioCutoffPassage P dZ Z) (hPeriod : P267RatioPeriodPassage P dZ Z)
    (hNative : ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < dZ →
      ∀ j, ‖nativeStepRatio (packet7C3SelectedChart P i) (g : ℂ) j‖ ≤ 1/201) :
    ∃ ρmin > (0 : ℝ), ∀ ρ : ℝ, ρmin ≤ ρ →
      ∃ κ κ' d : ℝ, 0 < κ ∧ κ < κ' ∧ κ' ≤ κmax ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
        let D := packet7C3SelectedChart P i
        let w (L : ℝ) (hL : 0 < L) (N : ℕ) : Window := ⟨D,L,hL,N⟩
        ∀ (cap : ℕ) (a : Fin 3 → Bool → ℂ),
        (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
          packet7InitialRadius D ≤ gmt20NativeUVRadius N ∧
          (∃ R : ℝ≥0, 0 < R ∧ ‖(g : ℂ)‖ < R ∧ ∀ u ∈ closedBall (0 : ℂ) R,
            scalarPart (gmt20NativeUVWeight (packet7C3Parameters D) packet7C3UVProfile
              (packet7InitialRadius D) packet7Gaussian u L N) ≠ 0) ∧
          ∀ (J : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)),
            logNormalized (packet9PilotAmplitudeHistory (w L hL N) g J 0 0) = ordinary (w L hL N) g 0 L) →
        ∃ (S : RouteBKeptLevel D g κ κ' ρ B 0 cap a)
          (O : ∀ j, FiniteWindowOrdinarySuccessorTable D g κ κ' ρ j),
          (∀ j, (∑' p, envelopeActivity ρ 1 j (O j).price p) < ENNReal.ofReal ε) ∧
          (∀ q : SectorWord 0, S.plane q.1 0 q.2.1 q.2.2 = (O 0).plane q) ∧
          RouteBKeptSeedRead D g cap a S.plane ∧
          ∀ j, RouteBKeptOrdinaryStep D g j (finiteWindowOrdinaryAsPlaneWords (O j).plane)
            (finiteWindowOrdinaryAsPlaneWords (O (j+1)).plane) := by
  classical
  obtain ⟨ρmin,hρmin,HOrd⟩ := selectedFiniteWindow_physicalOrdinaryIterated_withPlaneSteps_of_flatBeta P D₀
    κmax Cflat rFlat dZ ε hε hκmax hCflat hrFlat hdZ hFlat Z hCut hPeriod hNative
  refine ⟨ρmin,hρmin,?_⟩
  intro ρ hρ
  have hρ₀ := hρmin.trans_le hρ
  obtain ⟨κo,do',hκo,hκocap,hdo,HOrd⟩ := HOrd ρ hρ
  obtain ⟨κm,dm,hκm,hdm,HMark⟩ := packet9SelectedMarkedSeedEnvelopeWithPinnedPlane_of_ratioPassages P ρ hρ₀
  let κ' := min κo κm
  let κ := κ'/2
  have hκ' : 0 < κ' := lt_min hκo hκm
  have hκ : 0 < κ := half_pos hκ'
  have hκo' : κ' ≤ κo := min_le_left ..
  have hκm' : κ' ≤ κm := min_le_right ..
  have hκlt : κ < κ' := half_lt_self hκ'
  let d := min (min do' dm) dZ
  refine ⟨κ,κ',d,hκ,hκlt,hκo'.trans hκocap,lt_min (lt_min hdo hdm) hdZ,?_⟩
  intro i g hg D w cap a hGuard
  have hgo := hg.trans_le ((min_le_left ..).trans (min_le_left ..))
  have hgm := hg.trans_le ((min_le_left ..).trans (min_le_right ..))
  have hgZ := hg.trans_le (min_le_right ..)
  obtain ⟨Mo,u,Uo,Yo,hMo,hOact,hORows,hOCut,hOPer,hOU,hOSteps,hOY⟩ := HOrd i g hgo
  obtain ⟨Mm,um,Um,Ym,hMm,hMact,hMY,hMRows,hMPer,hPinnedRead⟩ :=
    HMark i g hgm (Z i g 0) (nativeStepRatio D g 0) (hNative i g hgZ 0) (hPeriod i g hgZ 0)
      (hCut i g hgZ 0) cap a
  let t := packet7InitialRadius D/2
  have ht := packet7InitialRadius_half_pos D
  let base := max 1 t⁻¹
  let Side := Ici base
  let J (L : ℝ) : Side := ⟨max base L,le_max_left ..⟩
  have hJ : Tendsto J atTop atTop := tendsto_atTop.2 fun A =>
    (eventually_ge_atTop A.val).mono fun _ h => h.trans (le_max_right ..)
  let merge (o : ∀ q : SectorWord 0, VM q.1 0) (v : SelectedPlaneWords) : SelectedPlaneWords :=
    fun f m => match m with
    | 0 => fun β col => o ⟨f,β,col⟩
    | m+1 => v f (m+1)
  let U (w : Window) := merge (u w.L w.pos w.M 0) (um (J w.L) w.M)
  let V (L : ℝ) := merge (Uo 0 L) (Um (J L))
  let Y := merge (Yo 0) Ym
  let M (p : PlaneInputIndex) := if p.2.1 = 0 then Mo 0 p else Mm p
  have hM (p : PlaneInputIndex) : M p < ⊤ := by
    by_cases hp : p.2.1 = 0 <;> simp [M,hp,hMo,hMm]
  have hFull : (∑' p, packet9MarkedEnvelopeActivity cap ρ 1 0 M p) < ⊤ := by
    have hPoint (p : PlaneInputIndex) :
        packet9MarkedEnvelopeActivity cap ρ 1 0 M p ≤
          envelopeActivity ρ 1 0 (Mo 0) p + packet9MarkedEnvelopeActivity cap ρ 1 0 Mm p := by
      obtain ⟨f,m,β,col⟩ := p
      cases m with
      | zero => simpa only [packet9MarkedEnvelopeActivity,envelopeActivity,M,ite_true,zero_le,
          and_true,pow_zero,mul_one] using
          (show envelopeActivity ρ 1 0 (Mo 0) ⟨f,0,β,col⟩ ≤
            envelopeActivity ρ 1 0 (Mo 0) ⟨f,0,β,col⟩ +
              packet9MarkedEnvelopeActivity cap ρ 1 0 Mm ⟨f,0,β,col⟩ from le_self_add)
      | succ m => simpa only [packet9MarkedEnvelopeActivity,M,Nat.succ_ne_zero,ite_false] using
          (show packet9MarkedEnvelopeActivity cap ρ 1 0 Mm ⟨f,m+1,β,col⟩ ≤
            envelopeActivity ρ 1 0 (Mo 0) ⟨f,m+1,β,col⟩ +
              packet9MarkedEnvelopeActivity cap ρ 1 0 Mm ⟨f,m+1,β,col⟩ from le_add_self)
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hPoint) ?_
    rw [ENNReal.tsum_add]
    exact ENNReal.add_lt_top.mpr ⟨lt_trans (hOact 0) ENNReal.ofReal_lt_top,hMact⟩
  have hOrd : (∑' p, packet9MarkedEnvelopeActivity cap ρ 0 0 M p) < ENNReal.ofReal ε := by
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (fun p => ?_)) (hOact 0)
    obtain ⟨f,m,β,col⟩ := p
    cases m <;> simp [packet9MarkedEnvelopeActivity,envelopeActivity,M,zero_pow (Nat.succ_ne_zero _)]
  obtain ⟨δ,hδ,_,hAct⟩ := packet9MarkedEnvelopeActivity_exists_small cap 0 ρ hρ₀.le M
    (ENNReal.ofReal ε) hOrd hFull
  have hSmall : ENNReal.ofReal B*(∑' p, packet9MarkedEnvelopeActivity cap ρ δ 0 M p) < 1 := by
    refine lt_of_le_of_lt (mul_le_mul' le_rfl hAct.le) ?_
    rw [← ENNReal.ofReal_mul hB.le,← ENNReal.ofReal_one]
    apply (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
    refine (mul_le_mul_of_nonneg_left hεB hB.le).trans_lt ?_
    have hEq : B * (1/(4*B)) = (1 : ℝ)/4 := by field_simp
    rw [hEq]
    norm_num
  let mass (b : ℝ) (L : ℝ) (hL : 0 < L) {f m : ℕ} (X : VM f m) :=
    letI : Fact (0 < t*L) := ⟨mul_pos ht hL⟩
    ∫⁻ x, referenceUV_torusSteinerWeight (t*L) b x ∂X.variation
  have hTMono {f m : ℕ} (hf : 0 < f) (L : ℝ) (hL : 0 < L) {b b' : ℝ} (h : b ≤ b') (X : VM f m) :
      mass b L hL X ≤ mass b' L hL X := by
    letI : Nonempty (Slots f m) := ⟨.inl ⟨0,hf⟩⟩
    letI : Fact (0 < t*L) := ⟨mul_pos ht hL⟩
    exact lintegral_mono fun x => referenceTorus_torusSteinerWeight_mono (t*L) h x
  have hPMono {f m : ℕ} (hf : 0 < f) {b b' : ℝ} (h : b ≤ b') (X : VM f m) :
      (∫⁻ x, referencePlanar_steinerWeight b x ∂X.variation) ≤
        ∫⁻ x, referencePlanar_steinerWeight b' x ∂X.variation := by
    letI : Nonempty (Slots f m) := ⟨.inl ⟨0,hf⟩⟩
    exact lintegral_mono fun x => referencePlanar_steinerWeight_mono_parameter b' b h x
  let O (j : ℕ) : FiniteWindowOrdinarySuccessorTable D g κ κ' ρ j := by
    let R := stagedScale j
    let T (L : ℝ) := packet7InitialRadius D/2*L
    let Uj (w : Window) := u w.L w.pos w.M
    have hPlane (q : SectorWord 0) (he : Even q.1) (hf : 0 < q.1) :
        (∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂(Yo j q).variation) ≤ Mo j ⟨q.1,0,q.2⟩ := by
      obtain ⟨f,β,col⟩ := q
      have hc : col = Fin.elim0 := Subsingleton.elim _ _
      subst col
      letI : Nonempty (Slots f 0) := ⟨.inl ⟨0,hf⟩⟩
      exact (lintegral_mono fun x => referencePlanar_steinerWeight_mono_parameter κo κ' hκo' (R • x)).trans
        (hOY j ⟨⟨f,he,hf⟩,β⟩)
    refine ⟨Uj,Uo j,Yo j,Mo j,hMo j,(hOact j).trans ENNReal.ofReal_lt_top,hPlane,?_,?_⟩
    · filter_upwards [hORows,hOCut j,hOU j,packet8_fixedShell_eventually_lt_jointStop D j] with L hL hLC hLV hJ
      intro hpos
      letI : Fact (0 < R*T L) := ⟨mul_pos (stagedScale_pos j) (mul_pos (packet7InitialRadius_half_pos D) hpos)⟩
      refine ⟨?_,?_,?_⟩
      · rintro ⟨f,β,col⟩ he hf
        have hc : col = Fin.elim0 := Subsingleton.elim _ _
        subst col
        have h := hLV ⟨⟨f,he,hf⟩,β⟩
        simp only [dite_eq_left hpos] at h
        letI : Nonempty (Slots f 0) := ⟨.inl ⟨0,hf⟩⟩
        exact (lintegral_mono fun x => referenceTorus_torusSteinerWeight_mono (R*T L) hκo' (R • x)).trans h
      · filter_upwards [hL hpos] with N hN
        refine ⟨hN.1,?_⟩
        intro q _ hf
        letI : Nonempty (Slots q.1 0) := ⟨.inl ⟨0,hf⟩⟩
        have h := hN.2 j (hJ hpos N) ⟨q.1,0,q.2⟩
        exact (lintegral_mono fun x => referenceTorus_torusSteinerWeight_mono (R*T L) hκo' (R • x)).trans h
      · rintro ⟨f,β,col⟩ he hf
        have hc : col = Fin.elim0 := Subsingleton.elim _ _
        subst col
        exact hLC hpos ⟨⟨f,he,hf⟩,β⟩
    · rintro ⟨f,β,col⟩ he hf
      have hc : col = Fin.elim0 := Subsingleton.elim _ _
      subst col
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hOPer j ⟨⟨f,he,hf⟩,β⟩)
        (.of_forall fun _ => bot_le) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      letI : Nonempty (Slots f 0) := ⟨.inl ⟨0,hf⟩⟩
      letI : Fact (0 < R*T L) := ⟨mul_pos (stagedScale_pos j) (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
      simp only [dite_eq_left hL]
      exact lintegral_mono fun x => referenceTorus_torusSteinerWeight_mono (R*T L) (hκlt.le.trans hκo') (R • x)
  refine ⟨⟨U,V,Y,?_⟩,O,hOact,fun _ => rfl,?_,?_⟩
  rotate_left
  · constructor
    · change (g = 0 ∧ Yo 0 = 0) ∨ finiteWindowCompensatedPlaneSeedRead D g (Yo 0)
      rcases hOSteps with ⟨hg,hZero⟩ | ⟨hSeed,_⟩
      · exact Or.inl ⟨hg,congrFun hZero 0⟩
      · exact Or.inr hSeed
    · intro orders hfin hp c ha f m β col hf hf₀ hm hcap
      cases m with
      | zero => exact (Nat.lt_irrefl 0 hm).elim
      | succ m => exact hPinnedRead rfl orders hfin hp c ha f (m+1) β col hf hf₀ ⟨hm,hcap⟩
  · intro j
    rcases hOSteps with ⟨rfl,hYo⟩ | ⟨_,hSteps⟩
    · apply routeB_keptOrdinaryStep_zero_of_zeroWords
      · intro q
        change Yo j q = 0
        rw [hYo]
        rfl
      · intro q
        change Yo (j+1) q = 0
        rw [hYo]
        rfl
    · exact hSteps j
  refine ⟨hκ,hκlt,hρ₀,hB,δ,M,hδ,hM,lt_trans hAct ENNReal.ofReal_lt_top,hSmall,?_,?_,?_⟩
  · rintro ⟨f,m,β,col⟩ ⟨hf,hf₀,hm⟩
    cases m with
    | zero =>
      have hc : col = Fin.elim0 := Subsingleton.elim _ _
      subst col
      have hp : (∫⁻ x, referencePlanar_steinerWeight κo x ∂(Yo 0 ⟨f,β,Fin.elim0⟩).variation) ≤
          Mo 0 ⟨f,0,β,Fin.elim0⟩ := by
        simpa only [stagedScale,pow_zero,inv_one,one_smul] using hOY 0 ⟨⟨f,hf,hf₀⟩,β⟩
      simpa only [Y,merge,M,ite_true,pow_zero,inv_one,one_smul] using
        (hPMono hf₀ hκo' _).trans hp
    | succ m =>
      simpa only [Y,merge,M,Nat.succ_ne_zero,ite_false,pow_zero,inv_one,one_smul] using
        (hPMono hf₀ hκm' (Ym f (m+1) β col)).trans (hMY f (m+1) β col hf hf₀ ⟨Nat.succ_pos _,hm⟩)
  · filter_upwards [hJ.eventually hMRows,hORows,hOU 0,hOCut 0,hGuard,
      packet8_fixedShell_eventually_lt_jointStop D 0,eventually_ge_atTop base] with L hML hO hOP hOC hG hStop hL
    intro hpos
    have hPhysical : (J L).val = L := max_eq_right hL
    refine ⟨?_,?_,?_⟩
    · rintro ⟨f,m,β,col⟩ ⟨hf,hf₀,hm⟩
      cases m with
      | zero =>
        have hc : col = Fin.elim0 := Subsingleton.elim _ _
        subst col
        have hp : mass κo L hpos (Uo 0 L ⟨f,β,Fin.elim0⟩) ≤ Mo 0 ⟨f,0,β,Fin.elim0⟩ := by
          simpa only [mass,dite_eq_left hpos,stagedScale,pow_zero,inv_one,one_smul,one_mul] using
            hOP ⟨⟨f,hf,hf₀⟩,β⟩
        simpa only [torusReceivingWordMass,V,merge,M,ite_true,pow_zero,inv_one,one_smul,one_mul] using
          (hTMono hf₀ L hpos hκo' _).trans hp
      | succ m =>
        have hp : mass κm L hpos (Um (J L) f (m+1) β col) ≤ Mm ⟨f,m+1,β,col⟩ := by
          simpa only [mass,hPhysical] using hML.1 f (m+1) β col hf hf₀ ⟨Nat.succ_pos _,hm⟩
        simpa only [torusReceivingWordMass,V,merge,M,Nat.succ_ne_zero,ite_false,pow_zero,inv_one,one_smul,one_mul] using
          (hTMono hf₀ L hpos hκm' _).trans hp
    · filter_upwards [hML.2.1,hO hpos,hG hpos] with N hM hO hG
      constructor
      · rintro ⟨f,m,β,col⟩ ⟨hf,hf₀,hm⟩
        cases m with
        | zero =>
          have hp : mass κo L hpos (u L hpos N 0 ⟨f,β,col⟩) ≤ Mo 0 ⟨f,0,β,col⟩ := by
            simpa only [mass,WordMassAt,torusReceivingWordMass,finiteWindowOrdinaryAsPlaneWords,
              pow_zero,inv_one,one_mul,one_smul] using (hO.2 0 (hStop hpos N)) ⟨f,0,β,col⟩
          simpa only [torusReceivingWordMass,U,merge,w,M,ite_true,pow_zero,inv_one,one_smul,one_mul] using
            (hTMono hf₀ L hpos hκo' _).trans hp
        | succ m =>
          have hp : mass κm L hpos (um (J L) N f (m+1) β col) ≤ Mm ⟨f,m+1,β,col⟩ := by
            simpa only [mass,hPhysical] using hM.1 f (m+1) β col hf hf₀ ⟨Nat.succ_pos _,hm⟩
          simpa only [torusReceivingWordMass,U,merge,w,M,Nat.succ_ne_zero,ite_false,pow_zero,inv_one,one_smul,one_mul] using
            (hTMono hf₀ L hpos hκm' _).trans hp
      · obtain ⟨R,hR,hgR,hVac⟩ := hG.2.1
        have hSide : 1 ≤ t*L :=
          ((inv_le_iff_one_le_mul₀ (show 0 < t from ht)).mp ((le_max_right ..).trans hL)).trans_eq (mul_comm L t)
        refine P267FlatPreparedJetsUpTo.of_markedUVSetwise_and_ordinaryRead (w L hpos N) g cap
          (U (w L hpos N)) a hR hgR hG.1 hVac hSide hG.2.2 ?_ ?_
        · exact ordinarySeed_masked_of_fullTransfer (w L hpos N) g (u L hpos N) (hStop hpos N) hO.1
        · intro n hn hn₂ col
          obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
          have hW : (⟨D,(J L).val,zero_lt_one.trans_le ((le_max_left _ _).trans (J L).property),N⟩ :
              Window) = w L hpos N := by
            dsimp only [w]
            congr
          simpa only [hW,U,merge,w,hPhysical] using hM.2 (n+1) ⟨hn,hn₂⟩ col
    · rintro ⟨f,m,β,col⟩ ⟨hf,hf₀,hm⟩
      cases m with
      | zero =>
        have hc : col = Fin.elim0 := Subsingleton.elim _ _
        subst col
        exact hOC hpos ⟨⟨f,hf,hf₀⟩,β⟩
      | succ m => exact hML.2.2 f (m+1) β col hf hf₀ ⟨Nat.succ_pos _,hm⟩
  · rintro ⟨f,m,β,col⟩ ⟨hf,hf₀,hm⟩
    cases m with
    | zero =>
      have hc : col = Fin.elim0 := Subsingleton.elim _ _
      subst col
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hOPer 0 ⟨⟨f,hf,hf₀⟩,β⟩)
        (.of_forall fun _ => bot_le) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      simpa only [dite_eq_left hL,V,Y,merge,stagedScale,pow_zero,inv_one,one_smul,one_mul,torusReceivingWordMass,mass] using
        hTMono hf₀ L hL (hκlt.le.trans hκo') (Uo 0 L ⟨f,β,Fin.elim0⟩ - Yo 0 ⟨f,β,Fin.elim0⟩)
    | succ m =>
      have h := (hMPer f (m+1) β col hf hf₀ ⟨Nat.succ_pos _,hm⟩).comp hJ
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (.of_forall fun _ => bot_le) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ),eventually_ge_atTop base] with L hpos hL
      have hEq : (J L).val = L := max_eq_right hL
      have hHalf : κ ≤ κm/2 := div_le_div_of_nonneg_right hκm' (by norm_num)
      let X := Um (J L) f (m+1) β col - Ym f (m+1) β col
      have hPosJ : 0 < (J L).val := zero_lt_one.trans_le ((le_max_left _ _).trans (J L).property)
      have hSame : mass (κm/2) (J L).val hPosJ X = mass (κm/2) L hpos X := by
        simp only [mass,hEq]
      change (if hL : 0 < L then _ else 0) ≤ mass (κm/2) (J L).val hPosJ X
      rw [hSame]
      simpa only [dite_eq_left hpos,V,Y,merge,pow_zero,inv_one,one_smul,one_mul,torusReceivingWordMass,mass,X] using
        hTMono hf₀ L hpos hHalf X

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
