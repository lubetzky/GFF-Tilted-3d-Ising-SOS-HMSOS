-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedSeedEnvelope
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPhysicalOrdinaryIterated
import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedRowsSeedRead
import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedSuccessorIterated
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput

/-! # The signed prepared occurrence invariant at depth zero -/

public section

open Filter MeasureTheory Set Metric
open scoped ENNReal NNReal Topology SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

private theorem ordinarySeed_masked_of_fullTransfer (w : Window) (g : ℝ)
    (u : ℕ → ∀ q : SectorWord 0, VM q.1 0) (hj : 0 < jointStop w)
    (h : StagedOrdinaryFullTransfer w g u) :
    let c := packet7InitialRadius w.D
    let Q := nativeReceivingLowModeProjection c w.L 0
    let b := basis (irDim c w.L)
    ∀ k, HasSum (fun p : SelectedScalarInputWord => b.coord k
      (Q (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
        Fin.elim0 (u 0 ⟨p.1.val,p.2,Fin.elim0⟩))))
      (b.coord k (Q (gmt20NativeShellInput (packet7C3Parameters w.D) c w.L (zAt w g 0) (ordinary w g 0 w.L)))) := by
  classical
  intro c Q b k
  let a := ∏ l ∈ k, if blockMode l ∈ lowShellModes c w.L 0 then (1 : ℂ) else 0
  have hMask (X : Alg (irDim c w.L)) : b.coord k (Q X) = a * b.coord k X := by
    simp only [Q,b,a,nativeReceivingLowModeProjection_eq,Module.Basis.coord_apply,repr_torus]
  simp_rw [hMask]
  exact ((h 0 hj).2 k).mul_left a

/-- The actual ordinary and marked UV fibres give the depth-zero
occurrence invariant on the same finite-cutoff, cutoff-free and plane
tables. The ordinary price is small before the auxiliary source
weight is chosen. -/
theorem selectedP267MarkedRowsAt_zero_of_flatBeta_and_uvGuards
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData)
    (κmax B Cflat rFlat dZ : ℝ) (hκmax : 0 < κmax) (hB : 0 < B)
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
        ∀ (a : Fin 3 → Bool → ℂ),
        (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
          packet7InitialRadius D ≤ gmt20NativeUVRadius N ∧
          (∃ R : ℝ≥0, 0 < R ∧ ‖(g : ℂ)‖ < R ∧ ∀ u ∈ closedBall (0 : ℂ) R,
            scalarPart (gmt20NativeUVWeight (packet7C3Parameters D) packet7C3UVProfile
              (packet7InitialRadius D) packet7Gaussian u L N) ≠ 0) ∧
          (∀ (F : 𝓢(ReferenceSamplingPlane, ℂ)) (col : Fin 2 → Fin 3),
            ScalarHistoryRegularity (w L hL N) g (packet9BareProfileFourier
              (fun i χ => a (col i) χ • ((L : ℂ) • F)) (packet9InitialDensity D g)) (jointStop (w L hL N))) ∧
          ∀ (J : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)),
            logNormalized (packet9PilotAmplitudeHistory (w L hL N) g J 0 0) = ordinary (w L hL N) g 0 L) →
        P267MarkedRowsAt D g κ κ' ρ B 0 a := by
  classical
  let ε := 1/(4*B)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨ρmin,hρmin,HOrd⟩ := selectedFiniteWindow_physicalOrdinaryIterated_of_flatBeta P D₀
    κmax Cflat rFlat dZ ε hε hκmax hCflat hrFlat hdZ hFlat Z hCut hPeriod hNative
  refine ⟨ρmin,hρmin,?_⟩
  intro ρ hρ
  have hρ₀ := hρmin.trans_le hρ
  obtain ⟨κo,do',hκo,hκocap,hdo,HOrd⟩ := HOrd ρ hρ
  obtain ⟨κm,dm,hκm,hdm,HMark⟩ := selectedFiniteWindowMarkedSeedEnvelope_of_ratioPassages P ρ hρ₀
  let κ' := min κo κm
  let κ := κ'/2
  have hκ' : 0 < κ' := lt_min hκo hκm
  have hκ : 0 < κ := half_pos hκ'
  have hκo' : κ' ≤ κo := min_le_left ..
  have hκm' : κ' ≤ κm := min_le_right ..
  have hκlt : κ < κ' := half_lt_self hκ'
  let d := min (min do' dm) dZ
  refine ⟨κ,κ',d,hκ,hκlt,hκo'.trans hκocap,lt_min (lt_min hdo hdm) hdZ,?_⟩
  intro i g hg D w a hGuard
  have hgo := hg.trans_le ((min_le_left ..).trans (min_le_left ..))
  have hgm := hg.trans_le ((min_le_left ..).trans (min_le_right ..))
  have hgZ := hg.trans_le (min_le_right ..)
  obtain ⟨Mo,u,Uo,Yo,hMo,hOact,hORows,hOCut,hOPer,hOU,hOY⟩ := HOrd i g hgo
  obtain ⟨Mm,um,Um,Ym,hMm,hMact,hMY,hMRows,hMPer⟩ :=
    HMark i g hgm (Z i g 0) (nativeStepRatio D g 0) (hNative i g hgZ 0) (hPeriod i g hgZ 0)
      (hCut i g hgZ 0) a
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
  have hFull : (∑' p, envelopeActivity ρ 1 0 M p) < ⊤ := by
    have hPoint (p : PlaneInputIndex) :
        envelopeActivity ρ 1 0 M p ≤ envelopeActivity ρ 1 0 (Mo 0) p + envelopeActivity ρ 1 0 Mm p := by
      obtain ⟨f,m,β,col⟩ := p
      cases m with
      | zero => simpa only [envelopeActivity,M,ite_true] using
          (show envelopeActivity ρ 1 0 (Mo 0) ⟨f,0,β,col⟩ ≤
            envelopeActivity ρ 1 0 (Mo 0) ⟨f,0,β,col⟩ + envelopeActivity ρ 1 0 Mm ⟨f,0,β,col⟩ from le_self_add)
      | succ m => simpa only [envelopeActivity,M,Nat.succ_ne_zero,ite_false] using
          (show envelopeActivity ρ 1 0 Mm ⟨f,m+1,β,col⟩ ≤
            envelopeActivity ρ 1 0 (Mo 0) ⟨f,m+1,β,col⟩ + envelopeActivity ρ 1 0 Mm ⟨f,m+1,β,col⟩ from le_add_self)
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hPoint) ?_
    rw [ENNReal.tsum_add]
    exact ENNReal.add_lt_top.mpr ⟨lt_trans (hOact 0) ENNReal.ofReal_lt_top,hMact⟩
  have hOrd : (∑' p, envelopeActivity ρ 0 0 M p) < ENNReal.ofReal ε := by
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (fun p => ?_)) (hOact 0)
    obtain ⟨f,m,β,col⟩ := p
    cases m <;> simp [envelopeActivity,M,zero_pow (Nat.succ_ne_zero _)]
  obtain ⟨δ,hδ,hAct⟩ := MarkedSuccessor.exists_sourceWeight_of_small_ordinaryPrice ρ hρ₀.le 0 M
    (ENNReal.ofReal ε) hFull hOrd
  have hSmall : ENNReal.ofReal B*(∑' p, envelopeActivity ρ δ 0 M p) < 1 := by
    refine lt_of_le_of_lt (mul_le_mul' le_rfl hAct.le) ?_
    rw [← ENNReal.ofReal_mul hB.le,← ENNReal.ofReal_one]
    apply (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
    dsimp [ε]
    field_simp
    <;> linarith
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
  refine ⟨hκ,hκlt,hρ₀,hB,δ,M,U,V,Y,hδ,hM,lt_trans hAct ENNReal.ofReal_lt_top,hSmall,?_,?_,?_⟩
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
        refine P267ConservingSectorJetsAt.of_markedUVSetwise_and_ordinaryRead (w L hpos N) g
          (U (w L hpos N)) a hR hgR hG.1 hVac hSide hG.2.2.1 hG.2.2.2 ?_ ?_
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
