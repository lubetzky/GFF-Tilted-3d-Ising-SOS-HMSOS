-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineFirstItem3
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedEndpoint
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedFirstRemainder
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksReadoutChart
import TiltedIsing.Impl.RG.JetKernelTreeFullChartSeries
import Mathlib.Tactic

/-! # The sine prefix seed with the chart's own trim

Only the first fixed-scale trim estimate and validity at scale one
enter the seed of the item 3 proof. The ordered root expansion and
the higher-degree spatial estimate are those of the common chart.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- The actual first shell seeds both the unrestricted and the
initial-tagged remainder sums at `O(δ)`, with the physical endpoint
inserted once and the ratio at shell zero equal to one. -/
theorem KernelChart.sineFirst_remainderMass_of_trim_bound (D : KernelChart) (hD : D.loc = .sine)
    (hTrim : ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ b : ℝ, 1 ≤ b → ∃ C : ℝ, 0 < C ∧ ∀ K : JetKernel D.p,
        let θ := Real.sqrt 2 * κ
        let s := infraredScale D.shell 1
        K.FiniteAt θ b s → (D.rem 1 K).normAt κ b s ≤ ENNReal.ofReal C * K.normAt θ b s) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ (κ : ℝ) (hκ : 0 < κ), κ ≤ κ₀ →
      ∀ b c₁ cΓ : ℝ, 1 ≤ b →
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
      let θ : {x : ℝ // 0 < x} :=
        ⟨Real.sqrt 2 * κ, mul_pos (Real.sqrt_pos.2 (by norm_num)) hκ⟩
      ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
        ∀ ε : ConditionalRGDegreeParameter, ε.val ≤ ε₀ →
          ∀ (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.p)
            (δ : ℝ), 0 ≤ δ → δ ≤ ε.val →
            conditionalRGInfraredEndpointNorm ε D.shell.dStar θ W.kernel ≤ ENNReal.ofReal δ →
            ∀ h : ℕ → JetFlowLocalVector × ℂ, (h 0).2 = 0 →
              let H : Hist 0 := fun i => h i.val
              JetKernelTreeShellControl (D.pair H) θ.val (infraredScale D.shell 0) c₁ cΓ →
              let V : JetKernel D.p := hp ▸ W.toJetKernel
              let out := D.rootOut V h 0
              let R := out.map (D.rem 1)
              let s := infraredScale D.shell 1
              JetKernel.tsum out.term = D.step H V ∧
                (∑' i, (out.term i).normAt θ.val b s) ≤ ENNReal.ofReal (C * δ) ∧
                (∑' i, (R.term i).normAt κ b s) ≤ ENNReal.ofReal (C * δ) ∧
                R.initialMass κ b s ≤ ENNReal.ofReal (C * δ) := by
  obtain ⟨κ₀, hκ₀, htrim⟩ := hTrim
  refine ⟨κ₀, hκ₀, ?_⟩
  intro κ hκ hκcap b c₁ cΓ hb hres θ
  have hbpos : 0 < b := zero_lt_one.trans_le hb
  obtain ⟨C₀, hC₀, hin⟩ := D.sineInitialInput_mass_of_endpoint hD θ b hb
  obtain ⟨T, hT, htrim⟩ := htrim κ hκ hκcap b hb
  let L := 6 + 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
  have hself : 0 ≤ jetKernelOneStepSelfConstant := by
    have hm := jetKernelOneStep_le_self_constant 0
    norm_num at hm
    linarith
  have hL : 0 < L := by dsimp only [L]; positivity
  let M := max 1 ((c₁ / cΓ) * C₀)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨min b⁻¹ M⁻¹, (1 + T) * (L * C₀), lt_min (inv_pos.mpr hbpos) (inv_pos.mpr hM),
    by positivity, ?_⟩
  intro ε hε W hp δ hδ hδε hW h hz H P V out R s
  have hbε : b ≤ ε.val⁻¹ :=
    (le_inv_comm₀ hbpos ε.property.1).mpr (hε.trans (min_le_left _ _))
  have hsmall : (c₁ / cΓ) * (C₀ * δ) ≤ 1 := by
    have hδM := hδε.trans (hε.trans (min_le_right _ _))
    rw [← mul_assoc]
    exact (mul_le_mul (le_max_right _ _) hδM hδ hM.le).trans_eq (mul_inv_cancel₀ hM.ne')
  let r := D.rootInput H (D.initialRoots V)
  have hin' := hin ε hbε W hp δ hδ hW H hz
  obtain ⟨hsum, hmass⟩ := D.preparedFamilyRootMajorant_of_shellControl H V r P hbpos hres
    (mul_nonneg hC₀.le hδ) (D.initialRootInput_tsum V H) hin' hsmall
  rw [← infraredScale_succ D.shell 0] at hmass
  have hout : (∑' i, (out.term i).normAt θ.val b s) ≤ ENNReal.ofReal (L * (C₀ * δ)) := hmass
  have hR : (∑' i, (R.term i).normAt κ b s) ≤ ENNReal.ofReal ((T * (L * C₀)) * δ) := by
    calc
      _ ≤ ∑' i, ENNReal.ofReal T * (out.term i).normAt θ.val b s := by
        apply ENNReal.tsum_le_tsum
        intro i
        exact htrim (out.term i) ((ENNReal.le_tsum i).trans_lt (hout.trans_lt ENNReal.ofReal_lt_top))
      _ ≤ ENNReal.ofReal T * ENNReal.ofReal (L * (C₀ * δ)) := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_right hout _
      _ = _ := by rw [← ENNReal.ofReal_mul hT.le]; congr 1; ring
  have hR' : (∑' i, (R.term i).normAt κ b s) ≤ ENNReal.ofReal (((1 + T) * (L * C₀)) * δ) :=
    hR.trans (ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg (mul_nonneg hL.le hC₀.le) hδ]))
  refine ⟨hsum, hout.trans (ENNReal.ofReal_le_ofReal ?_), hR',
    (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans hR'⟩
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hT.le hL.le) hC₀.le) hδ]

/-- The actual remainder of the first sine shell seeds the joined
incoming budget at the next shell. The initial-tagged subfamily has
the same bound with the first memory factor included in its constant. -/
theorem KernelChart.sineFirst_joinedRemainderMass_of_trim_bound
    (D : KernelChart) (hD : D.loc = .sine)
    (hTrim : ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ b : ℝ, 1 ≤ b → ∃ C : ℝ, 0 < C ∧ ∀ K : JetKernel D.p,
        let θ := Real.sqrt 2 * κ
        let s := infraredScale D.shell 1
        K.FiniteAt θ b s → (D.rem 1 K).normAt κ b s ≤ ENNReal.ofReal C * K.normAt θ b s) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ (κ : ℝ) (hκ : 0 < κ), κ ≤ cap →
      ∀ b c₁ cΓ : ℝ, 1 ≤ b →
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
      let θ : {x : ℝ // 0 < x} :=
        ⟨Real.sqrt 2 * κ, mul_pos (Real.sqrt_pos.2 (by norm_num)) hκ⟩
      ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
        ∀ ε : ConditionalRGDegreeParameter, ε.val ≤ ε₀ →
          ∀ (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.p)
            (δ : ℝ), 0 ≤ δ → δ ≤ ε.val →
            conditionalRGInfraredEndpointNorm ε D.shell.dStar θ W.kernel ≤ ENNReal.ofReal δ →
            ∀ h : ℕ → JetFlowLocalVector × ℂ, (h 0).2 = 0 →
              let H : Hist 0 := fun i => h i.val
              JetKernelTreeShellControl (D.pair H) θ.val (infraredScale D.shell 0) c₁ cΓ →
              let V : JetKernel D.p := hp ▸ W.toJetKernel
              let O := D.rootOut V h 0
              let R := O.map (D.rem 1)
              let t := infraredScale D.shell 1
              (∑' i, wickJoinedNormAt (R.term i) κ b t) ≤ ENNReal.ofReal (C * δ) ∧
                (∑' i : {i : R.Ix // R.initialR i = true},
                  wickJoinedNormAt (R.term i.val) κ b t) ≤ ENNReal.ofReal (C * δ * memory (3 / 4) 1 0) := by
  obtain ⟨cap, hcap, htrim⟩ := D.sineFirst_remainderMass_of_trim_bound hD hTrim
  refine ⟨cap, hcap, ?_⟩
  intro κ hκ hκcap b c₁ cΓ hb hres θ
  obtain ⟨e₁, C₁, he₁, hC₁, htrim⟩ := htrim κ hκ hκcap b c₁ cΓ hb hres
  obtain ⟨e₂, C₂, he₂, hC₂, hcontract⟩ :=
    D.sineFirst_contracted_joinedHighMass_of_endpoint hD κ hκ b c₁ cΓ hb hres
  obtain ⟨C₃, hC₃, hcarry⟩ := D.sineFirst_carry_joinedHighMass_of_endpoint hD θ b hb
  let m := memory (3 / 4) 1 0
  have hm : 0 < m := Real.rpow_pos_of_pos (by norm_num) _
  have hm₁ : m ≤ 1 := by
    unfold m memory
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  let C := (C₁ + (C₃ + C₂)) / m
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨min e₁ (min e₂ b⁻¹), C, lt_min he₁ (lt_min he₂ (inv_pos.mpr (by linarith))),
    hC, ?_⟩
  intro ε hε W hp δ hδ hδε hW h hz H P V O R t
  have ht : 0 ≤ t := (div_pos D.shell.dStar.property (by positivity)).le
  have hbε : b ≤ ε.val⁻¹ := (le_inv_comm₀ (by linarith) ε.property.1).mpr
    ((hε.trans (min_le_right _ _)).trans (min_le_right _ _))
  have hκθ : κ ≤ θ.val := by
    change κ ≤ Real.sqrt 2 * κ
    exact le_mul_of_one_le_left hκ.le (by norm_num)
  let U := D.rootInput H (D.initialRoots V)
  let I := JetKernelOneStepCanonicalSelfIndex × U.Ix
  let J := (k : ℕ) × JetKernelOneStepColorDatum (k + 2) × (Fin (k + 2) → U.Ix)
  obtain ⟨_, _, hR, _⟩ := htrim ε (hε.trans (min_le_left _ _)) W hp δ hδ hδε hW h hz P
  have hcar : (∑' i, wickJoinedHighMassAt (U.term i) κ b t) ≤ ENNReal.ofReal (C₃ * δ) :=
    (ENNReal.tsum_le_tsum (fun i => wickJoinedHighMassAt_mono_rate (U.term i) hκθ b t ht)).trans
      (hcarry ε hbε W hp δ hδ hW h hz)
  have hcon : (∑' i : I ⊕ J, wickJoinedHighMassAt (O.term (.inr i)) κ b t) ≤
      ENNReal.ofReal (C₂ * δ) :=
    hcontract ε ((hε.trans (min_le_right _ _)).trans (min_le_left _ _)) W hp δ hδ hδε hW h hz P
  have hhigh : (∑' i, wickJoinedHighMassAt (O.term i) κ b t) ≤
      ENNReal.ofReal ((C₃ + C₂) * δ) := by
    change (∑' i : U.Ix ⊕ I ⊕ J, wickJoinedHighMassAt (O.term i) κ b t) ≤ _
    have he : (fun i : U.Ix ⊕ I ⊕ J => wickJoinedHighMassAt (O.term i) κ b t) =
        Sum.elim (fun i => wickJoinedHighMassAt (U.term i) κ b t)
          (fun i => wickJoinedHighMassAt (O.term (.inr i)) κ b t) := by
      funext i
      cases i <;> rfl
    calc
      _ = tsum (Sum.elim (fun i : U.Ix => wickJoinedHighMassAt (U.term i) κ b t)
          (fun i : I ⊕ J => wickJoinedHighMassAt (O.term (.inr i)) κ b t)) := congrArg tsum he
      _ = (∑' i, wickJoinedHighMassAt (U.term i) κ b t) +
          ∑' i : I ⊕ J, wickJoinedHighMassAt (O.term (.inr i)) κ b t :=
        ENNReal.summable.tsum_sum ENNReal.summable
      _ ≤ ENNReal.ofReal ((C₃ + C₂) * δ) := by
        rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
        exact add_le_add hcar hcon

  have hmass : (∑' i, wickJoinedNormAt (R.term i) κ b t) ≤
      ENNReal.ofReal (C * δ * m) := by
    refine (D.sineRem_sum_joinedNormAt_le hD O.term 1 κ b t ht).trans
      ((add_le_add hR hhigh).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp only [C]
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hm.ne']
    ring
  exact ⟨hmass.trans (ENNReal.ofReal_le_ofReal
    (mul_le_of_le_one_right (mul_nonneg hC.le hδ) hm₁)),
    (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans hmass⟩

/-- The sine chart satisfies all seven item 3 clauses at shell zero,
with both absolute masses seeded by the physical endpoint. The initial
spatial reserve also controls the signed readout and fixed trim. -/
theorem KernelChart.sineFirst_item3At_of_trim_bound (D : KernelChart) (hD : D.loc = .sine)
    (hTrim : ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ b : ℝ, 1 ≤ b → ∃ C : ℝ, 0 < C ∧ ∀ K : JetKernel D.p,
        let θ := Real.sqrt 2 * κ
        let s := infraredScale D.shell 1
        K.FiniteAt θ b s → (D.rem 1 K).normAt κ b s ≤ ENNReal.ofReal C * K.normAt θ b s)
    (hValid : @JetSamplingKernel.Valid D.sampler D.shell 1) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ (κ : ℝ) (hκ : 0 < κ), κ ≤ κ₀ →
      ∀ b c₁ cΓ : ℝ, 1 ≤ b →
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
      let θ : {x : ℝ // 0 < x} :=
        ⟨Real.sqrt 2 * κ, mul_pos (Real.sqrt_pos.2 (by norm_num)) hκ⟩
      ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
        ∀ ε : ConditionalRGDegreeParameter, ε.val ≤ ε₀ →
          ∀ (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.p)
            (δ : ℝ), 0 ≤ δ → δ ≤ ε.val →
            conditionalRGInfraredEndpointNorm ε D.shell.dStar θ W.kernel ≤ ENNReal.ofReal δ →
            ∀ h : ℕ → JetFlowLocalVector × ℂ, (h 0).2 = 0 →
              let H : Hist 0 := fun i => h i.val
              JetKernelTreeShellControl (D.pair H) θ.val (infraredScale D.shell 0) c₁ cΓ →
              D.item3At W hp h κ b ε.val δ C 0 := by
  obtain ⟨κ₀, hκ₀, hFirst⟩ := D.sineFirst_remainderMass_of_trim_bound hD hTrim
  refine ⟨κ₀, hκ₀, ?_⟩
  intro κ hκ hκcap b c₁ cΓ hb hres θ
  obtain ⟨ε₀, C, hε₀, hC, hFirst⟩ := hFirst κ hκ hκcap b c₁ cΓ hb hres
  obtain ⟨L, hL, hread⟩ := jetLocalReadout_norm_bound θ.val θ.property
  let M := L * b⁻¹ ^ 2
  let a := memory (3 / 4) 1 0
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have ha₁ : a ≤ 1 := by
    unfold a memory
    apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    norm_num
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  let T := ((1 + M) * C) / a
  have hT : 0 < T := div_pos (mul_pos (by linarith) hC) ha
  have hC' : C ≤ T * a := by
    dsimp only [T]
    rw [div_mul_cancel₀ _ ha.ne']
    nlinarith [mul_nonneg hM hC.le]
  have hMC : M * C ≤ T * a := by
    dsimp only [T]
    rw [div_mul_cancel₀ _ ha.ne']
    nlinarith
  have hTa : T * a ≤ T := mul_le_of_le_one_right hT.le ha₁
  refine ⟨ε₀, T, hε₀, hT, ?_⟩
  intro ε hε W hp δ hδ hδε hW h hz H P
  obtain ⟨hsum, hraw, htrim, htag⟩ := hFirst ε hε W hp δ hδ hδε hW h hz P
  let V : JetKernel D.p := hp ▸ W.toJetKernel
  let O := D.rootOut V h 0
  let s := infraredScale D.shell 1
  let B := D.step H V
  let S (i : O.Ix) := jetFlowLocalEncode ((O.term i).localReadout s)
  change JetKernel.tsum O.term = B at hsum
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hbpos : 0 < b := zero_lt_one.trans_le hb
  have hrawFin : (∑' i, (O.term i).normAt θ.val b s) < ⊤ := hraw.trans_lt ENNReal.ofReal_lt_top
  have htrimFin : (∑' i, (D.rem 1 (O.term i)).normAt κ b s) < ⊤ :=
    htrim.trans_lt ENNReal.ofReal_lt_top
  have hTrimSum : JetKernel.tsum (fun i => D.rem 1 (O.term i)) = D.rem 1 B :=
    (D.sineRem_tsum_of_sum_normAt_lt_top hD O.term 1 θ.val b θ.property hb hValid hrawFin).trans
      (congrArg (D.rem 1) hsum)
  have hReadMass : (∑' i, ENNReal.ofReal ‖S i‖) ≤ ENNReal.ofReal ((M * C) * δ) := by
    calc
      _ ≤ ∑' i, ENNReal.ofReal M * (O.term i).normAt θ.val b s := by
        apply ENNReal.tsum_le_tsum
        intro i
        refine (ENNReal.ofReal_le_ofReal (jetPropagatorMark_encode_norm_le _)).trans ?_
        exact hread D.p (O.term i) b s hb hs ((ENNReal.le_tsum i).trans_lt hrawFin)
      _ ≤ ENNReal.ofReal (M * (C * δ)) := by
        rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul hM]
        exact mul_le_mul_right hraw _
      _ = _ := congrArg ENNReal.ofReal (by dsimp only [M]; ring)
  change (∀ n l x, HasSum (fun i => (O.term i).value n l x) (B.value n l x)) ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n l x
    rw [← hsum]
    exact (jetKernelTree_coefficient_summable_all O.term θ.val b s hbpos hs hrawFin n l x).hasSum
  · intro n l x
    change HasSum (fun i => (D.rem 1 (O.term i)).value n l x) ((D.rem 1 B).value n l x)
    rw [← hTrimSum]
    exact (jetKernelTree_coefficient_summable_all (fun i => D.rem 1 (O.term i))
      κ b s hbpos hs htrimFin n l x).hasSum
  · let Q : JetKernelTreeNormParameters := ⟨θ.val, b, s, hbpos, hs⟩
    let u (i : O.Ix) : JetKernelTreeFullSpace D.p Q :=
      ⟨O.term i, (ENNReal.le_tsum i).trans_lt hrawFin⟩
    have hu : Summable (fun i => ‖u i‖) := ENNReal.summable_toReal hrawFin.ne
    obtain ⟨_, F, _, hF, _⟩ := jetPropagatorMark_readout_clm (p := D.p) Q θ.property hb
    change HasSum S (jetFlowLocalEncode (B.localReadout s))
    rw [← hsum]
    simpa only [hF, jetKernelTreeFullSpace_tsum_val Q u hu] using F.hasSum hu.of_norm.hasSum
  · exact hReadMass.trans (ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_right (hMC.trans hTa) hδ).trans (mul_le_mul_of_nonneg_left hδε hT.le)))
  · refine (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans
      (hReadMass.trans (ENNReal.ofReal_le_ofReal ?_))
    calc
      _ ≤ (T * a) * δ := mul_le_mul_of_nonneg_right hMC hδ
      _ = _ := by change (T * a) * δ = T * δ * a; ring
  · exact htrim.trans (ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_right (hC'.trans hTa) hδ).trans (mul_le_mul_of_nonneg_left hδε hT.le)))
  · refine htag.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ (T * a) * δ := mul_le_mul_of_nonneg_right hC' hδ
      _ = _ := by change (T * a) * δ = T * δ * a; ring

end TiltedIsing.Impl.RG.Packet3
