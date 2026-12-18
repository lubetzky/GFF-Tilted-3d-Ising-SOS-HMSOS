-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagBirthCornerProbe
public import TiltedIsing.Impl.Reference.NativeColumnSuccessor
public import TiltedIsing.Impl.Reference.PlaneColumnProbe
import TiltedIsing.Impl.Reference.NativeColumnContraction
import TiltedIsing.Impl.Reference.NativeColumnCarry
import TiltedIsing.Impl.Reference.NativeSeedTransfer
import TiltedIsing.Impl.Reference.PositionKineticPriceUniform
import Mathlib.Tactic

/-! # Explicit readout of a native marked successor -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Advance one centered column step, retaining the active volume limit
and the vanishing passive plane contacts from the same finite corner budget. -/
theorem shortLag_selectedPositionColumn_successor_with_passiveContact
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ δ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < δ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let R := ((2 : ℝ)^j)⁻¹
      let T (L : ℝ) := c/2*L
      ‖g‖ < δ → ‖nativeStepRatio D g j‖ ≤ 1/201 → ‖nativeStepRatio D g (j+1)‖ ≤ 1/201 →
      ∀ κ ρ : ℝ, 0 < κ → κ ≤ κ₀ → 20*Real.sqrt Γ ≤ ρ →
      ∀ {I : Fin 2 → Type} (labels : NativePositionWordLabels I)
        (U : ℝ → NativePositionWords labels) (V : NativePositionPlaneWords labels κ ρ R)
        (x : ∀ L, Alg (irDim c L)),
      (∀ m l k, (labels.directions m l k).length ≤ 2) →
      (nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R
        (labels.directions 0) (V 0).val).toReal < 1/(4*θ) →
      (∀ m, Tendsto (fun L => nativeJetFamilyMassAt (labels.degree m) (T L) κ ρ R R
        (labels.directions m) (U L m - (V m).val)) atTop (𝓝 0)) →
      (∀ᶠ L in atTop, ∀ hL : 0 < L,
        let X := nativePositionTorusTrackTarget D g 1 0 j L 0
        let y := nativeReceivingRemainder D g w L j (x L)
        let Q := nativeReceivingLowModeProjection c L j
        let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
        haveI : Fact (0 < T L) := ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) hL⟩
        (j = 0 ∨ ∀ l, ¬ NativePositionIrrelevantLabel labels 1 l →
          ∃ z, U L 1 l = VectorMeasure.dirac 0 z) ∧
        parityMap _ (x L) = x L ∧ (∀ z, nativeOrdinaryTranslate c L (T L) z (x L) = x L) ∧
        nativeChargeMap c L y = y ∧
        packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hL y = (Complex.I * ((w : ℤ) : ℂ)) • y ∧
        (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
          packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) ∧
        (∀ k < j, nativeReceivingVacuum D g L k ≠ 0) ∧
        Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L j)
          (substitute X) n)‖) ∧
        ∀ (m : Fin 2) v, HasSum (fun l => (basis _).coord v (Q (nativeSuccessorPairedJetWord c L (T L) a
          (labels.colors m l) (labels.directions m l) (U L m l))))
          ((basis _).coord v (Q (if m = 0 then X else x L)))) →
      let next := nativePositionShellWordLabels labels nativePositionLocalWordLabels
      let plane : ∀ l, VectorMeasure ((Fin (next.degree 1 l) ⊕ Fin 1) → ℝ × ℝ) ℂ :=
        nativePositionShellRowsP labels nativePositionLocalWordLabels D g j
        (fun m => (V m).val) (fun _ _ => 0) 1
      Tendsto (fun L => nativeOutgoingProbe D g w L (j+1)
        (nativeReceivingTransfer D g L j (x L))) atTop
        (𝓝 (nativePositionPlaneMarkedTaylorContact labels D g j (fun m => (V m).val)
          (nativePositionLocalPairColors (decide (w = 1))) / nativeSourceUnitAtomAmplitude D g (j+1))) ∧
      (∀ v : ℤˣ, v ≠ w →
        nativePositionPlaneMarkedTaylorContact labels D g j (fun m => (V m).val)
          (nativePositionLocalPairColors (decide (v = 1))) = 0) ∧
      ∃ u : ℝ → ∀ l, VectorMeasure ((Fin (next.degree 1 l) ⊕ Fin 1) → ℝ × ℝ) ℂ,
        nativeJetPlaneFamilyMass (next.degree 1) κ ρ (R/2) (R/2) (next.directions 1) plane < ⊤ ∧
        Tendsto (fun L => nativeJetFamilyMassAt (next.degree 1) (T L) κ ρ (R/2) (R/2)
          (next.directions 1) (u L - plane)) atTop (𝓝 0) ∧
        ∀ᶠ L in atTop, ∀ hL : 0 < L,
          let Q := nativeReceivingLowModeProjection c L (j+1)
          let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
          haveI : Fact (0 < T L) := ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) hL⟩
          (∀ l, ¬ NativePositionIrrelevantLabel next 1 l → ∃ z, u L l = VectorMeasure.dirac 0 z) ∧
          ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ z, read (Q z) = read z) →
          HasSum (fun l => read (nativeSuccessorPairedJetWord c L (T L) a
            (next.colors 1 l) (next.directions 1 l) (u L l)))
            (read (Q (nativeReceivingRemainder D g w L j (x L)))) := by
  obtain ⟨θs, Γs, κs, hs, hGs, hκs, hLimits⟩ :=
    selectedPositionColumn_stepLimits_of_comparison_and_cornerBudget P
  obtain ⟨θf, Γf, κf, δ, hf, hGf, hκf, hδ, hFinite⟩ :=
    selectedPositionColumn_centeredReads_and_cornerMass_of_noncontact P
  obtain ⟨θn, Γn, κn, hn, hGn, hκn, hNoncontact⟩ :=
    selectedPositionTorusColumn_noncontact_mass_le_of_inputs P
  obtain ⟨θp, Γp, κp, hp, hGp, hκp, hPlane⟩ := selectedPositionPlaneColumn_mass_lt_top_of_activity P
  obtain ⟨θc, Γc, κc, hc, hGc, hκc, hProbe⟩ :=
    selectedPositionColumn_planeProbe_of_comparison_and_cornerBudget P
  obtain ⟨θb, Γb, κb, hb, hGb, hκb, hPassive⟩ :=
    shortLag_planePassiveContact_eq_zero_of_comparison_and_cornerBudget P
  let θ := max θs (max θf (max θn (max θp (max θc θb))))
  let Γ := max Γs (max Γf (max Γn (max Γp (max Γc Γb))))
  let cap := min κs (min κf (min κn (min κp (min κc κb))))
  have hθ : 0 < θ := hs.trans_le (le_max_left ..)
  have hΓ : 1 ≤ Γ := hGs.trans (le_max_left ..)
  refine ⟨θ, Γ, cap, δ, hθ, hΓ, lt_min hκs (lt_min hκf (lt_min hκn (lt_min hκp (lt_min hκc hκb)))), hδ, ?_⟩
  intro i g w j D c R T hg hz hz' κ ρ hκ hcap hρ I labels U V x hDirs hOrd hCmp hIncoming next plane
  have hρpos : 0 < ρ := (mul_pos (by norm_num) (Real.sqrt_pos.2 (zero_lt_one.trans_le hΓ))).trans_le hρ
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hIn : ‖(nativeDivisor D g j)⁻¹‖ ≤ 17/16 :=
    (nativeDivisor_inv_norm_le_of_smallStepRatio D g j hz).trans (by norm_num)
  have hOut : ‖(nativeDivisor D g (j+1))⁻¹‖ ≤ 17/16 :=
    (nativeDivisor_inv_norm_le_of_smallStepRatio D g (j+1) hz').trans (by norm_num)
  have hζ := nativeDivisor_ne_zero_of_stepRatio_le D g (j+1) (hz'.trans (by norm_num))
  have hWidth {G : ℝ} (hG : G ≤ Γ) : 20 * Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num)).trans hρ
  let M (m : Fin 2) := nativeJetPlaneFamilyMass (labels.degree m) κ ρ R R
    (labels.directions m) (V m).val
  have hM (m : Fin 2) : M m < ⊤ := (V m).property
  have hθ₀ {t : ℝ} (ht : 0 < t) (hle : t ≤ θ) :
      (M 0).toReal < 1/(4*t) :=
    hOrd.trans_le (one_div_le_one_div_of_le (by positivity) (by gcongr))
  let E := 1/(2*θ)
  let B := M 1 + 1
  have hB : B < ⊤ := ENNReal.add_lt_top.mpr ⟨hM 1, ENNReal.one_lt_top⟩
  have hE : 0 < E := by dsimp [E]; positivity
  have hOrdE : (M 0).toReal < E :=
    hOrd.trans (one_div_lt_one_div_of_lt (by positivity) (by linarith only [hθ]))
  have hE' : M 0 < ENNReal.ofReal E := by
    rw [← ENNReal.ofReal_toReal (hM 0).ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hE).mpr hOrdE
  have hMassAt (m : Fin 2) {e : ℝ≥0∞} (he : 0 < e) :=
    nativeJetFamilyMassAt_price_eventually_le_of_comparison (labels.degree m) (labels.even m)
      (fun l => ⟨.inl ⟨0, labels.positive m l⟩⟩) (labels.directions m) T κ ρ ρ R
      hκ.le hρpos.le le_rfl (fun L => U L m) (V m).val (hCmp m) e he
  have hBound₀ : ∀ᶠ L in atTop, nativeJetFamilyMassAt (labels.degree 0) (T L) κ ρ R R
      (labels.directions 0) (U L 0) ≤ ENNReal.ofReal E := by
    let ε := E - (M 0).toReal
    have hε : 0 < ε :=
      sub_pos.mpr hOrdE
    refine (hMassAt 0 (ENNReal.ofReal_pos.mpr hε)).mono fun L hL => hL.trans_eq ?_
    change M 0 + ENNReal.ofReal ε = ENNReal.ofReal E
    rw [← ENNReal.ofReal_toReal (hM 0).ne, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le]
    congr 1
    dsimp only [ε]
    ring
  have hBound₁ := hMassAt 1 (by simp : 0 < (1 : ℝ≥0∞))
  have hSmall {t : ℝ} (ht : 0 < t) (htθ : t ≤ θ) : ENNReal.ofReal t * ENNReal.ofReal E ≤ 1/2 := by
    rw [← ENNReal.ofReal_mul ht.le, ← show ENNReal.ofReal (1/2 : ℝ) = 1/2 by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [E]
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith only [htθ]
  let S := {L : ℝ // 0 < L}
  let l := comap (Subtype.val : S → ℝ) atTop
  let rows (L : S) :=
    haveI : Fact (0 < T L.val) := ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) L.property⟩
    haveI : Fact (0 < R*T L.val) := ⟨mul_pos hR Fact.out⟩
    nativePositionColumnRowsT labels D g w j L.val (U L.val) (x L.val) 1
  let mass (L : S) (a : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1) :=
    haveI : Fact (0 < (R/2)*T L.val) :=
      ⟨mul_pos (half_pos hR) (mul_pos (half_pos (packet7InitialRadius_pos D)) L.property)⟩
    nativeJetMass (T L.val) κ ρ (R/2) (R/2) (next.directions 1 a) (rows L a)
  let N (L : S) := ∑' a : {a : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 //
    ∀ b : NativePositionLocalLabel 1, a ≠ .contact b}, mass L a.val
  let cost := nativePositionTorusTrimCost κ
  let C := ((if j = 0 then 32 * ENNReal.ofReal cost else 51/100) +
    ENNReal.ofReal (512*Γn/(24/25*ρ)^2 * cost) +
    ENNReal.ofReal (64*cost*θn) * ENNReal.ofReal E) * B
  have hC : C < ⊤ := by
    unfold C
    apply ENNReal.mul_lt_top _ hB
    refine ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨?_, ENNReal.ofReal_lt_top⟩,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
    split
    · exact ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top
    · exact ENNReal.div_lt_top (by norm_num) (by norm_num)
  have hIndex : Tendsto (Subtype.val : S → ℝ) l atTop := tendsto_comap
  have hSides := eventually_nativeColumn_cornerGuards D j (show (0 : ℝ) < 1 by norm_num)
  have hFin :
      ∀ᶠ L : S in l, N L ≤ C ∧
        (∑' a, mass L a) ≤ (1 + ENNReal.ofReal (12 * (Real.pi / (T L.val * (R/2))))) * N L ∧
        let Q := nativeReceivingLowModeProjection c L.val (j+1)
        let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
        haveI : Fact (0 < T L.val) :=
          ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) L.property⟩
        ∀ read : Alg (irDim c L.val) →ₗ[ℂ] ℂ, (∀ z, read (Q z) = read z) →
          HasSum (fun l => read (nativeSuccessorPairedJetWord c L.val (T L.val) a
            (next.colors 1 l) (next.directions 1 l) (rows L l)))
            (read (Q (nativeReceivingRemainder D g w L.val j (x L.val)))) := by
    as_aux_lemma =>
      filter_upwards [hIndex.eventually hSides, hIndex.eventually hIncoming,
        hIndex.eventually hBound₀, hIndex.eventually hBound₁] with L hSide hData h0 h1
      have hT : 0 < T L := mul_pos (half_pos (packet7InitialRadius_pos D)) L.property
      have hRT := mul_pos hR hT
      let : Fact (0 < T L) := ⟨hT⟩
      let : Fact (0 < R*T L) := ⟨hRT⟩
      let : Fact (0 < (R/2)*T L) := ⟨mul_pos (half_pos hR) hT⟩
      obtain ⟨hAtom,hParity,hTranslate,hCharge,hTurn,hUV,hVac,hLog,hReads⟩ := hData L.property
      have hSide' : 1 ≤ T L := by
        have hRle : R ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
        exact hSide.2.1.le.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hRle hT.le)
      let massIn (m : Fin 2) := nativeJetFamilyMass (labels.degree m) (T L) κ ρ R R
        (labels.directions m) (U L m)
      have hb0 : massIn 0 ≤ ENNReal.ofReal E := by
        simpa only [nativeJetFamilyMassAt, dite_eq_left hRT] using h0
      have hb1 : massIn 1 ≤ B := by
        simpa only [nativeJetFamilyMassAt, dite_eq_left hRT] using h1
      have hm (m : Fin 2) : massIn m < ⊤ := by
        fin_cases m
        · exact hb0.trans_lt ENNReal.ofReal_lt_top
        · exact hb1.trans_lt hB
      let A := (24/25 : ℝ)*ρ
      let p₀ := nativeJetFamilyMass (labels.degree 0) (T L) κ A R R (labels.directions 0) (U L 0)
      have hPrice : p₀ ≤ ENNReal.ofReal E := by
        have h := nativePosition_scaledInputFamilyMass_le_of_degreeReserve (labels.degree 0)
          (labels.even 0) (labels.directions 0) (T L) κ R A ρ (by dsimp [A]; positivity)
          (1 : ℂ) (by simp only [norm_one, Real.sqrt_one, mul_one, A]; linarith only [hρpos])
          (U L 0)
        exact (by simpa only [one_pow, one_smul] using h : p₀ ≤ massIn 0).trans hb0
      have hN : N L ≤ C := by
        have hWin (m a) := lintegral_torusSteinerWeight_lt_top_of_familyMass (labels.degree m)
          (T L) κ ρ R hρpos hR (labels.directions m) (U L m) (hm m) a
        have h := hNoncontact i g j hz L.property κ ρ hκ
          (hcap.trans (by dsimp [cap]; simp)) hρpos (hWidth (by dsimp [Γ]; simp))
          hSide.2.1 labels nativePositionLocalWordLabels (U L) (fun _ _ => 0)
          hDirs hAtom hWin ((mul_le_mul' le_rfl hPrice).trans (hSmall hn (by dsimp [θ]; simp)))
        let raw := nativePositionShellRowsT labels nativePositionLocalWordLabels D g j L.val
          (U L.val) (fun _ _ => 0)
        let rawMass (a : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1) :=
          nativeJetMass (T L.val) κ ρ (R/2) (R/2) (next.directions 1 a) (raw 1 a)
        have hEq : N L = ∑' a : {a : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 //
            ∀ b : NativePositionLocalLabel 1, a ≠ .contact b}, rawMass a.val := by
          apply tsum_congr
          intro a
          dsimp only [mass, rows, rawMass, raw]
          rw [nativePositionColumnRowsT_eq_shellRowsT_of_noncontact labels D g w j L.val
            (U L.val) (x L.val) (fun _ _ => 0) a.val a.property]
        let rate : ℝ≥0∞ := if j = 0 then 32 * ENNReal.ofReal cost else 51/100
        have hRaw : N L ≤ (rate + ENNReal.ofReal (512*Γn/A^2 * cost) +
            ENNReal.ofReal (64*cost*θn) * p₀) * massIn 1 := hEq.trans_le h
        exact hRaw.trans (mul_le_mul' (add_le_add le_rfl (mul_le_mul' le_rfl hPrice)) hb1)
      have hη : Real.pi / (T L * (R/2)) ≤ 1 := by
        apply (div_le_one (mul_pos hT (half_pos hR))).mpr
        have h := (div_le_iff₀ hT).mp hSide.2.2.2
        simpa only [one_mul, mul_comm] using h
      have hStep := @hFinite i g w j hg hz hz' L.val L.property
        inferInstance inferInstance inferInstance κ ρ hκ
        (hcap.trans (by dsimp [cap]; simp)) hρpos (hWidth (by dsimp [Γ]; simp))
        hSide' I labels (U L) (x L) hDirs hm
        ((mul_le_mul' le_rfl hb0).trans (hSmall hf (by dsimp [θ]; simp)))
        hParity hTranslate hUV hVac hLog hReads (hN.trans_lt hC) hSide.2.2.1 hη hCharge hTurn
      exact ⟨hN, hStep.2.2, hStep.2.1⟩
  have hLim := hLimits i g w j (hz.trans (by norm_num)) hζ hIn hOut κ ρ hκ
    (hcap.trans (min_le_left ..)) (hWidth (le_max_left ..)) labels hDirs U V
    (hθ₀ hs (le_max_left ..)) hCmp x hC.ne (hFin.mono fun _ hL => ⟨hL.1, hL.2.1⟩)
  have hCmp' := hLim.2
  have hv := hProbe i g w j (hz.trans (by norm_num)) hζ hIn hOut κ ρ hκ
    (hcap.trans (by dsimp [cap]; simp)) (hWidth (by dsimp [Γ]; simp)) labels hDirs U V
    (hθ₀ hc (by dsimp [θ]; simp)) hCmp x hC.ne (hFin.mono fun _ hL => ⟨hL.1, hL.2.1⟩)
  let u (L : ℝ) := if hL : 0 < L then rows ⟨L,hL⟩ else 0
  have hPassiveAt := hPassive i g w j (hz.trans (by norm_num)) hζ hIn hOut κ ρ hκ
    (hcap.trans (by dsimp [cap]; simp)) (hWidth (by dsimp [Γ]; simp)) labels hDirs U V
    (hθ₀ hb (by dsimp [θ]; simp)) hCmp x hC.ne (hFin.mono fun _ hL => ⟨hL.1, hL.2.1⟩)
  refine ⟨hv, hPassiveAt, u, ?_, ?_, ?_⟩
  · exact hPlane i g j (hz.trans (by norm_num)) hIn κ ρ hκ
      (hcap.trans (by dsimp [cap]; simp)) hρpos
      (show 16*Real.sqrt Γp ≤ ρ from le_trans
        (by gcongr; norm_num) (hWidth (by dsimp [Γ]; simp))) labels V hDirs
      ((mul_le_mul' le_rfl (hE'.le)).trans (hSmall hp (by dsimp [θ]; simp)))
  · apply nativeJetFamilyMassAt_tendsto_of_positivePeriods (next.degree 1) T κ ρ (R/2) (R/2)
      (fun L hL => mul_pos (half_pos hR) (mul_pos (half_pos (packet7InitialRadius_pos D)) hL))
    exact hCmp'.congr fun L => by
      simp only [u, dite_eq_left L.property, nativeJetFamilyMass]
      rfl
  · have hm : map (Subtype.val : S → ℝ) l = atTop := by
      dsimp only [l, S]
      rw [Filter.map_comap, Subtype.range_coe_subtype, inf_eq_left, le_principal_iff]
      exact Ioi_mem_atTop 0
    rw [← hm, eventually_map]
    filter_upwards [hFin] with L hL
    intro hp
    have hT : 0 < T L := mul_pos (half_pos (packet7InitialRadius_pos D)) L.property
    let : Fact (0 < T L) := ⟨hT⟩
    let : Fact (0 < R*T L) := ⟨mul_pos hR hT⟩
    refine ⟨fun a ha => ?_, ?_⟩
    · simpa only [u, dite_eq_left hp, rows] using nativePositionColumnRowsT_dirac_of_relevant
        labels D g w j L.val (U L.val) (x L.val) a ha
    · simpa only [u, dite_eq_left hp, rows] using hL.2.2

end TiltedIsing.Impl.Reference.Packet7R1
