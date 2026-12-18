-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessFirstStepMarginAll
public import TiltedIsing.Impl.RG.TorusFirstTreesActualChartBudgets
import Mathlib.Tactic

/-! # The chart budgets with the all-fat margin and the ordinary envelope exposed

`witnessFirstStep_chartRootedBudgetsAll_radius_of_externalInputs` is the `torusFirstTrees_chartRootedBudgets_indexed_radius_of_externalInputs` (copied verbatim, the cutoff
taken from `witnessFirstStep_fatChartMarginAll_radius_of_externalInputs`, i.e. by the same
construction) with two more conjuncts at the SAME cutoff and Gram constants: the ordinary chart
envelope `‖z‖ L^{2|P|}` for every Gram representation and every coefficient, and the selected fat
chart of every `(ε, R)`-fat pattern with activity at most `e^{-(p/2)|P|}` for every coefficient of
modulus at most `e^{(p/32)·2|P|}`, at every exponent `q ≤ a` (the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Proposition 5.46 [`prop:witness-first-integration`]).
-/

public section
namespace TiltedIsing.Impl.Transfer

open Classical Filter Lozenge Dimers TiltedIsing.Impl.RG
open scoped ENNReal Topology

theorem witnessFirstStep_chartRootedBudgetsAll_radius_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (family : TemperatureIndexedFamily Ξ)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (w : LiquidHoneycombWeights) (c : ℝ) (hc : 0 ≤ c) (dcap : ℝ) (hdcap : 0 < dcap) :
    ∃ (cutoff : TorusFirstStepCutoff) (a ρ₀ u Cg L Kthin Kfat : ℝ),
      cutoff.cutoff.weights = w ∧ cutoff.profile = firstParametersProfile ∧ 0 < a ∧ a ≤ 1 ∧ 0 < ρ₀ ∧ 1 ≤ L ∧
      0 < u ∧ 0 < Cg ∧ 0 < Kthin ∧ 0 < Kfat ∧
      6 * cutoff.cutoff.d.1 < ‖liquidRootPlus w - liquidRootMinus w‖ ∧ cutoff.cutoff.d.1 ≤ dcap ∧
      (∀ (T : RGTorusShape) (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
        ∀ W B, TorusFirstStepCorrectGramRepresentation cutoff.cutoff
          (torusFirstStepModePeriodLattice T) (torusFirstStepOrientationCharacter y)⁻¹ Cg u W B →
        ∀ q : ℝ, 0 ≤ q → q ≤ a → ∀ (P : RGTorusPattern T) (z : ℂ),
          (TorusFirstTreesInputChart.ordinary P).activity cutoff y q (c * Real.exp q) z W B ≤
            ‖z‖ * L ^ (2 * rgTorusPatternSize P)) ∧
      (∀ H : ℝ, 0 < H → ∃ ε₀ R₀ : {x : ℝ // 0 < x}, ∀ ε R : {x : ℝ // 0 < x},
        ε.1 ≤ ε₀.1 → R₀.1 ≤ R.1 → ∃ N₀ : ℕ, ∀ T : RGTorusShape, rgTorusShapeNorm T ≤ H →
          N₀ ≤ T.scale → ∀ P : RGTorusPattern T, rgIsFatTorusPattern T P ε R →
            ∃ ch : TorusFirstTreesInputChart P,
              (∀ y : Fin 3 → ℂ, y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 → (ch.patchMatrix w y).det ≠ 0) ∧
              ∀ y : Fin 3 → ℂ, y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
              ∀ W B, TorusFirstStepCorrectGramRepresentation cutoff.cutoff
                (torusFirstStepModePeriodLattice T) (torusFirstStepOrientationCharacter y)⁻¹ Cg u W B →
              ∀ q : ℝ, 0 ≤ q → q ≤ a → ∀ coef : ℂ,
                ‖coef‖ ≤ Real.exp ((freeDimerPressure w / 32) * (2 * (rgTorusPatternSize P : ℝ))) →
                ch.activity cutoff y q (c * Real.exp q) coef W B ≤
                  Real.exp (-(freeDimerPressure w / 2) * rgTorusPatternSize P)) ∧
      ∀ᶠ β : ℝ in atTop, let D := family.slice β
        ∀ hβ : β ∈ D.betaRange, ∃ N₀ : ℕ,
        ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange),
          ∃ C : RGCoefficientSplitCertificate D β hβ ξ hξ,
          ∀ (T : RGTorusShape) (hT : T ∈ D.tori), N₀ ≤ T.scale →
          ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
          ∀ (A : RGTorusEdgeOrbit T → ℂ), (∀ e, ‖A e‖ ≤ ρ₀) →
          let Γm := torusFirstStepModePeriodLattice T
          let τ := (torusFirstStepOrientationCharacter y)⁻¹
          ∃ W B, TorusFirstStepCorrectGramRepresentation cutoff.cutoff Γm τ Cg u W B ∧
          ∃ fatChart : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P,
            (∀ P, ((fatChart P).patchMatrix w y).det ≠ 0) ∧
            ∀ q : ℝ, 0 ≤ q → q ≤ a →
              let ordinary (P : RGTorusPattern T) := TorusFirstTreesInputChart.ordinary P
              let thinCoef P := rgTorusLabelledThinCoefficient D β hβ ξ hξ hT C w y P *
                rgTorusPatternSourceMultiplier P A
              let fatCoef P := rgTorusLabelledFatCoefficient D β hβ ξ hξ hT C w y P *
                rgTorusPatternSourceMultiplier P A
              let thin P := ENNReal.ofReal ((ordinary P).activity cutoff y q (c * Real.exp q) (thinCoef P) W B)
              let fat P := ENNReal.ofReal ((fatChart P).activity cutoff y q (c * Real.exp q) (fatCoef P) W B)
              let v := ENNReal.ofReal (freeDimerPressure w / 16)
              (∀ (P : RGTorusPattern T) (z : ℂ), (ordinary P).activity cutoff y q
                (c * Real.exp q) z W B ≤ ‖z‖ * L^(2*rgTorusPatternSize P)) ∧
              (∀ root : QuotientHexVertex (rgPeriodLattice T.basis),
                (∑' P, if root ∈ rgTorusPatternSupport P then
                  thin P * TiltedIsing.Impl.rootedTreeExpWeight v (rgTorusPatternSupport P) else 0) ≤
                  ENNReal.ofReal (Kthin * Real.exp (-family.c₀ * Real.rpow β (2/5))) ∧
                (∑' P, if root ∈ rgTorusPatternSupport P then
                  fat P * TiltedIsing.Impl.rootedTreeExpWeight v (rgTorusPatternSupport P) else 0) ≤
                  ENNReal.ofReal (Kfat * Real.exp (-(3*freeDimerPressure w/32)*D.fatSize β))) := by
  let p := freeDimerPressure w
  have hp : 0 < p := (fatPatternPositivePressure w).2
  let c' := c * Real.exp 1
  have hc' : 0 ≤ c' := by dsimp [c']; positivity
  obtain ⟨cutoff, aFat, ρ, u, Cg, hw, hprofile, haFat, hρ, hu, hCg, hsep, hcap, hgram, hgen,
      hmargin⟩ :=
    witnessFirstStep_fatChartMarginAll_radius_of_externalInputs family hparity hexistence w c'
      hc' dcap hdcap
  obtain ⟨aThin, L, haThin, hL, hordinary⟩ := torusFirstTrees_ordinaryChartEnvelope_uniform cutoff Cg u c' hc'
  let a := min (min aFat aThin) 1
  have ha : 0 < a := lt_min (lt_min haFat haThin) zero_lt_one
  have haFat' : a ≤ aFat := (min_le_left _ _).trans (min_le_left _ _)
  have haThin' : a ≤ aThin := (min_le_left _ _).trans (min_le_right _ _)
  have ha₁ : a ≤ 1 := min_le_right _ _
  let L₀ := L * Real.exp ρ
  have hL₀ : 1 ≤ L₀ := by
    simpa using mul_le_mul hL (Real.one_le_exp hρ.le) zero_le_one (zero_le_one.trans hL)
  obtain ⟨Kt, hKt, hthin⟩ := torusFirstTrees_thinRootedSum_expBound_indexed family L₀ (p/16) hL₀ (by positivity)
  obtain ⟨Kf, hKf, hfat⟩ := torusFirstTrees_fatRootedSum_expBound_indexed_of_sizeEnvelope family
    (p/2) (p/16) (by positivity) (by positivity) (by linarith)
  refine ⟨cutoff, a, ρ, u, Cg, L, Kt, Kf, hw, hprofile, ha, ha₁, hρ, hL, hu, hCg, hKt, hKf, hsep, hcap,
    ?_, ?_, ?_⟩
  · intro T y hy0 hy1 hy2 W B hrep q hq hqa P z
    have hτ (x : HexCoord) : ‖(torusFirstStepOrientationCharacter y)⁻¹ x‖ = 1 :=
      torusFirstStepOrientationCharacter_norm y (-x)
    have hcq : 0 ≤ c * Real.exp q := by positivity
    have hcq' : c * Real.exp q ≤ c' :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hqa.trans ha₁)) hc
    have hmono : (TorusFirstTreesInputChart.ordinary P).activity cutoff y q (c * Real.exp q) z W B ≤
        (TorusFirstTreesInputChart.ordinary P).activity cutoff y q c' z W B :=
      torusFirstTrees_fatChartEnvelope_mono cutoff.cutoff cutoff.profile _ _
        (TorusFirstTreesInputChart.ordinary P).selected z
        ((TorusFirstTreesInputChart.ordinary P).patchMatrix cutoff.cutoff.weights y).det
        cutoff.cutoff.d.1 W B q q _ c' le_rfl hcq hcq'
    apply hmono.trans
    unfold TorusFirstTreesInputChart.activity
    rw [TorusFirstTreesInputChart.ordinary_patchMatrix, Matrix.det_one]
    have h := hordinary q hq (hqa.trans haThin') _ _ hτ W B hrep
      (TorusFirstTreesInputChart.ordinary P).selected (fun _ => rfl) z
    have hn : (TorusFirstTreesInputChart.ordinary P).n = rgTorusPatternSize P :=
      (TorusFirstTreesInputChart.ordinary P).size_eq
    simpa only [← hn] using h
  · intro H hH
    obtain ⟨ε₀, R₀, hgenH⟩ := hgen H hH
    refine ⟨ε₀, R₀, fun εf Rf hεf hRf => ?_⟩
    obtain ⟨N₀, hN₀⟩ := hgenH εf Rf hεf hRf
    refine ⟨N₀, fun T hTH hN P hP => ?_⟩
    obtain ⟨x, z, n, t, S, hb, hw', hn, hcharts, hdet, hm⟩ := hN₀ T hTH hN P hP
    let ch : TorusFirstTreesInputChart P := ⟨x, z, n, t, S, hn, hb, hw', hcharts⟩
    refine ⟨ch, fun y hy0 hy1 hy2 => ?_, ?_⟩
    · simpa only [TorusFirstTreesInputChart.patchMatrix, ch, hw] using hdet y hy0 hy1 hy2
    intro y hy0 hy1 hy2 W B hrep q hq hqa coef hcoef
    have hτ (x : HexCoord) : ‖(torusFirstStepOrientationCharacter y)⁻¹ x‖ = 1 :=
      torusFirstStepOrientationCharacter_norm y (-x)
    have hcq : 0 ≤ c * Real.exp q := by positivity
    have hcq' : c * Real.exp q ≤ c' :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hqa.trans ha₁)) hc
    have hn' : (n : ℝ) = (rgTorusPatternSize P : ℝ) := by
      rw [hn]
      rfl
    have h := hm y hy0 hy1 hy2 _ _ hτ W B hrep coef (by rw [hn']; exact hcoef)
    have hmono : ch.activity cutoff y q (c * Real.exp q) coef W B ≤
        ch.activity cutoff y aFat c' coef W B :=
      torusFirstTrees_fatChartEnvelope_mono cutoff.cutoff cutoff.profile _ _ ch.selected coef
        (ch.patchMatrix cutoff.cutoff.weights y).det cutoff.cutoff.d.1 W B q aFat _ c'
        (hqa.trans haFat') hcq hcq'
    apply hmono.trans
    rw [show -freeDimerPressure w / 4 * (2 * (n : ℝ)) =
      -(freeDimerPressure w / 2) * (rgTorusPatternSize P : ℝ) by rw [hn']; ring] at h
    simpa only [TorusFirstTreesInputChart.activity, TorusFirstTreesInputChart.patchMatrix, ch, hw]
      using h
  filter_upwards [hthin, hfat, hmargin] with β hthin hfat hmargin
  intro D hβ
  obtain ⟨Nf, hfat⟩ := hfat hβ
  obtain ⟨Nm, hmargin⟩ := hmargin hβ
  refine ⟨max Nf Nm, ?_⟩
  intro ξ hξ
  obtain ⟨C, hcoef⟩ := rgTorusLabelledCoefficient_bounds D β hβ ξ hξ
  refine ⟨C, ?_⟩
  intro T hT hN y hy0 hy1 hy2 A hA Γm τ
  have hy (r : Fin 3) : ‖y r‖ = 1 := by
    fin_cases r
    · simp [hy0]
    · exact hy1
    · exact hy2
  have hτ (x : HexCoord) : ‖τ x‖ = 1 := torusFirstStepOrientationCharacter_norm y (-x)
  obtain ⟨W, B, hrep⟩ := hgram Γm τ hτ
  refine ⟨W, B, hrep, ?_⟩
  have hchoose (P : RGTorusPattern T) (hP : C.torusFatPart T hT P ≠ 0) :
      ∃ ch : TorusFirstTreesInputChart P, (ch.patchMatrix w y).det ≠ 0 ∧
        ch.activity cutoff y aFat c'
          (rgTorusLabelledFatCoefficient D β hβ ξ hξ hT C w y P * rgTorusPatternSourceMultiplier P A) W B ≤
            Real.exp ((-p/4)*(2*ch.n)) := by
    obtain ⟨x,z,n,t,S,hb,hw',hn,hcharts,hdet,hm⟩ := hmargin ξ hξ C T hT
      ((le_max_right _ _).trans hN) P hP
    let ch : TorusFirstTreesInputChart P := ⟨x,z,n,t,S,hn,hb,hw',hcharts⟩
    refine ⟨ch, hdet y hy0 hy1 hy2, ?_⟩
    have h := hm y hy0 hy1 hy2 A hA Γm τ hτ W B hrep
    simpa only [TorusFirstTreesInputChart.activity, TorusFirstTreesInputChart.patchMatrix, ch, hw] using h
  let fatChart (P : RGTorusPattern T) : TorusFirstTreesInputChart P :=
    if hP : C.torusFatPart T hT P ≠ 0 then Classical.choose (hchoose P hP)
    else TorusFirstTreesInputChart.ordinary P
  refine ⟨fatChart, ?_, ?_⟩
  · intro P
    by_cases hP : C.torusFatPart T hT P ≠ 0
    · have hch : fatChart P = Classical.choose (hchoose P hP) := dif_pos hP
      rw [hch]
      exact (Classical.choose_spec (hchoose P hP)).1
    · have hch : fatChart P = TorusFirstTreesInputChart.ordinary P := dif_neg hP
      rw [hch, TorusFirstTreesInputChart.ordinary_patchMatrix, Matrix.det_one]
      exact one_ne_zero
  intro q hq hqa ordinary thinCoef fatCoef thin fat v
  have hcq : 0 ≤ c * Real.exp q := by positivity
  have hcq' : c * Real.exp q ≤ c' := by
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hqa.trans ha₁)) hc
  have hmono (P : RGTorusPattern T) (ch : TorusFirstTreesInputChart P) (a₁ : ℝ) (hq₁ : q ≤ a₁) (z : ℂ) :
      ch.activity cutoff y q (c * Real.exp q) z W B ≤ ch.activity cutoff y a₁ c' z W B :=
    torusFirstTrees_fatChartEnvelope_mono cutoff.cutoff cutoff.profile Γm τ ch.selected z
      (ch.patchMatrix cutoff.cutoff.weights y).det cutoff.cutoff.d.1 W B q a₁ _ c' hq₁ hcq hcq'
  have ho (P : RGTorusPattern T) (z : ℂ) :
      (ordinary P).activity cutoff y q (c * Real.exp q) z W B ≤ ‖z‖ * L^(2*rgTorusPatternSize P) := by
    apply (hmono P (ordinary P) q le_rfl z).trans
    unfold TorusFirstTreesInputChart.activity
    change torusFirstTrees_fatChartEnvelope cutoff.cutoff Γm τ cutoff.profile cutoff.cutoff.d.1
      q c' (ordinary P).selected z ((TorusFirstTreesInputChart.ordinary P).patchMatrix cutoff.cutoff.weights y).det W B ≤ _
    rw [TorusFirstTreesInputChart.ordinary_patchMatrix, Matrix.det_one]
    have h := hordinary q hq (hqa.trans haThin') Γm τ hτ W B hrep (ordinary P).selected (fun _ => rfl) z
    have hn : (ordinary P).n = rgTorusPatternSize P := (ordinary P).size_eq
    simpa only [← hn] using h
  refine ⟨ho, ?_⟩
  intro root
  constructor
  · apply hthin hβ ξ hξ C T hT thin _ root
    intro P
    apply ENNReal.ofReal_le_ofReal
    apply (ho P _).trans
    have hs := rgTorusPatternSourceMultiplier_norm_le P A P.1 ρ
      (fun e _ => hA e) (fun _ he hne => (hne he).elim)
    rw [Finset.inter_self] at hs
    have hs' : ‖rgTorusPatternSourceMultiplier P A‖ ≤ Real.exp ρ ^ (2*rgTorusPatternSize P) := by
      rw [← Real.exp_nat_mul]
      apply hs.trans (Real.exp_le_exp.mpr _)
      push_cast
      change ρ * (P.1.card : ℝ) ≤ 2 * (P.1.card : ℝ) * ρ
      nlinarith [mul_nonneg hρ.le (Nat.cast_nonneg (α := ℝ) P.1.card)]
    have ht := (hcoef T hT w y hy P).1
    rw [rgTorusPatternSupport_card] at ht
    unfold thinCoef L₀
    rw [norm_mul, mul_pow, mul_pow]
    have h := mul_le_mul ht hs' (norm_nonneg _) (pow_nonneg (Real.exp_pos _).le _)
    calc
      _ ≤ (rgFermionThinRate D β ^ (2*rgTorusPatternSize P) *
          Real.exp ρ ^ (2*rgTorusPatternSize P)) * L ^ (2*rgTorusPatternSize P) :=
        mul_le_mul_of_nonneg_right h (pow_nonneg (zero_le_one.trans hL) _)
      _ = _ := by ac_rfl
  · have hzero (P) (hP : C.torusFatPart T hT P = 0) : fat P = 0 := by
      simp [fat, fatCoef, rgTorusLabelledFatCoefficient, hP, TorusFirstTreesInputChart.activity,
        torusFirstTrees_fatChartEnvelope]
    have hpoint (P) : fat P ≤ ENNReal.ofReal (Real.exp (-(p/2)*rgTorusPatternSize P)) := by
      by_cases hP : C.torusFatPart T hT P ≠ 0
      · apply ENNReal.ofReal_le_ofReal
        apply (hmono P (fatChart P) aFat (hqa.trans haFat') _).trans
        have h := (Classical.choose_spec (hchoose P hP)).2
        have hn : (Classical.choose (hchoose P hP)).n = rgTorusPatternSize P :=
          (Classical.choose (hchoose P hP)).size_eq
        rw [hn, show -p / 4 * (2 * (rgTorusPatternSize P : ℝ)) = -(p/2) * rgTorusPatternSize P by ring] at h
        simpa only [fatChart, dif_pos hP, fatCoef] using h
      · rw [hzero P (not_not.mp hP)]
        exact bot_le
    apply (hfat ξ hξ C T hT ((le_max_left _ _).trans hN) fat hzero hpoint root).trans_eq
    rw [show -(p/2 - 2*(p/16)) / 4 = -(3*p/32) by ring]

end TiltedIsing.Impl.Transfer
