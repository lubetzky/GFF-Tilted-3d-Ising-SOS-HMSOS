-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessFirstStepCutoffGeometry
public import TiltedIsing.Impl.Transfer.WitnessFirstStepUniformGram
public import TiltedIsing.Impl.Transfer.WitnessFirstStepUniformExterior
public import TiltedIsing.Impl.RG.TorusFirstTreesActualChartBudgets
import Mathlib.Tactic

/-! # Compact-weight chart margins at a quantitative first-step cutoff -/

public section

namespace TiltedIsing.Impl.Transfer

open Lozenge Dimers RG

/-- The radius cap uses the pressure at the given weight. The compact-weight
pressure floor is used only to estimate this radius from below. -/
@[expose] noncomputable def witnessFirstStepPressureCutoff
    (c dcap M : ℝ) (hc : 0 < c) (hdcap : 0 < dcap) (hM : 0 < M)
    (w : LiquidHoneycombWeights) : TorusFirstStepCutoff :=
  let s := freeDimerPressure w / (32 * ((c * Real.exp 1) * (3 * Real.exp 1 * M) + 1))
  have hs : 0 < s := div_pos (fatPatternPositivePressure w).2 (by positivity)
  witnessFirstStepCappedCutoff w (min dcap (s^2)) (lt_min hdcap (by positivity))

/-- The pressure-selected cutoff has the requested weights, lies below
the analytic cap, and its two plateau charts are separated. -/
theorem witnessFirstStepPressureCutoff_spec
    (c dcap M : ℝ) (hc : 0 < c) (hdcap : 0 < dcap) (hM : 0 < M)
    (w : LiquidHoneycombWeights) :
    let D := witnessFirstStepPressureCutoff c dcap M hc hdcap hM w
    D.cutoff.weights = w ∧ D.profile = firstParametersProfile ∧ D.cutoff.d.1 ≤ dcap ∧
      6 * D.cutoff.d.1 < ‖liquidRootPlus w - liquidRootMinus w‖ := by
  intro D
  have hgeom : D.cutoff.d.1 ≤ torusFirstStepSourceCutoffRadius w := min_le_left _ _
  have hangle : D.cutoff.d.1 ≤ liquidRootAngle₁ w / 8 :=
    hgeom.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hpos := (liquidRootAngles_mem_Ioo w).1.1
  have hdist := norm_fst_le (liquidRootPlus w - liquidRootMinus w)
  have heq : (liquidRootPlus w - liquidRootMinus w).1 = 2 * liquidRootAngle₁ w := by
    simp [liquidRootPlus, liquidRootMinus]
    ring
  rw [heq, Real.norm_eq_abs, abs_of_pos (by positivity)] at hdist
  exact ⟨rfl,rfl,(min_le_right _ _).trans (min_le_left _ _),by linarith⟩

set_option backward.isDefEq.respectTransparency false in
/-- A common lower radius and the upper pressure margin give ordinary and fat
chart envelopes at the prescribed cutoffs (the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Proposition 5.46 [`prop:witness-first-integration`]). -/
theorem witnessFirstStep_fatCharts_of_radiusBounds
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (cut : LiquidHoneycombWeights → TorusFirstStepCutoff)
    (c p M b d₀ : ℝ) (hc : 0 < c) (hp : 0 < p) (hM : 0 < M) (hb : 0 < b) (hd₀ : 0 < d₀)
    (hcut : ∀ w ∈ K, d₀ ≤ (cut w.toLiquidHoneycombWeights).cutoff.d.1)
    (hweights : ∀ w ∈ K, (cut w.toLiquidHoneycombWeights).cutoff.weights =
      w.toLiquidHoneycombWeights)
    (hprofile : ∀ w ∈ K, (cut w.toLiquidHoneycombWeights).profile = firstParametersProfile)
    (hmargin : ∀ w ∈ K, c * Real.exp 1 * (3 * Real.exp 1 * M) *
      Real.sqrt (cut w.toLiquidHoneycombWeights).cutoff.d.1 ≤
        freeDimerPressure w.toLiquidHoneycombWeights / 32)
    (hpressure : ∀ w ∈ K, p ≤ freeDimerPressure w.toLiquidHoneycombWeights)
    (hplanar : ∀ (w : NormalizedLiquidWeight), w ∈ K → ∀ (d : ℝ), 0 < d → d ≤ 1 →
      ∀ (j : Fin 2) (a : ℝ), a ≤ b * Real.sqrt d / 2 →
      Summable (fun x => firstIntegrationSpatialWeight a x *
        ‖firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun d j x‖) ∧
      firstIntegrationExternalWeightedL1 a
        (firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun d j) ≤ M*d^(j : ℕ)) :
    ∃ r Cg u L : ℝ, 0 < r ∧ 0 < Cg ∧ 0 < u ∧ 1 ≤ L ∧
      (∀ w ∈ K, ∀ (T : RGTorusShape) (y : Fin 3 → ℂ),
        y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
        let D := cut w.toLiquidHoneycombWeights
        ∃ W B, TorusFirstStepCorrectGramRepresentation D.cutoff
          (torusFirstStepModePeriodLattice T) (torusFirstStepOrientationCharacter y)⁻¹ Cg u W B) ∧
      (∀ w ∈ K, ∀ (T : RGTorusShape) (y : Fin 3 → ℂ), y 0 = 1 →
        ‖y 1‖ = 1 → ‖y 2‖ = 1 →
        let D := cut w.toLiquidHoneycombWeights
        ∀ W B, TorusFirstStepCorrectGramRepresentation D.cutoff
          (torusFirstStepModePeriodLattice T) (torusFirstStepOrientationCharacter y)⁻¹ Cg u W B →
        ∀ q, 0 ≤ q → q ≤ r → ∀ (P : RGTorusPattern T) z,
          (TorusFirstTreesInputChart.ordinary P).activity D y q (c * Real.exp q) z W B ≤
            ‖z‖ * L^(2*rgTorusPatternSize P)) ∧
      (∀ H > 0, ∃ ε₀ R₀ : {x : ℝ // 0 < x}, ∀ ε R : {x : ℝ // 0 < x},
        ε.1 ≤ ε₀.1 → R₀.1 ≤ R.1 → ∃ N₀ : ℕ, ∀ w ∈ K,
        ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H → N₀ ≤ T.scale →
        ∀ (P : RGTorusPattern T), rgIsFatTorusPattern T P ε R →
        ∃ ch : TorusFirstTreesInputChart P,
          let v := w.toLiquidHoneycombWeights
          let D := cut v
          ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
          (ch.patchMatrix v y).det ≠ 0 ∧
          ∀ W B, TorusFirstStepCorrectGramRepresentation D.cutoff
            (torusFirstStepModePeriodLattice T) (torusFirstStepOrientationCharacter y)⁻¹ Cg u W B →
          ∀ q, 0 ≤ q → q ≤ r → ∀ z : ℂ,
            ‖z‖ ≤ Real.exp ((freeDimerPressure v / 32) * (2 * (rgTorusPatternSize P : ℝ))) →
            ch.activity D y q (c * Real.exp q) z W B ≤
              Real.exp (-(freeDimerPressure v / 2) * (rgTorusPatternSize P : ℝ))) := by
  let Ce := 3 * Real.exp 1 * M
  have hCe : 0 < Ce := by dsimp [Ce]; positivity
  let c' := c * Real.exp 1
  have hc' : 0 < c' := by dsimp [c']; positivity
  obtain ⟨Cg, hCg, hgram⟩ := witnessFirstStep_correctGram_uniform K hK d₀ hd₀
  let u := Real.sqrt (p/16)
  have hu : 0 < u := by dsimp [u]; positivity
  have huSq : u^2 = p/16 := Real.sq_sqrt (by positivity)
  let r := min 1 (b * Real.sqrt d₀ / 2)
  have hr : 0 < r := lt_min one_pos (by positivity)
  let L := max (c'*Ce + max 1 (Real.sqrt (1+u^2))) (c'*Ce/Real.sqrt d₀ + max 1 (Cg/u))
  have hL : 1 ≤ L := by
    dsimp [L]
    apply le_trans _ (le_max_left _ _)
    linarith [le_max_left (1:ℝ) (Real.sqrt (1+u^2)), mul_nonneg hc'.le hCe.le]
  let A := 1 + Cg/u + c'*Ce/Real.sqrt d₀
  let η := p / (16 * (1 + |Real.log A|))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηLoss : η * (1/2 + Real.log A) ≤ p/16 := by
    calc
      _ ≤ η * (1 + |Real.log A|) :=
        mul_le_mul_of_nonneg_left (by linarith [le_abs_self (Real.log A)]) hη.le
      _ = _ := by dsimp [η]; field_simp
  have hqRange {w : NormalizedLiquidWeight} (hw : w ∈ K) {q : ℝ} (hq : q ≤ r) :
      q ≤ 1 ∧ q ≤ b * Real.sqrt (cut w.toLiquidHoneycombWeights).cutoff.d.1 / 2 :=
    ⟨hq.trans (min_le_left _ _),
      (hq.trans (min_le_right _ _)).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (hcut w hw)) hb.le) (by norm_num))⟩
  have hfield {q : ℝ} (hq : q ≤ 1) : c * Real.exp q ≤ c' :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hq) hc.le
  refine ⟨r, Cg, u, L, hr, hCg, hu, hL, ?_, ?_, ?_⟩
  · intro w hw T y hy0 hy1 hy2 D
    exact hgram w hw D.cutoff (hweights w hw) (hcut w hw) (hprofile w hw ▸ D.usesProfile) _ _
      (fun x => torusFirstStepOrientationCharacter_norm y (-x)) u hu
  · intro w hw T y hy0 hy1 hy2 D W B hrep q hq hqr P z
    let ch := TorusFirstTreesInputChart.ordinary P
    let Γ := torusFirstStepModePeriodLattice T
    let τ := (torusFirstStepOrientationCharacter y)⁻¹
    obtain ⟨hq₁, hqb⟩ := hqRange hw hqr
    have hτ (x : HexCoord) : ‖τ x‖ = 1 := torusFirstStepOrientationCharacter_norm y (-x)
    obtain ⟨hextW, hextB⟩ := witnessFirstStep_torusExterior_of_uniformPlanar
      firstParametersProfile M b hM hb D.cutoff.weights
      (by rw [hweights w hw]; exact hplanar w hw)
      D.cutoff.d.1 q D.cutoff.d.2 D.radius_le_half hq hq₁ hqb Γ
      (τ.compAddMonoidHom Γ.subtype) (fun x => hτ x.val)
    have hmono : ch.activity D y q (c * Real.exp q) z W B ≤ ch.activity D y q c' z W B :=
      torusFirstTrees_fatChartEnvelope_mono D.cutoff D.profile Γ τ ch.selected z _
        D.cutoff.d.1 W B q q _ c' le_rfl (by positivity) (hfield hq₁)
    apply hmono.trans
    unfold TorusFirstTreesInputChart.activity
    rw [TorusFirstTreesInputChart.ordinary_patchMatrix, Matrix.det_one, hprofile w hw]
    have h := (witnessFirstStep_ordinaryEnvelope_of_torusExterior D.cutoff firstParametersProfile
      d₀ D.cutoff.d.1 q c' Ce Cg u hd₀ (hcut w hw) (D.radius_le_half.trans (by norm_num))
      hc'.le hCe.le Γ τ W B hrep _ _ ch.selected (fun _ => rfl) z
      hextW (fun i => (hextB _ _ ch.selected i).1)).2
    change torusFirstTrees_fatChartEnvelope D.cutoff Γ τ firstParametersProfile
      D.cutoff.d.1 q c' ch.selected z 1 W B ≤ ‖z‖ * L^(2*rgTorusPatternSize P)
    have hsize : ch.n = rgTorusPatternSize P := ch.size_eq
    simpa only [hsize] using h
  · intro H hH
    obtain ⟨ε₀, R₀, hpatch⟩ :=
      torusEntropyPatchesNode_uniformWeights_of_shape H hH hexistence hparity η hη
    refine ⟨ε₀, R₀, fun ε R hε hR => ?_⟩
    obtain ⟨N, hN⟩ := hpatch ε R hε hR
    refine ⟨N, fun w hw T hshape hT P hP => ?_⟩
    let v := w.toLiquidHoneycombWeights
    let D := cut v
    let Pfree := freeDimerPressure v
    have hPw : p ≤ Pfree := hpressure w hw
    obtain ⟨x,z,n,t,S,ST,hn,hBs,hWs,rfl,hcharts,_,hdual,htransform⟩ :=
      hN v T hshape hT P hP
    let ch : TorusFirstTreesInputChart P := ⟨x,z,n,t,S,hn,hBs,hWs,hcharts⟩
    refine ⟨ch, ?_⟩
    dsimp only
    intro y hy0 hy1 hy2
    have hdet : Real.exp ((Pfree-η) * n) ≤ ‖(ch.patchMatrix v y).det‖ := by
      rw [hn]
      exact (htransform y hy0 hy1 hy2).1
    refine ⟨norm_pos_iff.mp ((Real.exp_pos _).trans_le hdet), ?_⟩
    intro W B hrep q hq hqr coef hcoef
    let Γ := torusFirstStepModePeriodLattice T
    let τ := (torusFirstStepOrientationCharacter y)⁻¹
    obtain ⟨hq₁, hqb⟩ := hqRange hw hqr
    have hτ (x : HexCoord) : ‖τ x‖ = 1 := torusFirstStepOrientationCharacter_norm y (-x)
    obtain ⟨hextW, hextB⟩ := witnessFirstStep_torusExterior_of_uniformPlanar
      firstParametersProfile M b hM hb D.cutoff.weights
      (by rw [hweights w hw]; exact hplanar w hw)
      D.cutoff.d.1 q D.cutoff.d.2 D.radius_le_half hq hq₁ hqb Γ
      (τ.compAddMonoidHom Γ.subtype) (fun x => hτ x.val)
    have hcount : (Fintype.card S.dual.Residual : ℝ) ≤ η * (2 * n) := by
      rw [← hn] at hdual
      nlinarith [mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) n)]
    have hsize : (n : ℝ) = (rgTorusPatternSize P : ℝ) := by rw [hn]; rfl
    have hmono : ch.activity D y q (c * Real.exp q) coef W B ≤ ch.activity D y q c' coef W B :=
      torusFirstTrees_fatChartEnvelope_mono D.cutoff D.profile Γ τ ch.selected coef _
        D.cutoff.d.1 W B q q _ c' le_rfl (by positivity) (hfield hq₁)
    apply hmono.trans
    unfold TorusFirstTreesInputChart.activity
    rw [hprofile w hw]
    have hdet' : Real.exp ((Pfree-η) * n) ≤ ‖(ch.patchMatrix D.cutoff.weights y).det‖ := by
      rw [hweights w hw]
      exact hdet
    refine (witnessFirstStep_fatEnvelope_of_torusExterior D.cutoff firstParametersProfile
      D.cutoff.d.1 q c' Ce Cg u D.cutoff.d.2 hc'.le hCe.le hCg hu Γ τ W B hrep
      n t S Pfree η (Pfree/32) coef (ch.patchMatrix D.cutoff.weights y).det
      hextW (hextB n t S) hcount (by rwa [hsize]) hdet').trans ?_
    have hlog : Real.log (1 + Cg/u + c'*Ce/Real.sqrt D.cutoff.d.1) ≤ Real.log A := by
      apply Real.log_le_log (by positivity)
      exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity)
        (Real.sqrt_pos.mpr hd₀) (Real.sqrt_le_sqrt (hcut w hw)))
    apply Real.exp_le_exp.mpr
    rw [← hsize, show -(Pfree / 2) * (n : ℝ) = (-Pfree / 4) * (2 * n) by ring]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [huSq]
    linarith [hmargin w hw, mul_le_mul_of_nonneg_left hlog hη.le, hηLoss]

/-- The quantitative cutoff has a common positive lower radius and satisfies
the pressure margin throughout the compact weight set. -/
theorem witnessFirstStepPressureCutoff_radiusBounds
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (c p dcap M : ℝ) (hc : 0 < c) (hp : 0 < p) (hdcap : 0 < dcap) (hM : 0 < M)
    (hpressure : ∀ w ∈ K, p ≤ freeDimerPressure w.toLiquidHoneycombWeights) :
    let cut := witnessFirstStepPressureCutoff c dcap M hc hdcap hM
    ∃ d₀ > 0, (∀ w ∈ K, d₀ ≤ (cut w.toLiquidHoneycombWeights).cutoff.d.1) ∧
      (∀ w ∈ K, c * Real.exp 1 * (3 * Real.exp 1 * M) *
        Real.sqrt (cut w.toLiquidHoneycombWeights).cutoff.d.1 ≤
          freeDimerPressure w.toLiquidHoneycombWeights / 32) := by
  let Ce := 3 * Real.exp 1 * M
  have hCe : 0 < Ce := by dsimp [Ce]; positivity
  let c' := c * Real.exp 1
  have hc' : 0 < c' := by dsimp [c']; positivity
  let s (P : ℝ) := P / (32 * (c' * Ce + 1))
  have hs {P : ℝ} (hP : 0 < P) : 0 < s P := div_pos hP (by dsimp [c',Ce]; positivity)
  let cut := witnessFirstStepPressureCutoff c dcap M hc hdcap hM
  obtain ⟨dGeom, hdGeom, hGeom⟩ := witnessFirstStep_sourceCutoffRadius_lower_uniform K hK
  let d₀ := min dGeom (min dcap ((s p)^2))
  have hd₀ : 0 < d₀ := lt_min hdGeom (lt_min hdcap (pow_pos (hs hp) _))
  have hcut (w : NormalizedLiquidWeight) (hw : w ∈ K) :
      d₀ ≤ (cut w.toLiquidHoneycombWeights).cutoff.d.1 := by
    change d₀ ≤ min (torusFirstStepSourceCutoffRadius w.toLiquidHoneycombWeights)
      (min dcap ((s (freeDimerPressure w.toLiquidHoneycombWeights))^2))
    refine min_le_min (hGeom w hw) (min_le_min le_rfl ?_)
    exact pow_le_pow_left₀ (hs hp).le (div_le_div_of_nonneg_right (hpressure w hw)
      (by dsimp [c',Ce]; positivity)) _
  have hdsmall (w : LiquidHoneycombWeights) :
      c'*Ce * Real.sqrt (cut w).cutoff.d.1 ≤ freeDimerPressure w / 32 := by
    let P := freeDimerPressure w
    have hP : 0 < P := (fatPatternPositivePressure w).2
    have hcap : (cut w).cutoff.d.1 ≤ (s P)^2 :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hrs := (Real.sqrt_le_iff).2 ⟨(hs hP).le, hcap⟩
    calc
      _ ≤ c'*Ce*s P := mul_le_mul_of_nonneg_left hrs (by positivity)
      _ ≤ (c'*Ce+1)*s P := mul_le_mul_of_nonneg_right (by linarith) (hs hP).le
      _ = P/32 := by dsimp [s]; field_simp
  exact ⟨d₀, hd₀, hcut, fun w _ => hdsmall w.toLiquidHoneycombWeights⟩

set_option backward.isDefEq.respectTransparency false in
/-- A quantitative analytic cap and common fat-chart size thresholds.
The same cutoff and Gram bound apply to every `(ε,R)`-fat pattern.
The planar hypothesis is the weighted part of the exterior estimates
at the fixed first-step profile (Step 1 of the proof of Proposition 5.12 [`st:first-external`]; the proof of Proposition 5.46 [`prop:witness-first-integration`]).
The pressure floor is common to the compact set. -/
theorem witnessFirstStep_fatCharts_of_uniformExternal
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (c p dcap M b : ℝ) (hc : 0 < c) (hp : 0 < p) (hdcap : 0 < dcap) (hM : 0 < M) (hb : 0 < b)
    (hpressure : ∀ w ∈ K, p ≤ freeDimerPressure w.toLiquidHoneycombWeights)
    (hplanar : ∀ (w : NormalizedLiquidWeight), w ∈ K → ∀ (d : ℝ), 0 < d → d ≤ 1 →
      ∀ (j : Fin 2) (a : ℝ), a ≤ b * Real.sqrt d / 2 →
      Summable (fun x => firstIntegrationSpatialWeight a x *
        ‖firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun d j x‖) ∧
      firstIntegrationExternalWeightedL1 a
        (firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun d j) ≤ M*d^(j : ℕ)) :
    ∃ d₀ r Cg u L : ℝ,
      0 < d₀ ∧ 0 < r ∧ 0 < Cg ∧ 0 < u ∧ 1 ≤ L ∧
      let cut := witnessFirstStepPressureCutoff c dcap M hc hdcap hM
      (∀ w ∈ K, d₀ ≤ (cut w.toLiquidHoneycombWeights).cutoff.d.1) ∧
      (∀ w ∈ K, ∀ (T : RGTorusShape) (y : Fin 3 → ℂ),
        y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
        let D := cut w.toLiquidHoneycombWeights
        ∃ W B, TorusFirstStepCorrectGramRepresentation D.cutoff
          (torusFirstStepModePeriodLattice T) (torusFirstStepOrientationCharacter y)⁻¹ Cg u W B) ∧
      (∀ w ∈ K, ∀ (T : RGTorusShape) (y : Fin 3 → ℂ), y 0 = 1 →
        ‖y 1‖ = 1 → ‖y 2‖ = 1 →
        let D := cut w.toLiquidHoneycombWeights
        ∀ W B, TorusFirstStepCorrectGramRepresentation D.cutoff
          (torusFirstStepModePeriodLattice T) (torusFirstStepOrientationCharacter y)⁻¹ Cg u W B →
        ∀ q, 0 ≤ q → q ≤ r → ∀ (P : RGTorusPattern T) z,
          (TorusFirstTreesInputChart.ordinary P).activity D y q (c * Real.exp q) z W B ≤
            ‖z‖ * L^(2*rgTorusPatternSize P)) ∧
      (∀ H > 0, ∃ ε₀ R₀ : {x : ℝ // 0 < x}, ∀ ε R : {x : ℝ // 0 < x},
        ε.1 ≤ ε₀.1 → R₀.1 ≤ R.1 → ∃ N₀ : ℕ, ∀ w ∈ K,
        ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H → N₀ ≤ T.scale →
        ∀ (P : RGTorusPattern T), rgIsFatTorusPattern T P ε R →
        ∃ ch : TorusFirstTreesInputChart P,
          let v := w.toLiquidHoneycombWeights
          let D := cut v
          ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
          (ch.patchMatrix v y).det ≠ 0 ∧
          ∀ W B, TorusFirstStepCorrectGramRepresentation D.cutoff
            (torusFirstStepModePeriodLattice T) (torusFirstStepOrientationCharacter y)⁻¹ Cg u W B →
          ∀ q, 0 ≤ q → q ≤ r → ∀ z : ℂ,
            ‖z‖ ≤ Real.exp ((freeDimerPressure v / 32) * (2 * (rgTorusPatternSize P : ℝ))) →
            ch.activity D y q (c * Real.exp q) z W B ≤
              Real.exp (-(freeDimerPressure v / 2) * (rgTorusPatternSize P : ℝ))) := by
  let cut := witnessFirstStepPressureCutoff c dcap M hc hdcap hM
  obtain ⟨d₀, hd₀, hcut, hdsmall⟩ :=
    witnessFirstStepPressureCutoff_radiusBounds K hK c p dcap M hc hp hdcap hM hpressure
  obtain ⟨r, Cg, u, L, hr, hCg, hu, hL, hgram, hord, hfat⟩ :=
    witnessFirstStep_fatCharts_of_radiusBounds K hK hparity hexistence cut c p M b d₀
      hc hp hM hb hd₀ hcut (fun _ _ => rfl) (fun _ _ => rfl) hdsmall hpressure hplanar
  exact ⟨d₀, r, Cg, u, L, hd₀, hr, hCg, hu, hL, hcut, hgram, hord, hfat⟩

end TiltedIsing.Impl.Transfer
