-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMovingFirstIntegrationUniform
import TiltedIsing.Impl.Transfer.WitnessFirstStepUniformExterior
import TiltedIsing.Impl.RG.TorusFirstTreesFatChartSelection
import Mathlib.Tactic

/-! # Compact moving charts at a prescribed chart radius

`witnessMovingCompactCharts_of_cutoffInterval` and `witnessMovingCompactCharts_of_externalInputs`
(`TiltedIsing/Impl/Transfer/WitnessMovingCompactCharts.lean`) return the chart radius existentially;
their proof uses the radius `min 1 (b √lo / 2)` and nothing else. The copies below (same proof, the
two private envelope lemmas copied verbatim with suffix `Sc`) take any radius `r` with
`0 < r ≤ min 1 (b √lo / 2)`. -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Classical RG Dimers Lozenge Transfer

private theorem witnessMovingFatEnvelope_le_of_exterior_sc (D : FirstIntegrationCutoff) (ζ : FirstParametersProfile)
    (c Ce Cg u d a : ℝ) (hc : 0 ≤ c) (hCe : 0 ≤ Ce)
    (hCg : 0 < Cg) (hu : 0 < u) (hd : 0 < d)
    (Γ : AddSubgroup HexCoord) [Fintype (HexCoord ⧸ Γ)] (τ : AddChar HexCoord ℂ)
    (whiteNorm : HexCoord → ℝ) (blackNorm : CorrectGramBlackForm → ℝ)
    (hwhiteNorm : ∀ x, whiteNorm x ≤ Real.sqrt (1 + u^2))
    (hblackNorm : ∀ f, blackNorm f ≤ correctGramBlackBound Cg u f)
    (n t : ℕ) (S : SelectedPatchSupport n t) (P η ε : ℝ) (coefficient det : ℂ)
    (hwhite : firstStepTorusWeightedNorm Γ a
      (infraredTwistedPeriodization Γ (τ.compAddMonoidHom Γ.subtype)
        (firstIntegrationExternalKernel D.weights ζ.toFun (2*d) 0)) ≤ Ce)
    (hblack : ∀ i : Fin n,
      let v := firstStepTorusWeightedNorm Γ a
        (infraredTwistedPeriodization Γ (τ.compAddMonoidHom Γ.subtype)
          (firstBalanceBlackKernel S D.weights ζ.toFun (2*d) i))
      v ≤ Ce ∧ (S.IsWhiteInterior i → v ≤ Ce*d))
    (hcount : (Fintype.card S.dual.Residual : ℝ) ≤ η * (2 * n))
    (hcoeff : ‖coefficient‖ ≤ Real.exp (ε * (2 * n)))
    (hdet : Real.exp ((P - η) * n) ≤ ‖det‖) :
    witnessMovingChartEnvelope D Γ τ ζ d a c S coefficient det whiteNorm blackNorm ≤
      Real.exp ((-(P - η)/2 + ε + (u^2/2 + c * Ce * Real.sqrt d) +
        η * Real.log (1 + Cg/u + c * Ce/Real.sqrt d)) * (2 * n)) := by
  let θ := τ.compAddMonoidHom Γ.subtype
  let E := torusFirstTreesPatchExceptionalSlots S (Equiv.refl (Fin n))
  have hE (i : Fin n) : i ∈ E ↔ ¬ S.IsWhiteInterior i := by
    change i ∈ Finset.univ.filter (fun j => ¬ S.IsWhiteInterior j) ↔ _
    rw [Finset.mem_filter]
    simp
  have hwhiteCost : torusFirstTrees_fatWhiteCost Γ θ D.weights ζ d a c ≤
      (c * Ce) * Real.sqrt d := by
    unfold torusFirstTrees_fatWhiteCost
    calc
      _ ≤ (c * Real.sqrt d) * Ce :=
        mul_le_mul_of_nonneg_left hwhite (mul_nonneg hc (Real.sqrt_nonneg _))
      _ = _ := by ring
  have hblackCost (i : Fin n) : torusFirstTrees_fatBlackCost Γ θ D.weights ζ d a c S i ≤
      (c * Ce) / Real.sqrt d :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hblack i).1 hc)
      (Real.sqrt_nonneg _)
  have hinterior (i : Fin n) (hi : S.IsWhiteInterior i) :
      torusFirstTrees_fatBlackCost Γ θ D.weights ζ d a c S i ≤ (c * Ce) * Real.sqrt d := by
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((hblack i).2 hi) hc)
      (Real.sqrt_nonneg _)).trans_eq
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hd)]
    rw [Real.sq_sqrt hd.le]
  apply firstNode_fat_completed_le_of_costs E _ _ _ _ P η ε u (c * Ce) d
    (1 + Cg/u + c * Ce/Real.sqrt d) coefficient det (mul_nonneg hc hCe)
    (by have h := (div_pos hCg hu).le
        have h' : 0 ≤ c * Ce / Real.sqrt d := by positivity
        linarith)
  · intro i
    have hs : 1 ≤ Real.sqrt (1 + u^2) := by
      exact (Real.le_sqrt zero_le_one (by positivity)).2 (by nlinarith [sq_nonneg u])
    exact (add_le_add hwhiteCost (max_le hs (hwhiteNorm _))).trans_eq (by ring)
  · intro i hi
    have hI : S.IsWhiteInterior i := not_not.mp ((hE i).not.mp hi)
    have hg := hblackNorm (firstNodePatchForm S D.weights i)
    rw [firstNodePatchForm, if_pos hI] at hg
    change (blackNorm (.interior (firstBalanceBlackCentre S i))) ≤ 1 at hg
    have hg' : (blackNorm (firstNodePatchForm S D.weights i)) ≤ 1 := by
      simpa [firstNodePatchForm, hI] using hg
    rw [max_eq_left hg']
    linarith [hinterior i hI]
  · intro i hi
    have hI := (hE i).mp hi
    have hg : (blackNorm (firstNodePatchForm S D.weights i)) ≤ Cg/u := by
      have h := hblackNorm (firstNodePatchForm S D.weights i)
      by_cases hp : S.patch i = none <;>
        simpa [firstNodePatchForm, hI, hp, correctGramBlackBound] using h
    have hpad : max 1 (blackNorm (firstNodePatchForm S D.weights i)) ≤ 1 + Cg/u :=
      max_le (by linarith [div_pos hCg hu]) (by linarith)
    linarith [hblackCost i]
  · simpa [E, torusFirstTreesPatchExceptionalSlots_card] using hcount
  · exact hcoeff
  · exact hdet

private theorem witnessMovingOrdinaryEnvelope_le_of_exterior_sc
    (D : FirstIntegrationCutoff) (ζ : FirstParametersProfile)
    (d₀ d a c Ce Cg u : ℝ) (hd₀ : 0 < d₀) (hd : d₀ ≤ d) (hd₁ : d ≤ 1)
    (hc : 0 ≤ c) (hCe : 0 ≤ Ce)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ)
    (W : HexCoord → ℝ) (B : CorrectGramBlackForm → ℝ)
    (hWnorm : ∀ x, W x ≤ Real.sqrt (1 + u^2))
    (hBnorm : ∀ f, B f ≤ correctGramBlackBound Cg u f)
    (n t : ℕ) (S : SelectedPatchSupport n t) (hS : ∀ i, S.patch i = none) (coef : ℂ)
    (hwhite : firstStepTorusWeightedNorm Γ a
      (infraredTwistedPeriodization Γ (τ.compAddMonoidHom Γ.subtype)
        (firstIntegrationExternalKernel D.weights ζ.toFun (2*d) 0)) ≤ Ce)
    (hblack : ∀ i : Fin n, firstStepTorusWeightedNorm Γ a
      (infraredTwistedPeriodization Γ (τ.compAddMonoidHom Γ.subtype)
        (firstBalanceBlackKernel S D.weights ζ.toFun (2*d) i)) ≤ Ce) :
    let L := max (c*Ce + max 1 (Real.sqrt (1+u^2))) (c*Ce/Real.sqrt d₀ + max 1 (Cg/u))
    1 ≤ L ∧ witnessMovingChartEnvelope D Γ τ ζ d a c S coef 1 W B ≤ ‖coef‖ * L^(2*n) := by

  intro L
  let θ := τ.compAddMonoidHom Γ.subtype
  have hd' : 0 < d := hd₀.trans_le hd
  have hs : Real.sqrt d ≤ 1 := Real.sqrt_le_one.mpr hd₁
  have hL : 1 ≤ L := by
    dsimp [L]
    apply le_trans _ (le_max_left _ _)
    linarith [le_max_left (1:ℝ) (Real.sqrt (1+u^2)), mul_nonneg hc hCe]
  refine ⟨hL, ?_⟩
  have hW (i : Fin n) : max 1 (torusFirstTrees_fatWhiteCost Γ θ D.weights ζ d a c +
      max 1 W (selectedPatchFourierCoord (-S.white i))) ≤ L := by
    apply max_le hL
    dsimp [L]
    apply le_trans _ (le_max_left _ _)
    apply add_le_add _ (max_le_max le_rfl (hWnorm _))
    unfold torusFirstTrees_fatWhiteCost
    exact mul_le_mul ((mul_le_mul_of_nonneg_left hs hc).trans_eq (mul_one _))
      hwhite (Finset.sum_nonneg fun _ _ => by positivity) hc
  have hB (i : Fin n) : max 1 (torusFirstTrees_fatBlackCost Γ θ D.weights ζ d a c S i +
      max 1 B (firstNodePatchForm S D.weights i)) ≤ L := by
    apply max_le hL
    dsimp [L]
    apply le_trans _ (le_max_right _ _)
    apply add_le_add
    · unfold torusFirstTrees_fatBlackCost
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hblack i) hc)
        (Real.sqrt_nonneg _)).trans (div_le_div_of_nonneg_left (mul_nonneg hc hCe)
          (Real.sqrt_pos.mpr hd₀) (Real.sqrt_le_sqrt hd))
    · apply max_le_max le_rfl
      have hi : ¬ S.IsWhiteInterior i := fun h => h.1 (hS i)
      simpa only [firstNodePatchForm, ite_eq_right hi, hS i, ite_true,
        correctGramBlackBound] using hBnorm (firstNodePatchForm S D.weights i)
  unfold witnessMovingChartEnvelope firstNodeCompletedEnvelope
  rw [div_one, show 2*n = n+n by omega, pow_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hp (f : Fin n → ℝ) (hf : ∀ i, f i ≤ L) :
      (∏ i : Fin n, max 1 (f i)) ≤ L^n := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin n)))
        (fun i _ => zero_le_one.trans (le_max_left 1 (f i))) (fun i _ => max_le hL (hf i)))
  exact mul_le_mul (hp _ (fun i => (le_max_right _ _).trans (hW i)))
    (hp _ (fun i => (le_max_right _ _).trans (hB i)))
    (Finset.prod_nonneg fun i _ => zero_le_one.trans (le_max_left _ _)) (by positivity)

/-- Every fat pattern admits a chart with the same strictly negative rate.
The Gram constants, chart exponent and thin envelope are common over all
recorded exterior radii in the fixed positive interval.
The pressure in the exponent may be replaced by any common positive lower bound
(the proof of Lemma 5.27 [`lem:moving-first-integration`]; §5.5.2 [`sec:finite-volume-sources`]; the proof of Proposition 5.46 [`prop:witness-first-integration`]). -/
theorem witnessMovingCompactCharts_of_cutoffInterval_scaled
    {ι : Type*} (K : Set NormalizedLiquidWeight) (weight : ι → K)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (p M b lo hi c Cg : ℝ) (r : ℝ) (hr : 0 < r) (hrle : r ≤ min 1 (b * Real.sqrt lo / 2)) (hp : 0 < p) (hM : 0 < M) (hb : 0 < b)
    (hlo : 0 < lo) (hc : 0 ≤ c) (hCg : 0 < Cg)
    (hsmall : c * Real.exp 1 * (3 * Real.exp 1 * M) * Real.sqrt hi ≤ p / 32)
    (hpress : ∀ w ∈ K, p ≤ freeDimerPressure w.toLiquidHoneycombWeights)
    (hplanar : ∀ (w : NormalizedLiquidWeight), w ∈ K → ∀ (r : ℝ), 0 < r → r ≤ 1 →
      ∀ (j : Fin 2) (a : ℝ), a ≤ b * Real.sqrt r / 2 →
      Summable (fun x => firstIntegrationSpatialWeight a x *
        ‖firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun r j x‖) ∧
      firstIntegrationExternalWeightedL1 a
        (firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun r j) ≤
        M * r ^ (j : ℕ))
    (cut : ι → TorusFirstStepCutoff)
    (hcut : ∀ w, (cut w).cutoff.weights = (weight w).val.toLiquidHoneycombWeights ∧
      (cut w).profile = firstParametersProfile ∧
      lo ≤ (cut w).cutoff.d.val ∧ (cut w).cutoff.d.val ≤ hi) :
    let u := Real.sqrt (p/16)
    ∃ L : ℝ, 1 ≤ L ∧
      (∀ w : ι, ∀ q : ℝ, 0 ≤ q → q ≤ r →
        ∀ (Γ : AddSubgroup HexCoord) [Fintype (HexCoord ⧸ Γ)]
          (τ : AddChar HexCoord ℂ), (∀ x, ‖τ x‖ = 1) →
        ∀ (W : HexCoord → ℝ) (B : CorrectGramBlackForm → ℝ),
          (∀ x, W x ≤ Real.sqrt (1 + u^2)) →
          (∀ f, B f ≤ correctGramBlackBound Cg u f) →
        ∀ {n t : ℕ} (S : SelectedPatchSupport n t), (∀ j, S.patch j = none) →
        ∀ v : ℂ, witnessMovingChartEnvelope (cut w).cutoff Γ τ (cut w).profile
          (cut w).cutoff.d.1 q (c * Real.exp q) S v 1 W B ≤ ‖v‖ * L^(2*n)) ∧
      ∀ H > 0, ∃ ε₀ R₀ : {r : ℝ // 0 < r},
        ∀ ε R : {r : ℝ // 0 < r}, ε.1 ≤ ε₀.1 → R₀.1 ≤ R.1 →
        ∃ N : ℕ, ∀ w : ι, ∀ T : RGTorusShape, rgTorusShapeNorm T ≤ H → N ≤ T.scale →
          ∀ P : RGTorusPattern T, rgIsFatTorusPattern T P ε R →
          ∃ ch : TorusFirstTreesInputChart P,
          ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
            (ch.patchMatrix (cut w).cutoff.weights y).det ≠ 0 ∧
            ∀ (W : HexCoord → ℝ) (B : CorrectGramBlackForm → ℝ),
              (∀ x, W x ≤ Real.sqrt (1 + u^2)) →
              (∀ f, B f ≤ correctGramBlackBound Cg u f) →
              ∀ q : ℝ, 0 ≤ q → q ≤ r →
              ∀ v : ℂ, ‖v‖ ≤ Real.exp ((p / 32) * (2 * (rgTorusPatternSize P : ℝ))) →
                witnessMovingChartActivity (cut w) y q (c * Real.exp q) ch v W B ≤
                  Real.exp (-(p / 2) * (rgTorusPatternSize P : ℝ)) := by
  intro u
  have hu : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hu₂ : u ^ 2 = p / 16 := Real.sq_sqrt (by positivity)
  let c' := c * Real.exp 1
  let Ce := 3 * Real.exp 1 * M
  have hc' : 0 ≤ c' := by dsimp [c']; positivity
  have hCe : 0 ≤ Ce := by dsimp [Ce]; positivity
  let a := r
  have ha : 0 < a := hr
  have ha₁ : a ≤ 1 := hrle.trans (min_le_left _ _)
  let L := max (c'*Ce + max 1 (Real.sqrt (1+u^2))) (c'*Ce/Real.sqrt lo + max 1 (Cg/u))
  have hL : 1 ≤ L := by
    dsimp [L]
    exact (le_max_left (1:ℝ) _).trans ((le_add_of_nonneg_left (mul_nonneg hc' hCe)).trans
      (le_max_left _ _))
  let A := 1 + Cg/u + c'*Ce/Real.sqrt lo
  let η := p / (16 * (1 + |Real.log A|))
  have hη : 0 < η := by dsimp [η]; positivity
  have hloss : η * (1/2 + Real.log A) ≤ p/16 := by
    calc
      _ ≤ η * (1 + |Real.log A|) :=
        mul_le_mul_of_nonneg_left (by linarith [le_abs_self (Real.log A)]) hη.le
      _ = _ := by dsimp [η]; field_simp
  have exterior (w : ι) (q : ℝ) (hq : 0 ≤ q) (hqa : q ≤ a)
      (Γ : AddSubgroup HexCoord) [Fintype (HexCoord ⧸ Γ)]
      (τ : AddChar HexCoord ℂ) (hτ : ∀ x, ‖τ x‖ = 1) :=
    witnessFirstStep_torusExterior_of_uniformPlanar firstParametersProfile M b hM hb
      (weight w).val.toLiquidHoneycombWeights (hplanar (weight w).val (weight w).property) (cut w).cutoff.d.val q
        (cut w).cutoff.d.property (cut w).radius_le_half hq (hqa.trans ha₁)
        ((hqa.trans (hrle.trans (min_le_right _ _))).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (hcut w).2.2.1) hb.le) (by norm_num))) Γ
        (τ.compAddMonoidHom Γ.subtype) (fun γ => hτ γ.val)
  refine ⟨L, hL, ?_, ?_⟩
  · intro w q hq hqa Γ inst τ hτ W B hW hB n t S hS v
    obtain ⟨hw, hprof, hrad, _⟩ := hcut w
    rw [hprof]
    have hdeg : c * Real.exp q ≤ c' :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hqa.trans ha₁)) hc
    apply (witnessMovingChartEnvelope_mono (cut w).cutoff firstParametersProfile Γ τ
      S v 1 (cut w).cutoff.d.val W B q q _ c' le_rfl (by positivity) hdeg).trans
    obtain ⟨hwhite, hblack⟩ := exterior w q hq hqa Γ τ hτ
    rw [← hw] at hwhite hblack
    have hd₁ : (cut w).cutoff.d.val ≤ 1 := (cut w).radius_le_half.trans (by norm_num)
    exact (witnessMovingOrdinaryEnvelope_le_of_exterior_sc (cut w).cutoff firstParametersProfile
      lo (cut w).cutoff.d.val q c' Ce Cg u hlo hrad hd₁ hc' hCe Γ τ W B hW hB n t S hS v hwhite
      (fun i => (hblack n t S i).1)).2
  · intro H hH
    obtain ⟨ε₀, R₀, hnode⟩ :=
      torusEntropyPatchesNode_uniformWeights_of_shape H hH hexistence hparity η hη
    refine ⟨ε₀, R₀, ?_⟩
    intro ε R hε hR
    obtain ⟨N, hN⟩ := hnode ε R hε hR
    refine ⟨N, ?_⟩
    intro w T hTH hNT P hP
    obtain ⟨hw, hprof, hrad, hcap⟩ := hcut w
    obtain ⟨x, z, n, t, S, ST, hn, hB, hW, rfl, hcharts, _, hdual, htransform⟩ :=
      hN (weight w).val.toLiquidHoneycombWeights T hTH hNT P hP
    let ch : TorusFirstTreesInputChart P := ⟨x, z, n, t, S, hn, hB, hW, hcharts⟩
    refine ⟨ch, ?_⟩
    intro y hy0 hy1 hy2
    let Γ := torusFirstStepModePeriodLattice T
    let τ := (torusFirstStepOrientationCharacter y)⁻¹
    let det := (ch.patchMatrix (cut w).cutoff.weights y).det
    have hcount : (Fintype.card S.dual.Residual : ℝ) ≤ η * (2 * n) := by
      rw [← hn] at hdual
      nlinarith [mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) n)]
    have hdet : Real.exp ((p - η) * n) ≤ ‖det‖ := by
      have h := (htransform y hy0 hy1 hy2).1
      rw [← hn] at h
      apply le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (sub_le_sub_right (hpress (weight w).val (weight w).property) η) (Nat.cast_nonneg _)))
      simpa only [det, TorusFirstTreesInputChart.patchMatrix, ch, hw] using h
    refine ⟨norm_pos_iff.mp ((Real.exp_pos _).trans_le hdet), ?_⟩
    intro W B hWnorm hBnorm q hq hqa coef hcoef
    have hτ (x : HexCoord) : ‖τ x‖ = 1 := torusFirstStepOrientationCharacter_norm y (-x)
    have hdeg : c * Real.exp q ≤ c' :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hqa.trans ha₁)) hc
    have hcoef' : ‖coef‖ ≤ Real.exp (p / 32 * (2 * n)) := by
      simpa only [hn, rgTorusPatternSize] using hcoef
    obtain ⟨hwhite, hblack⟩ := exterior w q hq hqa Γ τ hτ
    rw [← hw] at hwhite hblack
    change witnessMovingChartEnvelope (cut w).cutoff Γ τ (cut w).profile
      (cut w).cutoff.d.1 q (c * Real.exp q) S coef det W B ≤ _
    rw [hprof]
    apply (witnessMovingChartEnvelope_mono (cut w).cutoff firstParametersProfile Γ τ
      S coef det (cut w).cutoff.d.val W B q q _ c' le_rfl (by positivity) hdeg).trans
    apply (witnessMovingFatEnvelope_le_of_exterior_sc (cut w).cutoff firstParametersProfile
      c' Ce Cg u (cut w).cutoff.d.val q hc' hCe hCg hu (cut w).cutoff.d.property
      Γ τ W B hWnorm hBnorm n t S p η (p/32) coef det hwhite (hblack n t S) hcount hcoef' hdet).trans
    apply Real.exp_le_exp.mpr
    rw [← show n = rgTorusPatternSize P from hn, show -(p / 2) * (n : ℝ) = (-p / 4) * (2 * n) by ring]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hcost : c' * Ce * Real.sqrt (cut w).cutoff.d.val ≤ p / 32 :=
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcap) (mul_nonneg hc' hCe)).trans hsmall
    have hlog : Real.log (1 + Cg/u + c' * Ce / Real.sqrt (cut w).cutoff.d.val) ≤ Real.log A := by
      apply Real.log_le_log (by positivity)
      dsimp only [A]
      exact add_le_add le_rfl (div_le_div_of_nonneg_left (mul_nonneg hc' hCe)
        (Real.sqrt_pos.mpr hlo) (Real.sqrt_le_sqrt hrad))
    have hbudget : η / 2 + η * Real.log (1 + Cg/u + c' * Ce / Real.sqrt (cut w).cutoff.d.val) ≤
        p / 16 := by
      calc
        _ ≤ η / 2 + η * Real.log A := add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog hη.le)
        _ = η * (1 / 2 + Real.log A) := by ring
        _ ≤ _ := hloss
    linarith only [hp, hu₂, hcost, hbudget]

/-- The interval theorem at the single cutoff `d`, with the chart radius `r` below `min 1 (b √d / 2)`
prescribed from outside (the radius of `witnessMovingCompactCharts_of_externalInputs` is existential;
the proof below shows that any `r ≤ min 1 (b √d / 2)` works). -/
theorem witnessMovingCompactCharts_of_externalInputs_scaled
    (K : Set NormalizedLiquidWeight)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (p M b d c Cg : ℝ) (r : ℝ) (hr : 0 < r) (hrle : r ≤ min 1 (b * Real.sqrt d / 2))
    (hp : 0 < p) (hM : 0 < M) (hb : 0 < b)
    (hd : 0 < d) (hc : 0 ≤ c) (hCg : 0 < Cg)
    (hsmall : c * Real.exp 1 * (3 * Real.exp 1 * M) * Real.sqrt d ≤ p / 32)
    (hpress : ∀ w ∈ K, p ≤ freeDimerPressure w.toLiquidHoneycombWeights)
    (hplanar : ∀ (w : NormalizedLiquidWeight), w ∈ K → ∀ (r : ℝ), 0 < r → r ≤ 1 →
      ∀ (j : Fin 2) (a : ℝ), a ≤ b * Real.sqrt r / 2 →
      Summable (fun x => firstIntegrationSpatialWeight a x *
        ‖firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun r j x‖) ∧
      firstIntegrationExternalWeightedL1 a
        (firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun r j) ≤
        M * r ^ (j : ℕ))
    (cut : K → TorusFirstStepCutoff)
    (hcut : ∀ w, (cut w).cutoff.weights = w.val.toLiquidHoneycombWeights ∧
      (cut w).profile = firstParametersProfile ∧ (cut w).cutoff.d.1 = d) :
    let u := Real.sqrt (p/16)
    ∃ L : ℝ, 1 ≤ L ∧
      (∀ w : K, ∀ q : ℝ, 0 ≤ q → q ≤ r →
        ∀ (Γ : AddSubgroup HexCoord) [Fintype (HexCoord ⧸ Γ)]
          (τ : AddChar HexCoord ℂ), (∀ x, ‖τ x‖ = 1) →
        ∀ (W : HexCoord → ℝ) (B : CorrectGramBlackForm → ℝ),
          (∀ x, W x ≤ Real.sqrt (1 + u^2)) →
          (∀ f, B f ≤ correctGramBlackBound Cg u f) →
        ∀ {n t : ℕ} (S : SelectedPatchSupport n t), (∀ j, S.patch j = none) →
        ∀ v : ℂ, witnessMovingChartEnvelope (cut w).cutoff Γ τ (cut w).profile
          (cut w).cutoff.d.1 q (c * Real.exp q) S v 1 W B ≤ ‖v‖ * L^(2*n)) ∧
      ∀ H > 0, ∃ ε₀ R₀ : {r : ℝ // 0 < r},
        ∀ ε R : {r : ℝ // 0 < r}, ε.1 ≤ ε₀.1 → R₀.1 ≤ R.1 →
        ∃ N : ℕ, ∀ w : K, ∀ T : RGTorusShape, rgTorusShapeNorm T ≤ H → N ≤ T.scale →
          ∀ P : RGTorusPattern T, rgIsFatTorusPattern T P ε R →
          ∃ ch : TorusFirstTreesInputChart P,
          ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
            (ch.patchMatrix (cut w).cutoff.weights y).det ≠ 0 ∧
            ∀ (W : HexCoord → ℝ) (B : CorrectGramBlackForm → ℝ),
              (∀ x, W x ≤ Real.sqrt (1 + u^2)) →
              (∀ f, B f ≤ correctGramBlackBound Cg u f) →
              ∀ q : ℝ, 0 ≤ q → q ≤ r →
              ∀ v : ℂ, ‖v‖ ≤ Real.exp ((p / 32) * (2 * (rgTorusPatternSize P : ℝ))) →
                witnessMovingChartActivity (cut w) y q (c * Real.exp q) ch v W B ≤
                  Real.exp (-(p / 2) * (rgTorusPatternSize P : ℝ)) := by
  exact witnessMovingCompactCharts_of_cutoffInterval_scaled K id hexistence hparity p M b d d c Cg r hr hrle
    hp hM hb hd hc hCg hsmall hpress hplanar cut (fun w =>
      ⟨(hcut w).1, (hcut w).2.1, (hcut w).2.2.ge, (hcut w).2.2.le⟩)

end TiltedIsing.Impl.RG.Weak51

