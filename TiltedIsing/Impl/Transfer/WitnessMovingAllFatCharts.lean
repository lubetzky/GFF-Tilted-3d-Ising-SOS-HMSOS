-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMovingChartEnvelope
public import TiltedIsing.Impl.Transfer.WitnessMovingSlotSplit
public import TiltedIsing.Impl.RG.FirstStepFamilyScale
import TiltedIsing.Impl.RG.TorusFirstTreesFatChartSelection
import Mathlib.Tactic

/-! # The all-fat pressure margin at the moving exterior radius -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge

/-- The outer fat-chart cutoff at a given pressure floor and upper bound
on the representative degree weight (the proof of Lemma 5.27 [`lem:moving-first-integration`]; §5.5.2 [`sec:finite-volume-sources`]). -/
@[expose] noncomputable def witnessMovingFatCutoffCap (p c : ℝ) : ℝ :=
  firstStepFamilyMarginScale p (c * Real.exp 1 * witnessMovingFatExteriorMass firstParametersProfile)

theorem witnessMovingFatCutoffCap_pos {p c : ℝ} (hp : 0 < p) :
    0 < witnessMovingFatCutoffCap p c :=
  firstStepFamilyMarginScale_pos hp

theorem witnessMovingFatCutoffCap_le {p q c b : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hc : 0 ≤ c) (hcb : c ≤ b) :
    witnessMovingFatCutoffCap p b ≤ witnessMovingFatCutoffCap q c := by
  unfold witnessMovingFatCutoffCap firstStepFamilyMarginScale
  have hmass := (witnessMovingFatExteriorMass_pos firstParametersProfile).le
  have hcost : c * Real.exp 1 * witnessMovingFatExteriorMass firstParametersProfile ≤
      b * Real.exp 1 * witnessMovingFatExteriorMass firstParametersProfile :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcb (Real.exp_nonneg _)) hmass
  have hc₀ : 0 ≤ c * Real.exp 1 * witnessMovingFatExteriorMass firstParametersProfile :=
    mul_nonneg (mul_nonneg hc (Real.exp_nonneg _)) hmass
  have hb₀ := hc₀.trans hcost
  rw [abs_of_nonneg hc₀, abs_of_nonneg hb₀]
  have hdenC : 0 < 32 * (c * Real.exp 1 * witnessMovingFatExteriorMass firstParametersProfile + 1) := by
    positivity
  have hdenB : 0 < 32 * (b * Real.exp 1 * witnessMovingFatExteriorMass firstParametersProfile + 1) := by
    positivity
  apply min_le_min le_rfl
  apply pow_le_pow_left₀ (div_nonneg hp hdenB.le)
  exact (div_le_div_of_nonneg_right hpq hdenB.le).trans
    (div_le_div_of_nonneg_left (hp.trans hpq) hdenC (by linarith))

/-- Every fat support, including a marked support, has a cut-open chart with a
negative pressure margin for the moving Gram vectors. The radius cap is chosen
before the fast family and its Gram constant (the proof of Lemma 5.27 [`lem:moving-first-integration`]; the proof of Proposition 5.46 [`prop:witness-first-integration`]). -/
theorem witnessMovingAllFatCharts_of_externalInputs
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (c : ℝ) (hc : 0 ≤ c) :
    ∃ dmax > 0, witnessMovingFatCutoffCap (freeDimerPressure w) c ≤ dmax ∧
    ∀ cut : TorusFirstStepCutoff,
      cut.cutoff.weights = w → cut.profile = firstParametersProfile →
      cut.cutoff.d.1 ≤ dmax → ∀ Cg : ℝ, 0 < Cg →
      ∃ a > 0, a ≤ 1 ∧
        ∀ H > 0, ∃ ε₀ R₀ : {r : ℝ // 0 < r},
          ∀ ε R : {r : ℝ // 0 < r}, ε.1 ≤ ε₀.1 → R₀.1 ≤ R.1 →
          ∃ N : ℕ, ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H → N ≤ T.scale →
          ∀ P : RGTorusPattern T, rgIsFatTorusPattern T P ε R →
          ∃ ch : TorusFirstTreesInputChart P,
          ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
            (ch.patchMatrix cut.cutoff.weights y).det ≠ 0 ∧
            ∀ (W : HexCoord → ℝ) (B : CorrectGramBlackForm → ℝ),
              (∀ b, W b ≤ Real.sqrt (1 + (Real.sqrt (freeDimerPressure w / 16))^2)) →
              (∀ f, B f ≤ correctGramBlackBound Cg (Real.sqrt (freeDimerPressure w / 16)) f) →
              ∀ q : ℝ, 0 ≤ q → q ≤ a →
              ∀ z : ℂ, ‖z‖ ≤ Real.exp ((freeDimerPressure w / 32) * (2 * (rgTorusPatternSize P : ℝ))) →
                witnessMovingChartActivity cut y q (c * Real.exp q) ch z W B ≤
                  Real.exp (-(freeDimerPressure w / 2) * (rgTorusPatternSize P : ℝ)) := by
  let p := freeDimerPressure w
  have hp : 0 < p := (fatPatternPositivePressure w).2
  let ζ := firstParametersProfile
  let u := Real.sqrt (p / 16)
  have hu : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hu₂ : u ^ 2 = p / 16 := Real.sq_sqrt (by positivity)
  let c' := c * Real.exp 1
  have hc' : 0 ≤ c' := by dsimp [c']; positivity
  let Ce := c' * witnessMovingFatExteriorMass ζ
  obtain ⟨ce, hce, hbound⟩ := witnessMovingFatChartEnvelope_le_of_gram_and_gain ζ c' hc'
  refine ⟨witnessMovingFatCutoffCap p c, witnessMovingFatCutoffCap_pos hp, le_rfl, ?_⟩
  intro cut hw hζ hrad Cg hCg
  let d := cut.cutoff.d.1
  have hd : 0 < d := cut.cutoff.d.property
  have hsmall : Ce * Real.sqrt d ≤ p / 32 :=
    (firstStepFamilyMarginScale_spec hp hd.le hrad (le_refl Ce)).2
  let a := min 1 (ce * Real.sqrt d / 4)
  have ha : 0 < a := lt_min one_pos (by positivity)
  have ha₁ : a ≤ 1 := min_le_left _ _
  let A := 1 + Cg/u + Ce/Real.sqrt d
  let η := p / (16 * (1 + |Real.log A|))
  have hη : 0 < η := by dsimp [η]; positivity
  have hloss : η * (1/2 + Real.log A) ≤ p/16 := by
    calc
      _ ≤ η * (1 + |Real.log A|) :=
        mul_le_mul_of_nonneg_left (by linarith [le_abs_self (Real.log A)]) hη.le
      _ = _ := by dsimp [η]; field_simp
  refine ⟨a, ha, ha₁, ?_⟩
  intro H hH
  obtain ⟨ε₀, R₀, hnode⟩ := torusEntropyPatchesNode_uniformWeights_of_shape H hH hexistence hparity η hη
  refine ⟨ε₀, R₀, ?_⟩
  intro ε R hε hR
  obtain ⟨N, hN⟩ := hnode ε R hε hR
  refine ⟨N, ?_⟩
  intro T hTH hNT P hP
  obtain ⟨x, z, n, t, S, ST, hn, hB, hW, rfl, hcharts, _, hdual, htransform⟩ :=
    hN w T hTH hNT P hP
  let ch : TorusFirstTreesInputChart P := ⟨x, z, n, t, S, hn, hB, hW, hcharts⟩
  refine ⟨ch, ?_⟩
  intro y hy0 hy1 hy2
  let Γ := torusFirstStepModePeriodLattice T
  let τ := (torusFirstStepOrientationCharacter y)⁻¹
  let det := (ch.patchMatrix cut.cutoff.weights y).det
  have hcount : (Fintype.card S.dual.Residual : ℝ) ≤ η * (2 * n) := by
    rw [← hn] at hdual
    nlinarith [mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) n)]
  have hdet : Real.exp ((p - η) * n) ≤ ‖det‖ := by
    have h := (htransform y hy0 hy1 hy2).1
    rw [← hn] at h
    simpa only [det, TorusFirstTreesInputChart.patchMatrix, ch, hw] using h
  refine ⟨norm_pos_iff.mp ((Real.exp_pos _).trans_le hdet), ?_⟩
  intro W B hWnorm hBnorm q hq hqa coef hcoef
  have hτ (x : HexCoord) : ‖τ x‖ = 1 := torusFirstStepOrientationCharacter_norm y (-x)
  have hq₁ : q ≤ 1 := hqa.trans ha₁
  have hqrad : q < ce * Real.sqrt d / 2 := by
    have hqa' := hqa.trans (min_le_right 1 (ce * Real.sqrt d / 4))
    linarith [mul_pos hce (Real.sqrt_pos.mpr hd)]
  have hcoef' : ‖coef‖ ≤ Real.exp (p / 32 * (2 * n)) := by
    simpa only [hn, rgTorusPatternSize] using hcoef
  have hdeg : c * Real.exp q ≤ c' :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hq₁) hc
  unfold witnessMovingChartActivity
  change witnessMovingChartEnvelope cut.cutoff Γ τ cut.profile d q (c * Real.exp q) S coef det W B ≤ _
  rw [hζ]
  apply (witnessMovingChartEnvelope_mono cut.cutoff ζ Γ τ S coef det d W B q q _ c'
    le_rfl (by positivity) hdeg).trans
  apply (hbound cut.cutoff Cg u hCg hu d q hd cut.radius_le_half hq hq₁ hqrad
    Γ τ hτ W B hWnorm hBnorm n t S p η (p / 32) coef det hcount hcoef' hdet).trans
  apply Real.exp_le_exp.mpr
  rw [← show n = rgTorusPatternSize P from hn, show -(p / 2) * (n : ℝ) = (-p / 4) * (2 * n) by ring]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  change -(p - η)/2 + p/32 + (u^2/2 + Ce * Real.sqrt d) + η * Real.log A ≤ -p/4
  nlinarith

end TiltedIsing.Impl.Transfer
end
