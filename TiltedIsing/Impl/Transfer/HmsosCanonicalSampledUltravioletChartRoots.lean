-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletFatActivity
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletOrdinaryActivity
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletStencil
import Mathlib.Tactic

/-! # Common rooted majorant for the sampled ultraviolet charts -/

public section

namespace TiltedIsing.Impl.Transfer

open Lozenge RG Dimers Filter
open scoped Classical ENNReal Topology

/-- Simultaneous ordinary and fat chart costs for a compact sampled UV
family. The free-source coefficient is paid by the ordinary two-slot
cost. Both interaction costs are paid on the original quotient support,
with enough reserve to multiply by the sources and still keep a positive
size exponent on the combined tree series.

Statement (the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). The compact region and upper bounds on the sampled lines
fix an upper cutoff before the sampled family is selected. Its row and
exterior exponents bound the allowed spatial charge. The lower cutoff
comes before the common source radius and temperature threshold. At each active
temperature, the torus threshold precedes the parameter, weight, physical
cutoff, torus, twist and source support. The same dressed fast family
supplies the actual stencil row, and the two chart costs use the
cutoff of that family. -/
theorem hmsosSampledUVChartRoots_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (W : CoefficientRgCompactLiquidWeightSet) (J₀ M : ℝ) (hJ₀ : 0 ≤ J₀) :
    ∃ dmax u : ℝ, 0 < dmax ∧ 0 < u ∧
      ∀ C : FirstStepFamilyConstants,
        ∃ smax η : ℝ, 0 < smax ∧ 0 < η ∧
          2 * smax ≤ C.rowExponent ∧ 2 * smax ≤ C.externalExponent ∧
          ∀ dmin : ℝ, 0 < dmin →
          ∃ L ρ : ℝ, 1 ≤ L ∧ 0 < ρ ∧
            ∀ᶠ β : ℝ in atTop, let D := F.slice β
              ∀ hβ : β ∈ D.betaRange, ∃ N₀ : ℕ,
              ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
                (cert : RGCoefficientSplitCertificate D β hβ ξ hξ)
                (w : LiquidHoneycombWeights), w ∈ W.weights →
              ∀ (J s : ℝ), dmin ≤ C.scale → C.scale ≤ dmax →
                0 ≤ J → J ≤ J₀ → 0 ≤ s → s ≤ smax →
              ∀ (T : RGTorusShape) (hT : T ∈ D.tori), N₀ ≤ T.scale →
              ∀ (y : Fin 3 → ℂ), y 0 = 1 → (∀ j, ‖y j‖ = 1) →
              ∀ {ι : Type*} (K : FirstStepFamilyData ι C) (m : ι)
                (fast : DressedDispersionSourceFastFamily)
                (z : DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar),
                (∀ x, K.covariance.kernel m x = dressedSourceFastSpatialMatrixElement fast z x) →
              ∃ chart : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P,
                (∀ P, ((chart P).patchMatrix w y).det ≠ 0) ∧
                let thin P := ENNReal.ofReal (hmsosSampledUVOrdinaryActivity
                  (rgTorusPatternSize P) J M C.scale u s
                  (rgTorusLabelledThinCoefficient D β hβ ξ hξ hT cert w y P))
                let fat P := ENNReal.ofReal (hmsosSampledUVFatActivity (chart P).selected
                  J M C.scale u s (rgTorusLabelledFatCoefficient D β hβ ξ hξ hT cert w y P)
                  ((chart P).patchMatrix w y).det)
                (∀ (e : RGTorusEdgeOrbit T) (A : ℂ),
                  hmsosSampledUVOrdinaryActivity (rgTorusPatternSize (torusFirstTreesFreeSourcePattern e))
                    J M C.scale u s (rgBerezinEdgeCoefficient T w y e * (Complex.exp A - 1)) ≤
                    L ^ 2 * ‖rgBerezinEdgeCoefficient T w y e * (Complex.exp A - 1)‖) ∧
                ∀ (S : Finset (RGTorusEdgeOrbit T)) (A : RGTorusEdgeOrbit T → ℂ),
                  (∀ e, ‖A e‖ ≤ ρ) →
                  let Γ := rgPeriodLattice T.basis
                  let k x v := 2 * torusFirstTreesStencilEdge Γ (2 * s)
                    (hmsosSampledUVFastValue T y (sourceFastSetup fast z)) x v
                  let activity := torusFirstTreesCombinedActivity (F := S) w y A
                    (fun P => ENNReal.ofReal ‖rgTorusPatternSourceMultiplier P A‖ * (thin P + fat P))
                    (ENNReal.ofReal (L ^ 2))
                  (∀ x v, k x v = k v x) ∧
                  ∀ x, firstTreePatternSeries torusFirstTreesInputSupport
                    (fun a => ENNReal.ofReal (Real.exp (η * (torusFirstTreesInputSupport a).card)) *
                      activity a) k x ≤ 1 := by
  obtain ⟨p, dmax, u, sFat, hp, hdmax, hu, hsFat, _hpW, hfat⟩ :=
    hmsosSampledUVFatRootedActivity_of_externalInputs F hparity hexistence W J₀ M hJ₀
  refine ⟨dmax, u, hdmax, hu, ?_⟩
  intro C
  let smax := min sFat (min C.rowExponent C.externalExponent / 2)
  let v := p / 32
  let η := p / 64
  let G := 24 * (Real.exp (C.rowExponent * Real.sqrt 2) * C.rowMass)
  have hsmax : 0 < smax := lt_min hsFat
    (half_pos (lt_min C.rowExponent_pos C.externalExponent_pos))
  have hspatial : 2 * smax ≤ min C.rowExponent C.externalExponent := by
    have hcap : smax ≤ min C.rowExponent C.externalExponent / 2 := min_le_right _ _
    linarith
  have hv : 0 < v := by dsimp [v]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hG : 0 < G := by dsimp [G]; positivity [C.rowMass_pos]
  have hres : v + 2 * η = p / 16 := by dsimp [v, η]; ring
  refine ⟨smax, η, hsmax, hη,
    hspatial.trans (min_le_left _ _), hspatial.trans (min_le_right _ _), ?_⟩
  intro dmin hdmin
  obtain ⟨Kt, hKt, ht⟩ := hfat dmin hdmin
  obtain ⟨L, Kn, hL, hKn, hn⟩ :=
    hmsosSampledUVOrdinaryRootedActivity F J₀ M u smax dmin dmax (p / 16)
      hJ₀ hsmax.le hdmin (by positivity)
  obtain ⟨δ, ρ, hδ, hρ, hroot⟩ :=
    hmsosSampledUVReservedRoots_of_interactionMass G (L ^ 2) v η hG (by positivity) hv hη
  let a : ℝ → ℝ := fun β => Kn * Real.exp (-F.c₀ * Real.rpow β (2 / 5))
  let b : ℝ → ℝ := fun β => Kt * Real.exp (-(3 * p / 32) * (F.c₀ * Real.sqrt β))
  have ha : Tendsto a atTop (𝓝 0) := by
    have h := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).const_mul_atTop F.c₀_pos
    simpa only [a, Function.comp_def, mul_zero, neg_mul, Real.rpow_eq_pow] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp h).const_mul Kn
  have hb : Tendsto b atTop (𝓝 0) := by
    have h := (Real.tendsto_sqrt_atTop.const_mul_atTop F.c₀_pos).const_mul_atTop
      (show 0 < 3 * p / 32 by positivity)
    simpa only [b, Function.comp_def, mul_zero, neg_mul] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp h).const_mul Kt
  have hsmall : ∀ᶠ β in atTop, a β + b β ≤ δ := by
    have h := ha.add hb
    rw [zero_add] at h
    exact h.eventually (eventually_le_nhds hδ)
  refine ⟨L, ρ, hL, hρ, ?_⟩
  filter_upwards [ht, hn, hsmall] with β ht hn hsmall
  intro D hβ
  obtain ⟨N₀, ht⟩ := ht hβ
  refine ⟨N₀, ?_⟩
  intro ξ hξ cert w hw J s hdlo hdhi hJ hJhi hs hshi T hT hN y hy₀ hy ι K m fast z hfast
  obtain ⟨B, hzero, hchart, hB⟩ :=
    ht ξ hξ cert w hw C.scale J s hdlo hdhi hJ hJhi hs
      (hshi.trans (min_le_left _ _)) T hT hN y hy₀ hy
  obtain ⟨hthin, hfree⟩ :=
    hn hβ ξ hξ cert w C.scale J s hdlo hdhi hJ hJhi hs hshi T hT y hy
  have hex (P : RGTorusPattern T) :
      ∃ (ch : TorusFirstTreesInputChart P), (ch.patchMatrix w y).det ≠ 0 ∧
        B P = ENNReal.ofReal (hmsosSampledUVFatActivity ch.selected J M C.scale u s
          (rgTorusLabelledFatCoefficient D β hβ ξ hξ hT cert w y P) (ch.patchMatrix w y).det) := by
    by_cases hnz : cert.torusFatPart T hT P = 0
    · refine ⟨TorusFirstTreesInputChart.ordinary P, ?_, ?_⟩
      · rw [TorusFirstTreesInputChart.ordinary_patchMatrix, Matrix.det_one]
        exact one_ne_zero
      · rw [hzero P hnz]
        simp [hmsosSampledUVFatActivity, rgTorusLabelledFatCoefficient, hnz]
    · obtain ⟨x, q, n, t, S, hBlack, hWhite, hSize, hCharts, hDet, hCost⟩ := hchart P hnz
      exact ⟨⟨x, q, n, t, S, hSize, hBlack, hWhite, hCharts⟩, hDet, hCost⟩
  choose chart hdet hcost using hex
  refine ⟨chart, hdet, ?_⟩
  intro thin fat
  refine ⟨hfree, ?_⟩
  intro S A hA Γ k activity
  refine ⟨fun x v => congrArg (2 * ·) (torusFirstTrees_stencilEdge_comm Γ _ _ x v), ?_⟩
  have hrows (x : QuotientHexVertex Γ) : (∑' z, k x z) ≤ ENNReal.ofReal G := by
    have h2s : 2 * s ≤ C.rowExponent :=
      (mul_le_mul_of_nonneg_left hshi (by norm_num)).trans
        (hspatial.trans (min_le_left _ _))
    unfold k
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul_of_nonneg_left (hmsosSampledUVStencil_row_le K m fast z hfast
      T y (2 * s) (by positivity) h2s x) bot_le).trans ?_
    have hm : Real.exp (2 * s * Real.sqrt 2) * C.rowMass ≤
        Real.exp (C.rowExponent * Real.sqrt 2) * C.rowMass :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right h2s (Real.sqrt_nonneg _))) C.rowMass_pos.le
    dsimp only [G]
    rw [← mul_assoc, show (2 : ℝ≥0∞) * 12 = 24 by norm_num,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 24), ENNReal.ofReal_ofNat]
    exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hm) bot_le
  have hb' : Kt * Real.exp (-(3 * p / 32) * D.fatSize β) ≤ b β :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      ((mul_le_mul_of_nonneg_right (F.c₀_bound β hβ) (Real.sqrt_nonneg β)).trans
        (D.fatSize_lower β hβ)) (neg_nonpos.mpr (by positivity)))) hKt.le
  have hr (x : QuotientHexVertex Γ) :
      (∑' P, if x ∈ rgTorusPatternSupport P then
        (thin P + fat P) * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (v + 2 * η))
          (rgTorusPatternSupport P) else 0) ≤ ENNReal.ofReal δ := by
    let weight (P : RGTorusPattern T) :=
      TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (p / 16)) (rgTorusPatternSupport P)
    rw [hres]
    calc
      _ = (∑' P, if x ∈ rgTorusPatternSupport P then thin P * weight P else 0) +
          ∑' P, if x ∈ rgTorusPatternSupport P then B P * weight P else 0 := by
        rw [← ENNReal.tsum_add]
        apply tsum_congr
        intro P
        by_cases hx : x ∈ rgTorusPatternSupport P <;> simp [hx, fat, ← hcost, add_mul, weight]
      _ ≤ ENNReal.ofReal (a β) + ENNReal.ofReal (b β) :=
        add_le_add (hthin x) ((hB x).trans (ENNReal.ofReal_le_ofReal hb'))
      _ ≤ ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by dsimp [a]; positivity) (by dsimp [b]; positivity)]
        exact ENNReal.ofReal_le_ofReal hsmall
  exact hroot T S w y hy A hA k hrows (fun P => thin P + fat P) hr

end TiltedIsing.Impl.Transfer

end
