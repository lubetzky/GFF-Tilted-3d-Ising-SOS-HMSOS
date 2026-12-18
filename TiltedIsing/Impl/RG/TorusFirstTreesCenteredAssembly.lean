-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesFatSpatialBound
public import TiltedIsing.Impl.RG.TorusFirstTreesBulkLimitMajorant
import Mathlib.Tactic

/-! # The centered thin/fat torus support-tree majorant

Use the cutoff selected by the actual fat chart margin also for the thin
inputs. The centered activities allow every descendant to be integrated over all
external positions. Both rates are uniform for any fixed finite row bound.
-/

public section
namespace TiltedIsing.Impl.RG

open Classical Filter Lozenge Dimers
open scoped ENNReal Topology

/-- The thin and fat spatial activities satisfy the rooted support-tree
criterion with one cutoff and one source radius. The activity on the
left of the tree estimate is the sum of the positive thin and fat node
activities (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_actualCenteredThinFatRootedMajorant_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (w : LiquidHoneycombWeights) (c : ℝ) (hc : 0 ≤ c) :
    ∃ (cutoff : TorusFirstStepCutoff) (aThin aFat ρ₀ u Cg Kthin Kfat : ℝ),
      cutoff.cutoff.weights = w ∧ 0 < aThin ∧ 0 < aFat ∧ 0 < ρ₀ ∧
      0 < u ∧ 0 < Cg ∧ 0 < Kthin ∧ 0 < Kfat ∧
      6 * cutoff.cutoff.d.1 < ‖liquidRootPlus w - liquidRootMinus w‖ ∧
      ∀ G : ℝ≥0∞, G ≠ ⊤ →
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange,
        ∃ N₀ : ℕ, ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange),
          ∃ C : RGCoefficientSplitCertificate D β hβ ξ hξ,
          ∀ (T : RGTorusShape) (hT : T ∈ D.tori), N₀ ≤ T.scale →
          ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
          ∀ (A : RGTorusEdgeOrbit T → ℂ), (∀ e, ‖A e‖ ≤ ρ₀) →
          ∀ (τ : AddChar (ℤ × ℤ) ℂ), (∀ x, ‖τ x‖ = 1) →
          ∀ (jBlack jWhite : Fin 2),
            let Γ := rgPeriodLattice T.basis
            let phase : Γ → ℂ := fun γ => τ γ.val
            let data := torusFirstTreesActualSpatialPatternData D β ξ hT w y A
              cutoff phase jBlack jWhite
            let thinData := { data with coefficient := fun P =>
              rgTorusLabelledThinCoefficient D β hβ ξ hξ hT C w y P *
                rgTorusPatternSourceMultiplier P A }
            let thin := fun P => ENNReal.ofReal (torusFirstTreesSpatialCenteredEnvelope
              cutoff.cutoff c aThin thinData P)
            let v := ENNReal.ofReal (freeDimerPressure w / 16)
            let dt := ENNReal.ofReal (Kthin * Real.exp (-D.c₀ * Real.rpow β (2/5)))
            let df := ENNReal.ofReal
              (Kfat * Real.exp (-(3 * freeDimerPressure w / 32) * D.fatSize β))
            ∃ W B, TorusFirstStepCorrectGramRepresentation cutoff.cutoff Γ τ Cg u W B ∧
            ∃ fat : RGTorusPattern T → ℝ≥0∞,
              (∀ P, C.torusFatPart T hT P = 0 → fat P = 0) ∧
              (∀ P, C.torusFatPart T hT P ≠ 0 →
                ∃ x z : ℝ, ∃ n t : ℕ, ∃ S : SelectedPatchSupport n t,
                  ∃ (hB : Set.range S.black =
                      ((torusEntropyPatches_cutOpenSelectedPattern T x z P).black : Set HexCoord))
                    (hW : Set.range S.white =
                      ((torusEntropyPatches_cutOpenSelectedPattern T x z P).white : Set HexCoord)),
                    n = P.1.card ∧
                    (∀ p : Fin t, ∃ V : Finset HexCoord,
                      Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
                        ((V : Set HexCoord) ∪ (V.biUnion (fun x => Finset.univ.image
                          (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)) ∧
                      ∀ i, S.patch i = some p → S.black i ∈ V ∧ S.white i ∈ V) ∧
                    (rgTorusPatchMatrix (torusEntropyPatches_quotientPatchSupport T x z P S hB hW)
                      (torusEntropyPatches_actualBerezinPatchKernel T w y)).det ≠ 0 ∧
                    let ST := torusEntropyPatches_quotientPatchSupport T x z P S hB hW
                    let det := (rgTorusPatchMatrix ST
                      (torusEntropyPatches_actualBerezinPatchKernel T w y)).det
                    let coef := rgTorusLabelledFatCoefficient D β hβ ξ hξ hT C w y P *
                      rgTorusPatternSourceMultiplier P A
                    fat P = ENNReal.ofReal (torusFirstTrees_fatChartEnvelope cutoff.cutoff Γ τ cutoff.profile
                      cutoff.cutoff.d.1 aFat c S coef det W B)) ∧
              TorusFirstTreesThinFatNodeBounds (fun P => thin P + fat P) thin fat v dt df ∧
              ∀ edge : QuotientHexVertex Γ → QuotientHexVertex Γ → ℝ≥0∞,
                (∀ x, (∑' z, edge x z) ≤ G) → ∀ root,
                let series := firstTreePatternSeries rgTorusPatternSupport
                  (fun P => thin P + fat P) edge root
                series ≤ (dt + df) / (1 - 4 * (G * (dt + df) / v)) ∧ series ≠ ⊤ := by
  let p := freeDimerPressure w
  have hp : 0 < p := (fatPatternPositivePressure w).2
  obtain ⟨cutoff, aFat, ρ₀, u, Cg, Kfat, hw, haFat, hρ, hu, hCg, hKfat, hsep, hfat⟩ :=
    torusFirstTrees_actualFatCenteredRootedSum_le_of_externalInputs D hparity hexistence w c hc
  obtain ⟨aThin, Kthin, haThin, hKthin, hthin⟩ :=
    torusFirstTrees_actualThinCenteredRootedSum_le D cutoff c ρ₀ (p/16)
      hc hρ.le (by positivity)
  refine ⟨cutoff, aThin, aFat, ρ₀, u, Cg, Kthin, Kfat,
    hw, haThin, haFat, hρ, hu, hCg, hKthin, hKfat, hsep, ?_⟩
  intro G hG
  let dt (β : ℝ) := Kthin * Real.exp (-D.c₀ * Real.rpow β (2/5))
  let df (β : ℝ) := Kfat * Real.exp (-(3 * p / 32) * D.fatSize β)
  let dfUpper (β : ℝ) := Kfat * Real.exp (-(3 * p / 32) * (D.c₀ * Real.sqrt β))
  have hdt : Tendsto dt atTop (𝓝 0) := by
    have h := ((rgFermionThinRate_tendsto_zero D).pow 2).const_mul Kthin
    convert h using 1
    · funext β
      unfold dt rgFermionThinRate
      rw [← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    · simp
  have hexp : Tendsto (fun β => -(3 * p / 32 * D.c₀) * Real.sqrt β) atTop atBot := by
    have hk : 0 < 3 * p / 32 * D.c₀ := by positivity [D.c₀_pos]
    exact Filter.Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos hk) Real.tendsto_sqrt_atTop
  have hdf : Tendsto dfUpper atTop (𝓝 0) := by
    have he := (Real.tendsto_exp_atBot.comp hexp).const_mul Kfat
    convert he using 1
    · funext β
      simp only [dfUpper, Function.comp_def]
      ring_nf
    · simp
  have hv : 0 < p / 16 := by positivity
  have hlimit : Tendsto (fun β => 4 * (G.toReal * (dt β + dfUpper β) / (p/16))) atTop (𝓝 0) := by
    simpa using (((hdt.add hdf).const_mul G.toReal).div_const (p/16)).const_mul 4
  filter_upwards [hthin, hfat, (tendsto_order.1 hlimit).2 1 zero_lt_one] with β hthin hfat hsmall
  intro hβ
  obtain ⟨N₀, hfat⟩ := hfat hβ
  refine ⟨N₀, ?_⟩
  intro ξ hξ
  obtain ⟨C, hthin⟩ := hthin hβ ξ hξ
  refine ⟨C, ?_⟩
  intro T hT hN y hy0 hy1 hy2 A hA τ hτ jBlack jWhite Γ phase data thinData thin v Δt Δf
  have hy : ∀ j, ‖y j‖ = 1 := by
    intro j
    fin_cases j
    · simp [hy0]
    · exact hy1
    · exact hy2
  obtain ⟨W, B, hrep, fat, hzero, hchart, hfat⟩ := hfat ξ hξ C T hT hN y hy0 hy1 hy2 A hA Γ τ hτ
  have hthin' (root : QuotientHexVertex Γ) :
      (∑' P, if root ∈ rgTorusPatternSupport P then
        thin P * TiltedIsing.Impl.rootedTreeExpWeight v (rgTorusPatternSupport P) else 0) ≤ Δt := by
    simpa only [thin, thinData, data, hw, v, Δt] using
      hthin T hT y hy A hA phase (fun γ => hτ γ.val) jBlack jWhite root
  have hn : TorusFirstTreesThinFatNodeBounds (fun P => thin P + fat P) thin fat v Δt Δf :=
    by
      refine ⟨fun _ => le_rfl, ?_, ?_⟩
      · intro x
        apply le_trans _ (hthin' x)
        apply ENNReal.tsum_le_tsum
        intro P
        by_cases hp : x ∈ rgTorusPatternSupport P <;> simp [hp, v]
      · intro x
        apply le_trans _ (hfat x)
        apply ENNReal.tsum_le_tsum
        intro P
        by_cases hp : x ∈ rgTorusPatternSupport P <;> simp [hp, v]
  refine ⟨W, B, hrep, fat, hzero, hchart, hn, ?_⟩
  have hdfle : df β ≤ dfUpper β := by
    apply mul_le_mul_of_nonneg_left _ hKfat.le
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (D.fatSize_lower β hβ) (neg_nonpos.mpr (by positivity : 0 ≤ 3*p/32))
  have hsmall' : 4 * (G.toReal * (dt β + df β) / (p/16)) < 1 := by
    apply lt_of_le_of_lt _ hsmall
    gcongr
  have hdtpos : 0 ≤ dt β := by unfold dt; positivity
  have hdfpos : 0 ≤ df β := by unfold df; positivity
  have hsmallE : 4 * (G * (Δt + Δf) / v) < 1 := by
    have hh : ENNReal.ofReal (4 * (G.toReal * (dt β + df β) / (p/16))) <
        ENNReal.ofReal 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hsmall'
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_div_of_pos hv,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hG,
      ENNReal.ofReal_add hdtpos hdfpos] at hh
    simpa [dt, df, v, Δt, Δf, p] using hh
  have hfinite : Δt + Δf ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  intro edge hrow root
  exact torusFirstTrees_uniformRootedMajorant_of_thinFatNodeBounds _ thin fat edge
    (p/16) G Δt Δf hv hrow hsmallE hfinite hn root

/-- The sum of the two centered rates has the source stretched-exponential
bound. This uses the lower bound on the minimum fat size. -/
theorem torusFirstTrees_thinFatRate_le_of_lower {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (c₀ : ℝ) (hc₀ : 0 < c₀) (hle : c₀ ≤ D.c₀)
    (w : LiquidHoneycombWeights) (Kthin Kfat : ℝ)
    (ht : 0 ≤ Kthin) (hf : 0 ≤ Kfat) {β : ℝ} (hβ : β ∈ D.betaRange) (hβ₁ : 1 ≤ β) :
    let c := min c₀ ((3 * freeDimerPressure w / 32) * c₀)
    0 < c ∧
      Kthin * Real.exp (-c₀ * Real.rpow β (2/5)) +
        Kfat * Real.exp (-(3 * freeDimerPressure w / 32) * D.fatSize β) ≤
      (Kthin + Kfat) * Real.exp (-c * Real.rpow β (2/5)) := by
  intro c
  have hp := (fatPatternPositivePressure w).2
  let γ := 3 * freeDimerPressure w / 32
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hc : 0 < c := lt_min hc₀ (mul_pos hγ hc₀)
  refine ⟨hc, ?_⟩
  rw [add_mul]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ ht
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Real.rpow_nonneg (by linarith) _)
  · apply mul_le_mul_of_nonneg_left _ hf
    apply Real.exp_le_exp.mpr
    have hpow : Real.rpow β (2/5) ≤ Real.sqrt β := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hβ₁ (by norm_num)
    have hB := (mul_le_mul_of_nonneg_left hpow hc₀.le).trans
      ((mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg β)).trans (D.fatSize_lower β hβ))
    have hm := mul_le_mul_of_nonneg_left hB hγ.le
    have hpow_nonneg : 0 ≤ Real.rpow β (2/5) := Real.rpow_nonneg (zero_le_one.trans hβ₁) _
    have hmin := mul_le_mul_of_nonneg_right
      (show c ≤ γ * c₀ from min_le_right _ _) hpow_nonneg
    have hfinal : c * Real.rpow β (2/5) ≤ γ * D.fatSize β :=
      hmin.trans (by rw [mul_assoc]; exact hm)
    simpa only [neg_mul] using neg_le_neg hfinal

/-- Combine the thin and fat rates for a constant family. -/
theorem torusFirstTrees_thinFatRate_le {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (w : LiquidHoneycombWeights) (Kthin Kfat : ℝ)
    (ht : 0 ≤ Kthin) (hf : 0 ≤ Kfat) {β : ℝ} (hβ : β ∈ D.betaRange) (hβ₁ : 1 ≤ β) :
    let c := min D.c₀ ((3 * freeDimerPressure w / 32) * D.c₀)
    0 < c ∧
      Kthin * Real.exp (-D.c₀ * Real.rpow β (2/5)) +
        Kfat * Real.exp (-(3 * freeDimerPressure w / 32) * D.fatSize β) ≤
      (Kthin + Kfat) * Real.exp (-c * Real.rpow β (2/5)) :=
  torusFirstTrees_thinFatRate_le_of_lower D D.c₀ D.c₀_pos le_rfl w Kthin Kfat ht hf hβ hβ₁

end TiltedIsing.Impl.RG
