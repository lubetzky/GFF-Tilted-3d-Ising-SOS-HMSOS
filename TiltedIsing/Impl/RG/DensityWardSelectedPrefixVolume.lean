-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3SelectedFamily
public import TiltedIsing.Impl.Reference.C3WardZeroStopLimit
public import TiltedIsing.Impl.Reference.C3WardAbsorbed
public import TiltedIsing.Impl.Reference.C3WardCalibratedAnalytic
public import TiltedIsing.Impl.Reference.ReceivingInteraction
import all TiltedIsing.Impl.RG.WardPrefixVolumeCompact
import TiltedIsing.Impl.RG.WardNestedLimitFamily
import TiltedIsing.Impl.RG.WardUVScalarCompact
import TiltedIsing.Impl.RG.DensityWardComplexUVMarkLimits
import TiltedIsing.Impl.Reference.C3WardFixedPeriodSplit
import TiltedIsing.Impl.Reference.W4UniformChartBounds
import Mathlib.Tactic

public section

open Filter Metric Set
open scoped NNReal Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference GMT20Parameters Packet7R1 TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The real full Ward read minus the cutoff-limit UV scalar has the same
volume limit at every guarded fixed stop, on one disc for the selected
charts and all compact Fourier test profiles. -/
theorem selectedWardPrefix_volume_of_UVLimit
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (i₀ : W.weights × DressedSourceParameter s.val b)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ d > 0, ∀ i : W.weights × DressedSourceParameter s.val b,
      let D := packet7C3SelectedChart P i
      let G := packet7C3Parameters D
      ∀ (g : ℝ), |g| < d →
      (∀ k, ‖nativeStepRatio D (g : ℂ) k‖ < 1) →
      (∀ k, ∀ᶠ L : ℝ in atTop, nativeReceivingVacuum D (g : ℂ) L k ≠ 0) →
      ∀ (w₁ w₂ : ℤˣ) (J₁ J₂ : (ℝ × ℝ) → ℂ), HasCompactSupport J₁ → HasCompactSupport J₂ →
      let φ p := J₁ (G.chart (-p)) * J₂ (G.chart p)
      Continuous φ → HasCompactSupport φ → φ 0 = 0 →
      let a₁ L := packet7C3WardPeriodizedFourier D L J₁
      let a₂ L := packet7C3WardPeriodizedFourier D L J₂
      let S L := packet7C3WardTestedShellScalar D (g : ℂ) L w₁ w₂ (a₁ L) (a₂ L)
      let T L := packet7C3WardTestedTerminalScalar D (g : ℂ) L w₁ w₂ (a₁ L) (a₂ L)
      ∀ u : ℂ, Tendsto (fun L : Ici (1 : ℝ) => limUnder atTop fun N : ℕ =>
        scalarPart (packet7C3WardZeroStopWeights D g L.val N w₁ w₂ J₁ J₂).1.mixedLog)
        atTop (𝓝 u) →
      ∀ H, Tendsto (fun L : Ici (1 : ℝ) => (∑ j ∈ Finset.range H, S L.val j) + T L.val H)
        atTop (𝓝 (packet7C3WardTestedPlaneValue D (G.toWard 0) w₁ w₂ φ g - u)) := by
  let D₀ := packet7C3SelectedChart P i₀
  let G₀ := (packet7C3Parameters D₀).toWard 0
  let lo := s.val / (4 * (1 + b*s.val))
  have hlo : 0 < lo := div_pos s.property (mul_pos (by norm_num)
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.hb.le s.property.le)))
  have hs₂ : 0 < s.val^2 := pow_pos s.property 2
  obtain ⟨v, hv, hRetained⟩ := packet8WardRetainedZero_vacuum_ne_zero_on_compact
    D₀ (packet7C3SelectedChart_profile P i₀) G₀ (hi := 1/2) hlo hs₂ ε hε hsmall
  obtain ⟨a, ha, hOrd⟩ := packet8WardUVWeight_ordinary_coord_tendstoUniformlyOn_compact
    (hi := 1/2) hlo hs₂ ε hε hsmall
  obtain ⟨m, hm, hMarks⟩ := wardUVWeight_normalizedMarks_coord_tendsto_on_compact_complex
    (Icc lo (1/2)) isCompact_Icc (fun _ h => hlo.trans_le h.1) (s.val^2) hs₂
  obtain ⟨f, hf, hFull⟩ :=
    packet8WardZeroStop_labelledTestedNestedLimit_on_family D₀ (packet7C3SelectedChart_profile P i₀) G₀
  let d := min (s.val^2*f) (min v (min (a : ℝ) m))
  refine ⟨d, lt_min (mul_pos hs₂ hf) (lt_min hv (lt_min (NNReal.coe_pos.mpr ha) hm)), ?_⟩
  intro i D G g hg hRatio hVac w₁ w₂ J₁ J₂ hJ₁ hJ₂ φ hφ hc hZero a₁ a₂ S T u hUV H
  have hWidth := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  have hDisc := packet7W4_selectedChart_discriminant_ge P i
  have hg' : ‖(g : ℂ)‖ < d := by simpa using hg
  have hgV : (g : ℂ) ∈ ball 0 v :=
    mem_ball_zero_iff.mpr (hg'.trans_le ((min_le_right ..).trans (min_le_left ..)))
  have hgM : (g : ℂ) ∈ ball 0 m :=
    mem_ball_zero_iff.mpr (hg'.trans_le ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))))
  have hgA : (g : ℂ) ∈ ball 0 (a : ℝ) :=
    mem_ball_zero_iff.mpr (hg'.trans_le ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))))
  have hgF : ‖(g : ℂ) / (G.discriminant : ℂ)‖ < f := by
    have hΔ : 0 < G.discriminant := hs₂.trans_le hDisc
    rw [norm_div, Complex.norm_of_nonneg hΔ.le, div_lt_iff₀ hΔ]
    exact (hg'.trans_le (min_le_left ..)).trans_le
      ((mul_le_mul_of_nonneg_right hDisc hf.le).trans_eq (mul_comm _ _))
  have hχ := packet7C3SelectedChart_profile P i
  have hVal : Tendsto (fun L : Ici (1 : ℝ) => L.val) atTop atTop :=
    (tendsto_comp_val_Ici_atTop (f := id) (a := (1 : ℝ))).mpr tendsto_id
  have hLarge := hVal.eventually (eventually_ge_atTop (max 1 lo⁻¹))
  have hVacUV := hLarge.mono fun L hL => (hRetained D hχ hWidth hDisc L.val hL).1.mono
    fun _ h => h _ hgV
  obtain ⟨full, hCut, hPlane⟩ := hFull D hχ g hgF w₁ w₂ J₁ J₂ hφ hc hZero hVacUV
  change Tendsto full atTop (𝓝 (packet7C3WardTestedPlaneValue D G₀ w₁ w₂ φ g)) at hPlane
  rw [wardTestedPlaneValue_eq_of_unitGaussian D G₀ (G.toWard 0)] at hPlane
  let ω : Fin 2 → ℤˣ := ![w₁, w₂]
  let J : Fin 2 → (ℝ × ℝ) → ℂ := ![J₁, J₂]
  have hJ (k : Fin 2) : HasCompactSupport (J k) := by fin_cases k <;> assumption
  have hMarks' := hVal.eventually ((hMarks D hWidth hDisc).mono fun _ h => h ω J hJ g hgM)
  have hShell := packet8WardPrefix_guards_of_receivingVacua D g hRatio hVac w₁ w₂ a₁ a₂ H
  refine (hPlane.sub hUV).congr' ?_
  filter_upwards [hCut, hLarge, hVacUV, hMarks', hShell] with L hCutL hLargeL hVacL hMarksL hShellL
  have hLpos : 0 < L.val := zero_lt_one.trans_le L.property
  have hSide : 1 ≤ (packet7InitialRadius D / 2) * L.val := by
    have h := ((le_max_right (1 : ℝ) lo⁻¹).trans hLargeL)
    rw [inv_eq_one_div] at h
    calc
      1 ≤ lo * L.val := by simpa only [mul_comm] using (div_le_iff₀ hlo).mp h
      _ ≤ _ := mul_le_mul_of_nonneg_right hWidth.1 hLpos.le
  have hZeroVac := (hRetained D hχ hWidth hDisc L.val hLargeL).2.2 g hgV
  have hGuards := packet7C3WardRetainedGuards_of_initialVacuum_and_shellGuards
    D g L.val hLpos w₁ w₂ (a₁ L.val) (a₂ L.val) H hVacL hZeroVac hShellL
  obtain ⟨hMix, hLeft, hRight⟩ := hMarksL
  have hOrdL := (hOrd D hWidth hDisc hLpos hSide).2
  have hVacN := (tendsto_natCast_atTop_atTop (R := ℤ)).eventually hVacL
  have hSplit := packet7C3WardFixedPeriod_split_of_fullLimit_and_coordinateLimits
    D g L.val hLpos w₁ w₂ J₁ J₂ (full L) H
    (fun q _ _ => ⟨_, (hOrdL q).tendsto_at hgA⟩)
    (fun q _ _ => show ∃ d, Tendsto _ atTop (𝓝 d) from hLeft q)
    (fun q _ _ => show ∃ d, Tendsto _ atTop (𝓝 d) from hRight q)
    (fun q _ _ => show ∃ d, Tendsto _ atTop (𝓝 d) from hMix q)
    hVacN hGuards.1 hGuards.2 hCutL
  change full L - _ = _
  rw [hSplit.2]
  abel

end TiltedIsing.Impl.RG.Weak51
