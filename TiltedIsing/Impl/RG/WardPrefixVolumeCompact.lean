-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardPrefixTransport
public import TiltedIsing.Impl.RG.WardRetainedVacuumCompact
import TiltedIsing.Impl.RG.WardNestedLimitFamily
import TiltedIsing.Impl.RG.WardNormalizedMarksCompact
import TiltedIsing.Impl.RG.WardAdaptedTest
import TiltedIsing.Impl.RG.WardUVScalarCompact
import TiltedIsing.Impl.Reference.C3WardFixedPeriodSplit
import TiltedIsing.Impl.RG.ReferenceLatticeWardWidthParameters

/-! # The fixed-stop Ward volume limit on one compact-family disc -/

public section

open Filter Metric Set
open scoped NNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference GMT20Parameters Packet7R1 TwoBlock

/-- The tested Ward plane value depends on the normalized unit Gaussian,
whose multiplier is independent of the supplied Ward parameters. -/
private theorem wardTestedPlaneValue_eq_of_unitGaussian
    (D : AdaptedInfraredCutoffData) (P Q : GMT20WardTorusParameters)
    (a b : ℤˣ) (φ : (ℝ × ℝ) → ℂ) (g : ℂ) :
    packet7C3WardTestedPlaneValue D P a b φ g = packet7C3WardTestedPlaneValue D Q a b φ g := by
  have hP := referenceLatticeWardWithGaussianWidth_hasWidth P 1 zero_lt_one
  have hQ := referenceLatticeWardWithGaussianWidth_hasWidth Q 1 zero_lt_one
  have h : (referenceLatticeWardWithGaussianWidth P 1 zero_lt_one).adaptedPotentialFourier =
      (referenceLatticeWardWithGaussianWidth Q 1 zero_lt_one).adaptedPotentialFourier :=
    funext fun p => (hP p).trans (hQ p).symm
  unfold packet7C3WardTestedPlaneValue
  dsimp only
  rw [h]

/-- The UV-first full Ward volume limit splits at every fixed guarded stop.
The signed UV volume limit identifies the subtracted UV plane scalar, and
the disc precedes the chart, profiles and stop. -/
theorem packet8WardPrefix_volume_on_compact_of_signedUV
    (G₀ : AdaptedInfraredCutoffData)
    (hχ₀ : ∀ q, G₀.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (P : GMT20WardTorusParameters)
    {lo hi d₀ : ℝ} (hlo : 0 < lo) (hd₀ : 0 < d₀)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ R : ℝ, 0 < R ∧ ∀ (D : AdaptedInfraredCutoffData),
      (∀ q, D.shell.chi q = GMT17Native.chartProfile (momentumNorm q)) →
      packet7InitialRadius D / 2 ∈ Icc lo hi → d₀ ≤ (packet7C3Parameters D).discriminant →
      ∀ (g r : ℝ), (g : ℂ) ∈ ball 0 R →
        (∀ k, ‖nativeStepRatio D (g : ℂ) k‖ < 1) →
        (∀ k, ∀ᶠ L : ℝ in atTop, nativeReceivingVacuum D (g : ℂ) L k ≠ 0) →
        ∀ (a b : Bool) (ψ : ℝ × ℝ → ℝ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)),
          Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂ →
          let A := packet7C3Parameters D
          let J := packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂
          let f₁ L := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₁)
          let f₂ L := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₂)
          let S L := packet7C3WardTestedShellScalar D (g : ℂ) L
            (packet8ChiralitySign a) (packet8ChiralitySign b) (f₁ L) (f₂ L)
          let T L := packet7C3WardTestedTerminalScalar D (g : ℂ) L
            (packet8ChiralitySign a) (packet8ChiralitySign b) (f₁ L) (f₂ L)
          let φ p := packet8ProfileFourier J₁ (A.chart (-p)) * packet8ProfileFourier J₂ (A.chart p)
          let value := packet7C3WardTestedPlaneValue D (A.toWard g)
            (packet8ChiralitySign a) (packet8ChiralitySign b) φ (g : ℂ)
          Tendsto (packet9UVScalarAt D g J) atTop (𝓝 (packet9PlaneUVScalar D g J)) →
          ∀ H, Tendsto (fun L : Ici (1 : ℝ) => (∑ j ∈ Finset.range H, S L.val j) + T L.val H)
            atTop (𝓝 (value - packet9PlaneUVScalar D g J)) := by
  obtain ⟨Ro, hRo, hOrd⟩ := packet8WardUVWeight_ordinary_coord_tendstoUniformlyOn_compact
    (hi := hi) hlo hd₀ ε hε hsmall
  obtain ⟨Rv, hRv, hRetained⟩ := packet8WardRetainedZero_vacuum_ne_zero_on_compact
    G₀ hχ₀ P (hi := hi) hlo hd₀ ε hε hsmall
  obtain ⟨Rn, hRn, hNested⟩ := packet8WardZeroStop_labelledTestedNestedLimit_on_family G₀ hχ₀ P
  obtain ⟨Ru, hRu, hUV⟩ := packet8WardUV_cutoff_tendsto_on_compact (hi := hi) hlo hd₀ ε hε hsmall
  obtain ⟨Rm, hRm, hMixed⟩ := packet8WardUV_normalizedMixed_tendsto_on_compact
    (hi := hi) hlo hd₀ ε hε hsmall
  obtain ⟨Rs, hRs, hSingleton⟩ := packet8WardUV_normalizedSingleton_tendsto_on_compact
    (hi := hi) hlo hd₀ ε hε hsmall
  let R₁ := min Ro (min Ru (min Rm Rs))
  let R := min (R₁ : ℝ) (min Rv (d₀ * Rn))
  have hR₁ : 0 < R₁ := lt_min hRo (lt_min hRu (lt_min hRm hRs))
  refine ⟨R, lt_min (NNReal.coe_pos.mpr hR₁) (lt_min hRv (mul_pos hd₀ hRn)), ?_⟩
  intro D hχ hWidth hDisc g r hg hRatio hVac a b ψ J₁ J₂ hTest A J f₁ f₂ S T φ value hUVPlane H
  have hg₁ : ‖(g : ℂ)‖₊ < R₁ := NNReal.coe_lt_coe.mp
    (mem_ball_zero_iff.mp (ball_subset_ball (min_le_left _ _) hg))
  have hgO : (g : ℂ) ∈ ball 0 (Ro : ℝ) := mem_ball_zero_iff.mpr
    (NNReal.coe_lt_coe.mpr (hg₁.trans_le (min_le_left _ _)))
  have hgU := hg₁.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hgM := hg₁.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hgS := hg₁.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hgV : (g : ℂ) ∈ ball 0 Rv :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hg
  have hA : 0 < A.discriminant := A.discriminant_pos
  have hgN : ‖(g : ℂ) / (A.discriminant : ℂ)‖ < Rn := by
    simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA, div_lt_iff₀ hA]
    have hgabs := mem_ball_zero_iff.mp hg
    rw [Complex.norm_real, Real.norm_eq_abs] at hgabs
    refine hgabs.trans_le (((min_le_right _ _).trans (min_le_right _ _)).trans ?_)
    rw [mul_comm Rn]
    exact mul_le_mul_of_nonneg_right hDisc hRn.le
  have hVal : Tendsto (fun L : Ici (1 : ℝ) => L.val) atTop atTop :=
    (tendsto_comp_val_Ici_atTop (f := id) (a := (1 : ℝ))).mpr tendsto_id
  have hLarge : ∀ᶠ L : Ici (1 : ℝ) in atTop, max 1 lo⁻¹ ≤ L.val :=
    hVal.eventually (eventually_ge_atTop _)
  let ω₁ := packet8ChiralitySign a
  let ω₂ := packet8ChiralitySign b
  let W (L : Ici (1 : ℝ)) (N : ℕ) :=
    packet7C3WardZeroStopWeights D g L.val N ω₁ ω₂ (packet8ProfileFourier J₁) (packet8ProfileFourier J₂)
  have hVacUV : ∀ᶠ L : Ici (1 : ℝ) in atTop, ∀ᶠ N : ℤ in atTop,
      scalarPart (gmt20NativeUVWeight A packet7C3UVProfile (packet7InitialRadius D)
        packet7Gaussian g L.val N) ≠ 0 :=
    hLarge.mono fun L hL => (hRetained D hχ hWidth hDisc L.val hL).1.mono fun _ hv => hv _ hgV
  obtain ⟨_, _, hφ, hcφ, hzero, _⟩ := packet8WardAdaptedTest_of_profiles A hTest
  obtain ⟨V, hV, hVplane⟩ := hNested D hχ g hgN ω₁ ω₂
    (packet8ProfileFourier J₁) (packet8ProfileFourier J₂) hφ hcφ hzero hVacUV
  change Tendsto V atTop (𝓝 (packet7C3WardTestedPlaneValue D P ω₁ ω₂ φ g)) at hVplane
  rw [wardTestedPlaneValue_eq_of_unitGaussian D P (A.toWard g)] at hVplane
  have hShell := packet8WardPrefix_guards_of_receivingVacua D g hRatio hVac ω₁ ω₂ f₁ f₂ H
  have hCut := hVal.eventually (hUV D hWidth hDisc g r hgU a b ψ J₁ J₂ hTest)
  have hLeftRight := hVal.eventually (hSingleton D hWidth hDisc g r hgS a b ψ J₁ J₂ hTest)
  have hMixed' := hVal.eventually (hMixed D hWidth hDisc g r hgM a b ψ J₁ J₂ hTest)
  have hUVVol := hUVPlane.comp hVal
  refine (hVplane.sub hUVVol).congr' ?_
  filter_upwards [hV, hShell, hCut, hLeftRight, hMixed', hLarge] with
    L hVL hSL hCL hLR hML hL
  have hLpos : 0 < L.val := zero_lt_one.trans_le L.property
  have hSide : 1 ≤ (packet7InitialRadius D/2) * L.val := by
    have hl := (le_max_right (1 : ℝ) lo⁻¹).trans hL
    rw [inv_eq_one_div] at hl
    calc
      1 ≤ lo * L.val := by simpa only [mul_comm] using (div_le_iff₀ hlo).mp hl
      _ ≤ _ := mul_le_mul_of_nonneg_right hWidth.1 hLpos.le
  obtain ⟨hUVg, _, hZero⟩ := hRetained D hχ hWidth hDisc L.val hL
  have hUVi := hUVg.mono fun _ h => h _ hgV
  have hGuards := packet7C3WardRetainedGuards_of_initialVacuum_and_shellGuards
    D g L.val hLpos ω₁ ω₂ (f₁ L.val) (f₂ L.val) H hUVi (hZero g hgV) hSL
  have hOrd' := (hOrd D hWidth hDisc hLpos hSide).2
  have hUVn := (tendsto_natCast_atTop_atTop (R := ℤ)).eventually hUVi
  have hSplit := packet7C3WardFixedPeriod_split_of_fullLimit_and_coordinateLimits
    D g L.val hLpos ω₁ ω₂ (packet8ProfileFourier J₁) (packet8ProfileFourier J₂) (V L) H
    (fun u _ _ => ⟨_, (hOrd' u).tendsto_at hgO⟩)
    (fun u hu _ => by simpa only [ite_eq_left (rfl : (0 : Fin 2) = 0), ite_true] using
      (hLR 0 u (Finset.card_pos.mp (by omega : 0 < u.card))))
    (fun u hu _ => by simpa only [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] using
      (hLR 1 u (Finset.card_pos.mp (by omega : 0 < u.card))))
    (fun u hu _ => hML u (Finset.card_pos.mp (by omega : 0 < u.card)))
    hUVn hGuards.1 hGuards.2 hVL
  have hUVRead : (limUnder atTop fun N : ℕ => scalarPart (W L N).1.mixedLog) =
      packet9UVScalarAt D g J L.val := hCL.2
  change V L - packet9UVScalarAt D g J L.val = _
  rw [← hUVRead, hSplit.2, add_assoc, add_sub_cancel_left]

end TiltedIsing.Impl.RG.Weak51
