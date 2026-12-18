-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardZeroStopLimit
import all TiltedIsing.Impl.Reference.C3WardZeroStopCarrier
import TiltedIsing.Impl.RG.ReferenceLatticeHigherSourceVacuum
import TiltedIsing.Impl.RG.ReferenceLatticeWardWidthParameters
import TiltedIsing.Impl.RG.ReferenceDensityTorusGreen
import TiltedIsing.Impl.Reference.GMT17PureLocalNilpotent
import Mathlib.MeasureTheory.Group.Integral

/-! # The retained vacuum guard for the C.3 Ward pairing

At the first stop the denominator is the full canonical Ward vacuum
divided by the numerator of the UV normalization.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- The retained vacuum denominator is the full partition function divided
by the guarded UV denominator. It is independent of the marked slots. -/
theorem packet7C3WardZeroStop_vacuum_eq_div_of_uvGuard
    (G : AdaptedInfraredCutoffData)
    (hχ : ∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (g : ℂ) (L : ℝ) (hL : 0 < L)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N : ℕ)
    (ω₁ ω₂ : ℤˣ) (Jhat₁ Jhat₂ : (ℝ × ℝ) → ℂ) :
    let W := packet7C3WardZeroStopWeights G g L N ω₁ ω₂ Jhat₁ Jhat₂
    let u := g / ((packet7C3Parameters G).discriminant : ℂ)
    scalarPart W.1.ordinary ≠ 0 →
      scalarPart W.2.ordinary =
        referenceLatticeTorusPartition G.shell.referenceLatticeProfile (L • 1) hB N u
          (gmt20NativeUVTransfer packet7Gaussian L) ∅ / scalarPart W.1.ordinary := by
  intro W u hW
  let a₁ := packet7C3WardPeriodizedFourier G L Jhat₁
  let a₂ := packet7C3WardPeriodizedFourier G L Jhat₂
  let cov := packet7C3RetainedCovariance G L 0
  let E := (partialWick cov).comp substitute.toLinearMap
  let Y := (packet7C3WardUVWeight G g L N ω₁ ω₂ a₁ a₂).ordinary
  have hY : scalarPart Y ≠ 0 := hW
  have hfull : scalarPart (E Y) =
      referenceLatticeTorusPartition G.shell.referenceLatticeProfile (L • 1) hB N u
        (gmt20NativeUVTransfer packet7Gaussian L) ∅ := by
    have h₀ := (packet7C3WardFiniteMoments_eq_nativeGaussian G g L N ω₁ ω₂ a₁ a₂).1
    refine h₀.trans ?_
    simpa only [mul_one, map_one, referenceLatticeCarrierWardInsertion_one,
      referenceLatticeTorusPartition] using wardNativeFull_read_exp G hχ g L hL hB N 1
  change scalarPart (partialWick cov (expTrunc (substitute (logNormalized Y)))) =
    referenceLatticeTorusPartition G.shell.referenceLatticeProfile (L • 1) hB N u
      (gmt20NativeUVTransfer packet7Gaussian L) ∅ / scalarPart Y
  have hsub (X : Alg (irDim (packet7InitialRadius G) L)) :
      expTrunc (substitute X) = substitute (expTrunc X) := by
    simp only [expTrunc, map_sum, map_smul, map_pow]
  rw [hsub, expTrunc_logNormalized hY, map_smul, map_smul, map_smul, smul_eq_mul,
    mul_comm, ← div_eq_mul_inv]
  exact congrArg (fun x : ℂ => x / scalarPart Y) hfull

/-- At each fixed period the canonical Ward vacuum estimate gives a single
cutoff threshold for all couplings in the common disc and both source labels. -/
theorem packet7C3WardZeroStop_vacuum_eventually_ne_zero_on_disc_of_uvGuard
    (G : AdaptedInfraredCutoffData)
    (hχ : ∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (P : GMT20WardTorusParameters) :
    ∃ ε > (0 : ℝ), ∀ L : ℝ, 1 ≤ L →
      ∀ᶠ N : ℕ in atTop,
        ∀ (g : ℂ), ‖g / ((packet7C3Parameters G).discriminant : ℂ)‖ ≤ ε →
          ∀ (ω₁ ω₂ : ℤˣ) (Jhat₁ Jhat₂ : (ℝ × ℝ) → ℂ),
            let W := packet7C3WardZeroStopWeights G g L N ω₁ ω₂ Jhat₁ Jhat₂
            scalarPart W.1.ordinary ≠ 0 → scalarPart W.2.ordinary ≠ 0 := by
  let V := referenceLatticeWardWithGaussianWidth P 1 zero_lt_one
  let S : Matrix (Fin 2) (Fin 2) ℝ := 1
  let K : Set (Matrix (Fin 2) (Fin 2) ℝ) := {S}
  have hvol : ∀ B ∈ K, referenceLatticeVolume B = 1 := by
    intro B hB
    rw [show B = S from hB]
    simp [S, referenceLatticeVolume]
  have hV : ReferenceLatticeWardHasGaussianWidth V 1 :=
    referenceLatticeWardWithGaussianWidth_hasWidth P 1 zero_lt_one
  obtain ⟨ε,hε,H⟩ := referenceLatticeWardVacuum_unitCarrier_eventually_norm_ge_of_gaussianWidth
    V hV zero_lt_one le_rfl G.shell.referenceLatticeProfile K isCompact_singleton hvol
  refine ⟨ε,hε,?_⟩
  intro L hL'
  have hL : 0 < L := zero_lt_one.trans_le hL'
  have hB := referenceLattice_smul_one_det_ne_zero hL.ne'
  have hlimit (g : ℂ) (s : ℝ) (hs : (s • S).det ≠ 0) (N : ℕ)
      (heq : s = L) :
      referenceLatticeTorusPartition G.shell.referenceLatticeProfile (s • S) hs N
        (g / ((packet7C3Parameters G).discriminant : ℂ))
        (fun k => V.adaptedPotentialFourier (referenceLatticePeriodicMomentum (s • S) k)) ∅ =
      referenceLatticeTorusPartition G.shell.referenceLatticeProfile (L • 1) hB N
        (g / ((packet7C3Parameters G).discriminant : ℂ))
        (gmt20NativeUVTransfer packet7Gaussian L) ∅ := by
    subst s
    have hv : (fun k => V.adaptedPotentialFourier (referenceLatticePeriodicMomentum (L • S) k)) =
        gmt20NativeUVTransfer packet7Gaussian L := by
      funext k
      exact packet7C3WardGaussian_eq_native P 1 zero_lt_one L hL k
    rw [hv]
  obtain ⟨d,hd,hdN⟩ := H S (by rfl) (L ^ 2) (one_le_pow₀ hL')
    (referenceLattice_smul_one_det_ne_zero (Real.sqrt_pos.mpr (pow_pos hL 2)).ne')
  filter_upwards [hdN] with N hN
  intro g hg ω₁ ω₂ Jhat₁ Jhat₂ W hW
  have hbound := hN (g / ((packet7C3Parameters G).discriminant : ℂ)) hg
  rw [hlimit g _ _ _ (Real.sqrt_sq hL.le)] at hbound
  rw [packet7C3WardZeroStop_vacuum_eq_div_of_uvGuard G hχ g L hL hB N ω₁ ω₂ Jhat₁ Jhat₂ hW]
  exact div_ne_zero (norm_pos_iff.mp (hd.trans_le hbound)) hW

/-- The retained zero-stop guard at a supplied coupling, before the two
labelled profiles enter the finite readout. -/
theorem packet7C3WardZeroStop_vacuum_eventually_ne_zero_of_uvGuard
    (G : AdaptedInfraredCutoffData)
    (hχ : ∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (P : GMT20WardTorusParameters) :
    ∃ ε > (0 : ℝ), ∀ (g : ℂ), ‖g / ((packet7C3Parameters G).discriminant : ℂ)‖ ≤ ε →
      ∀ L : ℝ, 1 ≤ L → ∀ (ω₁ ω₂ : ℤˣ) (Jhat₁ Jhat₂ : (ℝ × ℝ) → ℂ),
        ∀ᶠ N : ℕ in atTop,
          let W := packet7C3WardZeroStopWeights G g L N ω₁ ω₂ Jhat₁ Jhat₂
          scalarPart W.1.ordinary ≠ 0 → scalarPart W.2.ordinary ≠ 0 := by
  obtain ⟨ε, hε, H⟩ := packet7C3WardZeroStop_vacuum_eventually_ne_zero_on_disc_of_uvGuard G hχ P
  exact ⟨ε, hε, fun g hg L hL ω₁ ω₂ Jhat₁ Jhat₂ =>
    (H L hL).mono fun _ hN => hN g hg ω₁ ω₂ Jhat₁ Jhat₂⟩

private theorem wardSameMultiplier_even
    (P : GMT20WardTorusParameters) {w : ℝ} (hP : ReferenceLatticeWardHasGaussianWidth P w)
    (u : ℂ) (ω : Bool) : Function.Even (packet7C3WardSameMultiplier P u ω) := by
  intro p
  have hv : P.adaptedPotentialFourier (-p) = P.adaptedPotentialFourier p := by
    rw [hP (-p), hP p]
    simp [referenceLatticeWardGaussianWidthWeight]
  have hd : referenceDensityShellDispersion ω (-p) = -referenceDensityShellDispersion ω p := by
    rw [referenceDensityShellDispersion_eq_linearMap]
    exact map_neg (referenceDensityShellDispersionLinearMap ω) p
  simp only [packet7C3WardSameMultiplier, hv, hd, star_neg, mul_neg, neg_div_neg_eq]

/-- The equal-label Ward limit requires only the eventual UV vacuum guard.
The additional retained guard is paid by the explicit canonical vacuum. -/
theorem packet7C3WardZeroStop_testedNestedLimit_of_uvGuard
    (G : AdaptedInfraredCutoffData)
    (hχ : ∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (P : GMT20WardTorusParameters) :
    let V := referenceLatticeWardWithGaussianWidth P 1 zero_lt_one
    let A := packet7C3Parameters G
    ∃ ε > (0 : ℝ), ∀ (g : ℂ), ‖g / (A.discriminant : ℂ)‖ < ε →
      ∀ (ω : ℤˣ) (Jhat₁ Jhat₂ : (ℝ × ℝ) → ℂ),
        let φ p := Jhat₁ (A.chart (-p)) * Jhat₂ (A.chart p)
        Continuous φ → HasCompactSupport φ → φ 0 = 0 →
        let W (L : Set.Ici (1 : ℝ)) (N : ℕ) :=
          packet7C3WardZeroStopWeights G g L.val N ω ω Jhat₁ Jhat₂
        (∀ L, ∀ᶠ N in atTop, scalarPart (W L N).1.ordinary ≠ 0) →
        let Δ := (A.discriminant : ℂ)
        let n := packet7C3WardInitialDensity G g ω
        let τ := -g / (((4 * Real.pi : ℝ) : ℂ) * Δ)
        let c := (((4 * Real.pi : ℝ) : ℂ) * Δ * n ^ 2)⁻¹
        let d p := A.dispersion ω (A.chart p)
        ∃ U : Set.Ici (1 : ℝ) → ℂ,
          (∀ L, Tendsto (fun N => scalarPart (W L N).1.mixedLog + scalarPart (W L N).2.mixedLog)
            atTop (𝓝 (U L))) ∧
          Tendsto U atTop (𝓝 ((((4 * Real.pi ^ 2 : ℝ) : ℂ))⁻¹ *
            ∫ p, φ p * (c / (1 - τ ^ 2 * (V.adaptedPotentialFourier p) ^ 2) *
              (star (d p) / d p)))) := by
  intro V A
  obtain ⟨ε, hε, H⟩ := packet7C3WardZeroStop_testedNestedLimit_of_guards G hχ P
  obtain ⟨ε', hε', H'⟩ := packet7C3WardZeroStop_vacuum_eventually_ne_zero_of_uvGuard G hχ P
  refine ⟨min ε ε', lt_min hε hε', ?_⟩
  intro g hg ω Jhat₁ Jhat₂ φ hφ hc hz W hUV Δ n τ c d
  have hc' : HasCompactSupport (fun p : ℝ × ℝ => φ (-p)) :=
    hc.comp_homeomorph (Homeomorph.neg (ℝ × ℝ))
  have hguards (L : Set.Ici (1 : ℝ)) : ∀ᶠ N in atTop,
      scalarPart (W L N).1.ordinary ≠ 0 ∧ scalarPart (W L N).2.ordinary ≠ 0 := by
    have hT := H' g (hg.le.trans (min_le_right _ _)) L.val L.property ω ω Jhat₁ Jhat₂
    filter_upwards [hUV L, hT] with N hN hretained
    exact ⟨hN, hretained hN⟩
  have hφ' : Continuous (fun p : ℝ × ℝ => Jhat₁ (A.chart p) * Jhat₂ (A.chart (-p))) := by
    simpa only [Function.comp_def, φ, neg_neg] using hφ.comp continuous_neg
  have hc'' : HasCompactSupport (fun p : ℝ × ℝ => Jhat₁ (A.chart p) * Jhat₂ (A.chart (-p))) := by
    simpa only [φ, neg_neg] using hc'
  obtain ⟨U, hU, hPlane⟩ := H g (hg.trans_le (min_le_left _ _)) ω Jhat₁ Jhat₂ hφ' hc''
    (by simpa only [φ, neg_zero] using hz) hguards
  refine ⟨U, hU, ?_⟩
  let K p := c / (1 - τ ^ 2 * (V.adaptedPotentialFourier p) ^ 2) * (star (d p) / d p)
  have hK : Function.Even K := by
    have hV := referenceLatticeWardWithGaussianWidth_hasWidth P 1 zero_lt_one
    have h (p : ℝ × ℝ) : K p = packet7C3WardLabelCalibration G g ω ^ 2 *
        packet7C3WardSameMultiplier V (g / Δ) (decide (ω = 1)) p :=
      (packet7C3WardSameMultiplier_calibrated G V g ω p).symm
    intro p
    rw [h, h, wardSameMultiplier_even V hV]
  have hPair : (∫ p, Jhat₁ (A.chart p) * Jhat₂ (A.chart (-p)) * K p) = ∫ p, φ p * K p := by
    rw [← integral_neg_eq_self (f := fun p => φ p * K p)]
    exact integral_congr_ae (Eventually.of_forall fun p => by simp only [φ, neg_neg, hK p])
  change Tendsto U atTop (𝓝 ((((4 * Real.pi ^ 2 : ℝ) : ℂ))⁻¹ *
    ∫ p, Jhat₁ (A.chart p) * Jhat₂ (A.chart (-p)) * K p)) at hPlane
  rwa [hPair] at hPlane

end TiltedIsing.Impl.Reference
