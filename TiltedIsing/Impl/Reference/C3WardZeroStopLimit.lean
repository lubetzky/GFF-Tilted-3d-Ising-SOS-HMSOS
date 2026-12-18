-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardZeroStopTransfer
public import TiltedIsing.Impl.Reference.C3WardTestedLimit
import TiltedIsing.Impl.RG.ReferenceLatticeBubble
import TiltedIsing.Impl.RG.ReferenceLatticeWardWidthParameters
import Mathlib.Tactic

/-! # Ward evaluation of the guarded zero-stop native readout

The proof of Proposition 5.50 [`thm:sharp-source-flow`]. Evaluate the cutoff limits in the original
canonical length units. The two tested insertions use opposite momenta.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

private theorem wardPeriodicMode_neg (L : ℝ) (k : ℤ × ℤ) :
    packet7C3WardPeriodicMode L (-k) = -packet7C3WardPeriodicMode L k := by
  ext <;> simp [packet7C3WardPeriodicMode]

/-- The actual UV weight and the retained Gaussian weight at depth zero
for the two independent original-chart Fourier profiles. -/
noncomputable def packet7C3WardZeroStopWeights (G : AdaptedInfraredCutoffData) (g : ℂ)
    (L : ℝ) (N : ℕ) (ω₁ ω₂ : ℤˣ) (Jhat₁ Jhat₂ : (ℝ × ℝ) → ℂ) :
    Packet7C3MarkedWeight (irDim (packet7InitialRadius G) L) ×
      Packet7C3MarkedWeight (irDim (packet7InitialRadius G) L) :=
  let a₁ := packet7C3WardPeriodizedFourier G L Jhat₁
  let a₂ := packet7C3WardPeriodizedFourier G L Jhat₂
  let W := packet7C3WardUVWeight G g L N ω₁ ω₂ a₁ a₂
  (W, packet7C3IntegrateMarks (packet7C3RetainedCovariance G L 0)
    (logNormalized W.ordinary) W.normalizedMarks)

/-- Under the eventual finite vacuum guards, the two equal-chirality
tested zero-stop scalars have the UV-first plane limit with the explicit
calibrated Ward multiplier. The canonical coupling threshold precedes
the period, profiles and chirality. -/
theorem packet7C3WardZeroStop_testedNestedLimit_of_guards
    (G : AdaptedInfraredCutoffData)
    (hχ : ∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (P : GMT20WardTorusParameters) :
    let V := referenceLatticeWardWithGaussianWidth P 1 zero_lt_one
    let A := packet7C3Parameters G
    ∃ ε > (0 : ℝ), ∀ (g : ℂ), ‖g / (A.discriminant : ℂ)‖ < ε →
      ∀ (ω : ℤˣ) (Jhat₁ Jhat₂ : (ℝ × ℝ) → ℂ),
        let φ p := Jhat₁ (A.chart p) * Jhat₂ (A.chart (-p))
        Continuous φ → HasCompactSupport φ → φ 0 = 0 →
        let W (L : Set.Ici (1 : ℝ)) (N : ℕ) :=
          packet7C3WardZeroStopWeights G g L.val N ω ω Jhat₁ Jhat₂
        (∀ L, ∀ᶠ N in atTop, scalarPart (W L N).1.ordinary ≠ 0 ∧
          scalarPart (W L N).2.ordinary ≠ 0) →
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
  have hV : ReferenceLatticeWardHasGaussianWidth V 1 :=
    referenceLatticeWardWithGaussianWidth_hasWidth P 1 zero_lt_one
  obtain ⟨ε,hε,H⟩ := packet7C3WardSameMultiplier_testedNestedLimit V zero_lt_one hV
    G.shell.referenceLatticeProfile
  refine ⟨ε,hε,?_⟩
  intro g hg ω Jhat₁ Jhat₂ φ hφ hc hz W hguards Δ n τ c d
  let u := g / Δ
  let ω' := decide (ω = 1)
  obtain ⟨U,hUV,hVol⟩ := H u hg ω' φ hφ hc hz
  let C := packet7C3WardLabelCalibration G g ω
  refine ⟨fun L => C ^ 2 * U L, ?_, ?_⟩
  · intro L
    have hL : 0 < L.val := zero_lt_one.trans_le L.property
    have hB := referenceLattice_smul_one_det_ne_zero hL.ne'
    have hlen : Real.sqrt (L.val ^ 2) = L.val := Real.sqrt_sq hL.le
    have hgrid (k : ℤ × ℤ) :
        referenceLatticePeriodicMomentum (L.val • 1) k = packet7C3WardPeriodicMode L.val k :=
      referenceLatticePeriodicMomentum_smul_one_eq hL.ne' k
    have hVsample : (fun k => V.adaptedPotentialFourier (referenceLatticePeriodicMomentum (L.val • 1) k)) =
        gmt20NativeUVTransfer packet7Gaussian L.val := by
      funext k
      exact packet7C3WardGaussian_eq_native P 1 zero_lt_one L.val hL k
    let R (s : ℝ) (hs : (s • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N : ℕ) :=
      let B := s • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      let p := referenceLatticePeriodicMomentum B
      C ^ 2 * ∑' k, φ (p k) * packet7C3WardTransferCoefficient
        (referenceLatticeDatum G.shell.referenceLatticeProfile B hs N) u
        (fun l => V.adaptedPotentialFourier (p l)) ω' ω' k
    have hR (s : ℝ) (hs : (s • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0)
        (heq : s = L.val) : R s hs = R L.val hB := by
      subst s
      rfl
    have hLlimit : Tendsto (R (Real.sqrt (L.val ^ 2))
        (referenceLattice_smul_one_det_ne_zero (Real.sqrt_pos.mpr (pow_pos hL 2)).ne'))
        atTop (𝓝 (C ^ 2 * U L)) := (hUV L).const_mul (C ^ 2)
    rw [hR _ _ hlen] at hLlimit
    refine hLlimit.congr' ?_
    filter_upwards [hguards L] with N hN
    have hsplit := packet7C3WardFiniteZeroStop_eq_transferSum_of_guards
      G hχ g L.val hL hB N ω ω Jhat₁ Jhat₂ hN.1 hN.2
    dsimp only at hsplit
    dsimp only [W, packet7C3WardZeroStopWeights]
    rw [hsplit, ← pow_two]
    dsimp only [R]
    rw [hVsample]
    simp only [hgrid, φ, wardPeriodicMode_neg, C, ω', u, Δ, A]
  · have h := hVol.const_mul (C ^ 2)
    rw [mul_left_comm (C ^ 2), ← integral_const_mul] at h
    have hpair : (∫ p, C ^ 2 * (φ p * packet7C3WardSameMultiplier V u ω' p)) =
        ∫ p, φ p * (c / (1 - τ ^ 2 * (V.adaptedPotentialFourier p) ^ 2) * (star (d p) / d p)) := by
      apply integral_congr_ae
      filter_upwards [] with p
      rw [mul_left_comm, packet7C3WardSameMultiplier_calibrated G V g ω p]
    rwa [hpair] at h

end TiltedIsing.Impl.Reference
