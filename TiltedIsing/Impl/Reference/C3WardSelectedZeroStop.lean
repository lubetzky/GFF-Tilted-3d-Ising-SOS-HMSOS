-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardSelectedUVGuard
public import TiltedIsing.Impl.Reference.C3WardVacuumGuard
import all TiltedIsing.Impl.Reference.C3WardVacuumGuard
import all TiltedIsing.Impl.Reference.C3WardZeroStopLimit
import TiltedIsing.Impl.RG.ReferenceLatticeWardWidthParameters
import Mathlib.MeasureTheory.Group.Integral

/-! # The equal-label zero-stop Ward limit on the selected chart

The UV guard is supplied for every sufficiently large original period.
The period limit is therefore taken on the tail where the original
and transported vacuum estimates apply at the same cutoffs.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- The actual zero-stop UV and terminal scalars converge in the order
required by the proof of Proposition 5.50 [`thm:sharp-source-flow`]. Both vacuum guards hold eventually along the
period exhaustion on the selected chart, before testing either label. -/
theorem packet7C3WardSelectedZeroStop_testedNestedLimit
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
        let Δ := (A.discriminant : ℂ)
        let n := packet7C3WardInitialDensity G g ω
        let τ := -g / (((4 * Real.pi : ℝ) : ℂ) * Δ)
        let c := (((4 * Real.pi : ℝ) : ℂ) * Δ * n ^ 2)⁻¹
        let d p := A.dispersion ω (A.chart p)
        ∃ U : Set.Ici (1 : ℝ) → ℂ,
          (∀ᶠ L in atTop, Tendsto
            (fun N => scalarPart (W L N).1.mixedLog + scalarPart (W L N).2.mixedLog) atTop (𝓝 (U L))) ∧
          Tendsto U atTop (𝓝 ((((4 * Real.pi ^ 2 : ℝ) : ℂ))⁻¹ *
            ∫ p, φ p * (c / (1 - τ ^ 2 * (V.adaptedPotentialFourier p) ^ 2) *
              (star (d p) / d p)))) := by
  intro V A
  have hV : ReferenceLatticeWardHasGaussianWidth V 1 :=
    referenceLatticeWardWithGaussianWidth_hasWidth P 1 zero_lt_one
  obtain ⟨ε,hε,H⟩ := packet7C3WardSameMultiplier_testedNestedLimit V zero_lt_one hV
    G.shell.referenceLatticeProfile
  obtain ⟨ε₀,hε₀,L₀,hUVguard⟩ := packet7C3WardZeroStop_uvGuard_eventually G
  obtain ⟨ε₁,hε₁,hTguard⟩ := packet7C3WardZeroStop_vacuum_eventually_ne_zero_of_uvGuard G hχ P
  refine ⟨min ε (min ε₀ ε₁), lt_min hε (lt_min hε₀ hε₁), ?_⟩
  intro g hg ω Jhat₁ Jhat₂ φ hφ hc hzero W Δ n τ c d
  let u := g / Δ
  let ω' := decide (ω = 1)
  let C := packet7C3WardLabelCalibration G g ω
  let ψ p := φ (-p)
  obtain ⟨U,hUV,hVol⟩ := H u (hg.trans_le (min_le_left _ _)) ω' ψ
    (hφ.comp continuous_neg) (hc.comp_homeomorph (Homeomorph.neg (ℝ × ℝ))) (by simpa [ψ])
  refine ⟨fun L => C^2 * U L, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (⟨max 1 L₀, le_max_left _ _⟩ : Set.Ici (1 : ℝ))] with L hL₀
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
      C ^ 2 * ∑' k, ψ (p k) * packet7C3WardTransferCoefficient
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
    have hg' := hg.le.trans (min_le_right ε (min ε₀ ε₁))
    have hW := hUVguard g (hg'.trans (min_le_left _ _)) L.val
      ((le_max_right 1 L₀).trans hL₀) ω ω Jhat₁ Jhat₂
    have hT := hTguard g (hg'.trans (min_le_right _ _)) L.val L.property ω ω Jhat₁ Jhat₂
    filter_upwards [hW,hT] with N hN hTN
    have hsplit := packet7C3WardFiniteZeroStop_eq_transferSum_of_guards
      G hχ g L.val hL hB N ω ω Jhat₁ Jhat₂ hN (hTN hN)
    dsimp only at hsplit
    dsimp only [W, packet7C3WardZeroStopWeights]
    rw [hsplit, ← pow_two]
    dsimp only [R]
    rw [hVsample]
    simp only [hgrid, ψ, φ, neg_neg, wardPeriodicMode_neg, C, ω', u, Δ, A]
  · have h := hVol.const_mul (C ^ 2)
    rw [mul_left_comm (C ^ 2), ← integral_const_mul] at h
    have hK := wardSameMultiplier_even V hV u ω'
    have hPair : (∫ p, C ^ 2 * (ψ p * packet7C3WardSameMultiplier V u ω' p)) =
        ∫ p, φ p * (c / (1 - τ ^ 2 * (V.adaptedPotentialFourier p) ^ 2) * (star (d p) / d p)) := by
      rw [← integral_neg_eq_self (f := fun p => C ^ 2 * (ψ p * packet7C3WardSameMultiplier V u ω' p))]
      apply integral_congr_ae
      filter_upwards [] with p
      dsimp only [ψ]
      rw [neg_neg, hK p, mul_left_comm, packet7C3WardSameMultiplier_calibrated G V g ω p]
    rwa [hPair] at h

end TiltedIsing.Impl.Reference
