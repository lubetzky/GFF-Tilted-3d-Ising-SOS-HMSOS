-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardSelectedZeroStop
public import TiltedIsing.Impl.Reference.C3WardMixedTestedLimit
import all TiltedIsing.Impl.Reference.C3WardZeroStopLimit
import TiltedIsing.Impl.RG.ReferenceLatticeWardWidthParameters
import Mathlib.Tactic

/-! # The selected C.3 zero-stop limit for opposite Ward labels -/

public section

open Filter MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

private theorem wardLabel_neg_bool (ω : ℤˣ) : decide (-ω = 1) = !decide (ω = 1) := by
  rcases Int.units_eq_one_or ω with h | h <;> rw [h] <;> decide

private theorem wardMixedMultiplier_calibrated
    (G : AdaptedInfraredCutoffData) (P : GMT20WardTorusParameters)
    (hP : ReferenceLatticeWardHasGaussianWidth P 1) (g : ℝ) (ω₁ ω₂ : ℤˣ) (p : ℝ × ℝ) :
    let A := packet7C3Parameters G
    let Δ := (A.discriminant : ℂ)
    let τ := -(g : ℂ) / (((4 * Real.pi : ℝ) : ℂ) * Δ)
    let n₁ := packet7C3WardInitialDensity G g ω₁
    let n₂ := packet7C3WardInitialDensity G g ω₂
    let v := P.adaptedPotentialFourier p
    let b := ((4 * Real.pi : ℝ) : ℂ)
    packet7C3WardLabelCalibration G g ω₁ * packet7C3WardLabelCalibration G g ω₂ *
        gmt20WardSymbol b⁻¹ ((g : ℂ) / Δ) p =
      -(τ * v) / ((b * Δ * n₁ * n₂) * (1 - τ ^ 2 * v ^ 2)) := by
  intro A Δ τ n₁ n₂ v b
  let s : ℂ := (A.sqrtDisc : ℂ)
  have hsΔ : s ^ 2 = Δ := by rw [← Complex.ofReal_pow, A.sqrtDisc_sq]
  have hv : v = (Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) : ℝ) := by
    rw [show v = P.adaptedPotentialFourier p from rfl, hP p]
    simp [referenceLatticeWardGaussianWidthWeight]
    congr 1
    ring
  change (s*n₁)⁻¹ * (s*n₂)⁻¹ * gmt20WardSymbol b⁻¹ ((g : ℂ) / Δ) p = _
  rw [gmt20WardSymbol, ← hv]
  have ht : -(b⁻¹ * ((g : ℂ) / Δ * v)) = τ * v := by
    dsimp only [τ]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [ht, mul_pow, ← hsΔ]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The mixed analogue of the selected equal-label zero-stop limit.
The actual finite readout uses the same UV and retained vacuum guards,
and the initial outgoing density is taken separately for each label.
The real coupling is in original units and the Fourier variable is in
the determinant-one adapted chart. -/
theorem packet7C3WardSelectedZeroStop_mixedTestedNestedLimit
    (G : AdaptedInfraredCutoffData)
    (hχ : ∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (P : GMT20WardTorusParameters) :
    let V := referenceLatticeWardWithGaussianWidth P 1 zero_lt_one
    let A := packet7C3Parameters G
    ∃ ε > (0 : ℝ), ∀ (g : ℝ), ‖(g : ℂ) / (A.discriminant : ℂ)‖ < ε →
      ∀ (ω : ℤˣ) (Jhat₁ Jhat₂ : (ℝ × ℝ) → ℂ),
        let φ p := Jhat₁ (A.chart (-p)) * Jhat₂ (A.chart p)
        Continuous φ → HasCompactSupport φ → φ 0 = 0 →
        let W (L : Set.Ici (1 : ℝ)) (N : ℕ) :=
          packet7C3WardZeroStopWeights G g L.val N (-ω) ω Jhat₁ Jhat₂
        let Δ := (A.discriminant : ℂ)
        let n₁ := packet7C3WardInitialDensity G g (-ω)
        let n₂ := packet7C3WardInitialDensity G g ω
        let τ := -(g : ℂ) / (((4 * Real.pi : ℝ) : ℂ) * Δ)
        let b := ((4 * Real.pi : ℝ) : ℂ)
        ∃ U : Set.Ici (1 : ℝ) → ℂ,
          (∀ᶠ L in atTop, Tendsto
            (fun N => scalarPart (W L N).1.mixedLog + scalarPart (W L N).2.mixedLog) atTop (𝓝 (U L))) ∧
          Tendsto U atTop (𝓝 ((((4 * Real.pi ^ 2 : ℝ) : ℂ))⁻¹ *
            ∫ p, φ p * (-(τ * V.adaptedPotentialFourier p) /
              ((b * Δ * n₁ * n₂) * (1 - τ ^ 2 * (V.adaptedPotentialFourier p) ^ 2))))) := by
  intro V A
  let P₀ : GMT20WardTorusParameters :=
    { P with wavefunction := ⟨1,zero_lt_one⟩, discriminant := ⟨1,zero_lt_one⟩ }
  let Q := referenceLatticeWardWithGaussianWidth P₀ 1 zero_lt_one
  have hQ : ReferenceLatticeWardHasGaussianWidth Q 1 :=
    referenceLatticeWardWithGaussianWidth_hasWidth P₀ 1 zero_lt_one
  have hV : ReferenceLatticeWardHasGaussianWidth V 1 :=
    referenceLatticeWardWithGaussianWidth_hasWidth P 1 zero_lt_one
  obtain ⟨ε,hε,H⟩ := packet7C3WardMixedMultiplier_testedNestedLimit Q hQ rfl rfl
    G.shell.referenceLatticeProfile
  obtain ⟨ε₀,hε₀,L₀,hUVguard⟩ := packet7C3WardZeroStop_uvGuard_eventually G
  obtain ⟨ε₁,hε₁,hTguard⟩ := packet7C3WardZeroStop_vacuum_eventually_ne_zero_of_uvGuard G hχ P
  refine ⟨min ε (min ε₀ ε₁), lt_min hε (lt_min hε₀ hε₁), ?_⟩
  intro g hg ω Jhat₁ Jhat₂ φ hφ hc hzero W Δ n₁ n₂ τ b
  let u : ℝ := g / A.discriminant
  have hu : (u : ℂ) = (g : ℂ) / Δ := Complex.ofReal_div _ _
  let ω' := decide (ω = 1)
  let C := packet7C3WardLabelCalibration G g (-ω) * packet7C3WardLabelCalibration G g ω
  have hsmall : ‖(u : ℂ)‖ < ε := hu.symm ▸ hg.trans_le (min_le_left _ _)
  let ψ p := φ (-p)
  obtain ⟨U,hUV,hVol⟩ := H u hsmall ω' ψ
    (hφ.comp continuous_neg) (hc.comp_homeomorph (Homeomorph.neg (ℝ × ℝ))) (by simpa [ψ])
  refine ⟨fun L => C * U L, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (⟨max 1 L₀, le_max_left _ _⟩ : Set.Ici (1 : ℝ))] with L hL₀
    have hL : 0 < L.val := zero_lt_one.trans_le L.property
    have hB := referenceLattice_smul_one_det_ne_zero hL.ne'
    have hlen : Real.sqrt (L.val ^ 2) = L.val := Real.sqrt_sq hL.le
    have hgrid (k : ℤ × ℤ) :
        referenceLatticePeriodicMomentum (L.val • 1) k = packet7C3WardPeriodicMode L.val k :=
      referenceLatticePeriodicMomentum_smul_one_eq hL.ne' k
    have hQsample : (fun k => Q.adaptedPotentialFourier (referenceLatticePeriodicMomentum (L.val • 1) k)) =
        gmt20NativeUVTransfer packet7Gaussian L.val := by
      funext k
      exact packet7C3WardGaussian_eq_native P₀ 1 zero_lt_one L.val hL k
    let R (s : ℝ) (hs : (s • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N : ℕ) :=
      let B := s • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      let p := referenceLatticePeriodicMomentum B
      C * ∑' k, ψ (p k) * packet7C3WardTransferCoefficient
        (referenceLatticeDatum G.shell.referenceLatticeProfile B hs N) (u : ℂ)
        (fun l => Q.adaptedPotentialFourier (p l)) (!ω') ω' k
    have hR (s : ℝ) (hs : (s • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0)
        (heq : s = L.val) : R s hs = R L.val hB := by
      subst s
      rfl
    have hLlimit : Tendsto (R (Real.sqrt (L.val ^ 2))
        (referenceLattice_smul_one_det_ne_zero (Real.sqrt_pos.mpr (pow_pos hL 2)).ne'))
        atTop (𝓝 (C * U L)) := (hUV L).const_mul C
    rw [hR _ _ hlen] at hLlimit
    refine hLlimit.congr' ?_
    have hg' := hg.le.trans (min_le_right ε (min ε₀ ε₁))
    have hW := hUVguard g (hg'.trans (min_le_left _ _)) L.val
      ((le_max_right 1 L₀).trans hL₀) (-ω) ω Jhat₁ Jhat₂
    have hT := hTguard g (hg'.trans (min_le_right _ _)) L.val L.property (-ω) ω Jhat₁ Jhat₂
    filter_upwards [hW,hT] with N hN hTN
    have hsplit := packet7C3WardFiniteZeroStop_eq_transferSum_of_guards
      G hχ g L.val hL hB N (-ω) ω Jhat₁ Jhat₂ hN (hTN hN)
    dsimp only at hsplit
    dsimp only [W, packet7C3WardZeroStopWeights]
    rw [hsplit]
    dsimp only [R]
    rw [hQsample, hu]
    simp only [hgrid, ψ, φ, neg_neg, wardPeriodicMode_neg, wardLabel_neg_bool, C, ω', Δ, A]
  · have h := hVol.const_mul C
    rw [mul_left_comm C, ← integral_const_mul] at h
    have hPair :
        (∫ p, C * (ψ p * gmt20WardSymbol b⁻¹ (u : ℂ) p)) =
          ∫ p, φ p * (-(τ * V.adaptedPotentialFourier p) /
            ((b * Δ * n₁ * n₂) * (1 - τ ^ 2 * (V.adaptedPotentialFourier p) ^ 2))) := by
      rw [← integral_neg_eq_self (f := fun p => C * (ψ p * gmt20WardSymbol b⁻¹ (u : ℂ) p))]
      apply integral_congr_ae
      filter_upwards [] with p
      have hs : gmt20WardSymbol b⁻¹ (u : ℂ) (-p) = gmt20WardSymbol b⁻¹ (u : ℂ) p := by
        simp only [gmt20WardSymbol, Prod.fst_neg, Prod.snd_neg, neg_sq]
      dsimp only [ψ]
      rw [neg_neg, hs, mul_left_comm, hu, wardMixedMultiplier_calibrated G V hV g (-ω) ω p]
    rwa [hPair] at h

end TiltedIsing.Impl.Reference
