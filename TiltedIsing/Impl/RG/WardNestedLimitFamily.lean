-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardSelectedLabelledLimit
public import TiltedIsing.Impl.Reference.C3WardFamilyVacuumGuard
import all TiltedIsing.Impl.Reference.C3WardSelectedMixedZeroStop
import all TiltedIsing.Impl.Reference.C3WardVacuumGuard
import all TiltedIsing.Impl.Reference.C3WardZeroStopLimit
import TiltedIsing.Impl.RG.ReferenceLatticeWardWidthParameters
import Mathlib.MeasureTheory.Group.Integral

/-! # The full labelled Ward limit on the shared canonical C.3 profile -/

public section

open Filter MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

private theorem wardFamilyProfile_eq (G₀ G : AdaptedInfraredCutoffData)
    (hχ₀ : ∀ q, G₀.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (hχ : ∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q)) :
    G₀.shell.referenceLatticeProfile = G.shell.referenceLatticeProfile := by
  have h : G₀.shell.referenceLatticeProfile.chi = G.shell.referenceLatticeProfile.chi :=
    funext fun q => (hχ₀ q).trans (hχ q).symm
  generalize G₀.shell.referenceLatticeProfile = A at h ⊢
  generalize G.shell.referenceLatticeProfile = B at h ⊢
  cases A
  cases B
  cases h
  rfl

private theorem wardFamilySameNestedLimit
    (G₀ : AdaptedInfraredCutoffData)
    (hχ₀ : ∀ q, G₀.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (P : GMT20WardTorusParameters) :
    let V := referenceLatticeWardWithGaussianWidth P 1 zero_lt_one
    ∃ ε > (0 : ℝ), ∀ (G : AdaptedInfraredCutoffData),
      (∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q)) →
      let A := packet7C3Parameters G
      ∀ (g : ℂ), ‖g / (A.discriminant : ℂ)‖ < ε →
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

        (∀ᶠ L : Set.Ici (1 : ℝ) in atTop, ∀ᶠ N : ℤ in atTop,
          scalarPart (gmt20NativeUVWeight A packet7C3UVProfile (packet7InitialRadius G)
            packet7Gaussian g L.val N) ≠ 0) →
        ∃ U : Set.Ici (1 : ℝ) → ℂ,
          (∀ᶠ L in atTop, Tendsto
            (fun N => scalarPart (W L N).1.mixedLog + scalarPart (W L N).2.mixedLog) atTop (𝓝 (U L))) ∧
          Tendsto U atTop (𝓝 ((((4 * Real.pi ^ 2 : ℝ) : ℂ))⁻¹ *
            ∫ p, φ p * (c / (1 - τ ^ 2 * (V.adaptedPotentialFourier p) ^ 2) *
              (star (d p) / d p)))) := by
  intro V
  have hV : ReferenceLatticeWardHasGaussianWidth V 1 :=
    referenceLatticeWardWithGaussianWidth_hasWidth P 1 zero_lt_one
  obtain ⟨ε,hε,H⟩ := packet7C3WardSameMultiplier_testedNestedLimit V zero_lt_one hV
    G₀.shell.referenceLatticeProfile
  obtain ⟨ε₁,hε₁,hTguard⟩ :=
    packet7C3WardZeroStop_vacuum_eventually_ne_zero_on_family_disc G₀ hχ₀ P
  refine ⟨min ε ε₁, lt_min hε hε₁, ?_⟩
  intro G hχ A g hg ω Jhat₁ Jhat₂ φ hφ hc hzero W Δ n τ c d hUVguard
  have hProfile := wardFamilyProfile_eq G₀ G hχ₀ hχ
  let u := g / Δ
  let ω' := decide (ω = 1)
  let C := packet7C3WardLabelCalibration G g ω
  let ψ p := φ (-p)
  obtain ⟨U,hUVLimit,hVol⟩ := H u (hg.trans_le (min_le_left _ _)) ω' ψ
    (hφ.comp continuous_neg) (hc.comp_homeomorph (Homeomorph.neg (ℝ × ℝ))) (by simpa [ψ])
  refine ⟨fun L => C^2 * U L, ?_, ?_⟩
  · filter_upwards [hUVguard] with L hUV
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
        atTop (𝓝 (C ^ 2 * U L)) := by
      dsimp only [R]
      rw [← hProfile]
      exact (hUVLimit L).const_mul (C ^ 2)
    rw [hR _ _ hlen] at hLlimit
    refine hLlimit.congr' ?_
    have hW : ∀ᶠ N : ℕ in atTop, scalarPart (W L N).1.ordinary ≠ 0 :=
      (tendsto_natCast_atTop_atTop (R := ℤ)).eventually hUV
    have hT := hTguard G hχ L.val L.property
    filter_upwards [hW,hT] with N hN hTN
    have hRet := hTN g (hg.le.trans (min_le_right _ _)) ω ω Jhat₁ Jhat₂ hN
    have hsplit := packet7C3WardFiniteZeroStop_eq_transferSum_of_guards
      G hχ g L.val hL hB N ω ω Jhat₁ Jhat₂ hN hRet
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

private theorem wardFamilyMixedNestedLimit
    (G₀ : AdaptedInfraredCutoffData)
    (hχ₀ : ∀ q, G₀.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (P : GMT20WardTorusParameters) :
    let V := referenceLatticeWardWithGaussianWidth P 1 zero_lt_one
    ∃ ε > (0 : ℝ), ∀ (G : AdaptedInfraredCutoffData),
      (∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q)) →
      let A := packet7C3Parameters G
      ∀ (g : ℝ), ‖(g : ℂ) / (A.discriminant : ℂ)‖ < ε →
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

        (∀ᶠ L : Set.Ici (1 : ℝ) in atTop, ∀ᶠ N : ℤ in atTop,
          scalarPart (gmt20NativeUVWeight A packet7C3UVProfile (packet7InitialRadius G)
            packet7Gaussian g L.val N) ≠ 0) →
        ∃ U : Set.Ici (1 : ℝ) → ℂ,
          (∀ᶠ L in atTop, Tendsto
            (fun N => scalarPart (W L N).1.mixedLog + scalarPart (W L N).2.mixedLog) atTop (𝓝 (U L))) ∧
          Tendsto U atTop (𝓝 ((((4 * Real.pi ^ 2 : ℝ) : ℂ))⁻¹ *
            ∫ p, φ p * (-(τ * V.adaptedPotentialFourier p) /
              ((b * Δ * n₁ * n₂) * (1 - τ ^ 2 * (V.adaptedPotentialFourier p) ^ 2))))) := by
  intro V
  let P₀ : GMT20WardTorusParameters :=
    { P with wavefunction := ⟨1,zero_lt_one⟩, discriminant := ⟨1,zero_lt_one⟩ }
  let Q := referenceLatticeWardWithGaussianWidth P₀ 1 zero_lt_one
  have hQ : ReferenceLatticeWardHasGaussianWidth Q 1 :=
    referenceLatticeWardWithGaussianWidth_hasWidth P₀ 1 zero_lt_one
  have hV : ReferenceLatticeWardHasGaussianWidth V 1 :=
    referenceLatticeWardWithGaussianWidth_hasWidth P 1 zero_lt_one
  obtain ⟨ε,hε,H⟩ := packet7C3WardMixedMultiplier_testedNestedLimit Q hQ rfl rfl
    G₀.shell.referenceLatticeProfile
  obtain ⟨ε₁,hε₁,hTguard⟩ :=
    packet7C3WardZeroStop_vacuum_eventually_ne_zero_on_family_disc G₀ hχ₀ P
  refine ⟨min ε ε₁, lt_min hε hε₁, ?_⟩
  intro G hχ A g hg ω Jhat₁ Jhat₂ φ hφ hc hzero W Δ n₁ n₂ τ b hUVguard
  have hProfile := wardFamilyProfile_eq G₀ G hχ₀ hχ
  let u : ℝ := g / A.discriminant
  have hu : (u : ℂ) = (g : ℂ) / Δ := Complex.ofReal_div _ _
  let ω' := decide (ω = 1)
  let C := packet7C3WardLabelCalibration G g (-ω) * packet7C3WardLabelCalibration G g ω
  have hsmall : ‖(u : ℂ)‖ < ε := hu.symm ▸ hg.trans_le (min_le_left _ _)
  let ψ p := φ (-p)
  obtain ⟨U,hUVLimit,hVol⟩ := H u hsmall ω' ψ
    (hφ.comp continuous_neg) (hc.comp_homeomorph (Homeomorph.neg (ℝ × ℝ))) (by simpa [ψ])
  refine ⟨fun L => C * U L, ?_, ?_⟩
  · filter_upwards [hUVguard] with L hUV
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
        atTop (𝓝 (C * U L)) := by
      dsimp only [R]
      rw [← hProfile]
      exact (hUVLimit L).const_mul C
    rw [hR _ _ hlen] at hLlimit
    refine hLlimit.congr' ?_
    have hW : ∀ᶠ N : ℕ in atTop, scalarPart (W L N).1.ordinary ≠ 0 :=
      (tendsto_natCast_atTop_atTop (R := ℤ)).eventually hUV
    have hT := hTguard G hχ L.val L.property
    filter_upwards [hW,hT] with N hN hTN
    have hRet := hTN g (hg.le.trans (min_le_right _ _)) (-ω) ω Jhat₁ Jhat₂ hN
    have hsplit := packet7C3WardFiniteZeroStop_eq_transferSum_of_guards
      G hχ g L.val hL hB N (-ω) ω Jhat₁ Jhat₂ hN hRet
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

/-- Both labelled nested limits use one normalized coupling disc for
all C.3 charts. The eventual fixed-period UV vacuum guard can be
supplied from the ordinary compact UV restart. -/
theorem packet8WardZeroStop_labelledTestedNestedLimit_on_family
    (G₀ : AdaptedInfraredCutoffData)
    (hχ₀ : ∀ q, G₀.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (P : GMT20WardTorusParameters) :
    let V := referenceLatticeWardWithGaussianWidth P 1 zero_lt_one
    ∃ ε > (0 : ℝ), ∀ (G : AdaptedInfraredCutoffData),
      (∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q)) →
      let A := packet7C3Parameters G
      ∀ (g : ℝ), ‖(g : ℂ) / (A.discriminant : ℂ)‖ < ε →
      ∀ (ω₁ ω₂ : ℤˣ) (Jhat₁ Jhat₂ : (ℝ × ℝ) → ℂ),
        let φ p := Jhat₁ (A.chart (-p)) * Jhat₂ (A.chart p)
        Continuous φ → HasCompactSupport φ → φ 0 = 0 →
        let W (L : Set.Ici (1 : ℝ)) (N : ℕ) :=
          packet7C3WardZeroStopWeights G g L.val N ω₁ ω₂ Jhat₁ Jhat₂
        let Δ := (A.discriminant : ℂ)
        let n₁ := packet7C3WardInitialDensity G g ω₁
        let n₂ := packet7C3WardInitialDensity G g ω₂
        let b := ((4 * Real.pi : ℝ) : ℂ)
        let τ := -(g : ℂ) / (b * Δ)
        let d p := A.dispersion ω₁ (A.chart p)
        let m p :=
          let v := V.adaptedPotentialFourier p
          if ω₁ = ω₂ then
            (b * Δ * n₁ ^ 2)⁻¹ / (1 - τ ^ 2 * v ^ 2) * (star (d p) / d p)
          else -(τ * v) / ((b * Δ * n₁ * n₂) * (1 - τ ^ 2 * v ^ 2))

        (∀ᶠ L : Set.Ici (1 : ℝ) in atTop, ∀ᶠ N : ℤ in atTop,
          scalarPart (gmt20NativeUVWeight A packet7C3UVProfile (packet7InitialRadius G)
            packet7Gaussian g L.val N) ≠ 0) →
        ∃ U : Set.Ici (1 : ℝ) → ℂ,
          (∀ᶠ L in atTop, Tendsto
            (fun N => scalarPart (W L N).1.mixedLog + scalarPart (W L N).2.mixedLog) atTop (𝓝 (U L))) ∧
          Tendsto U atTop (𝓝 ((((4 * Real.pi ^ 2 : ℝ) : ℂ))⁻¹ * ∫ p, φ p * m p)) := by
  intro V
  obtain ⟨ε₁,hε₁,H₁⟩ := wardFamilySameNestedLimit G₀ hχ₀ P
  obtain ⟨ε₂,hε₂,H₂⟩ := wardFamilyMixedNestedLimit G₀ hχ₀ P
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro G hχ A g hg ω₁ ω₂ Jhat₁ Jhat₂ φ hφ hc hzero W Δ n₁ n₂ b τ d m hUVguard
  by_cases h : ω₁ = ω₂
  · obtain ⟨U,hUV,hPlane⟩ := H₁ G hχ (g : ℂ) (hg.trans_le (min_le_left _ _)) ω₁ Jhat₁ Jhat₂ hφ hc hzero hUVguard
    refine ⟨U, ?_, ?_⟩
    · simpa only [W, ← h] using hUV
    · simpa only [m, ite_eq_left h] using hPlane
  · have ho : ω₁ = -ω₂ := by
      rcases Int.units_eq_one_or ω₁ with h₁ | h₁ <;> rcases Int.units_eq_one_or ω₂ with h₂ | h₂
      · exact (h (h₁.trans h₂.symm)).elim
      · simp [h₁,h₂]
      · simp [h₁,h₂]
      · exact (h (h₁.trans h₂.symm)).elim
    obtain ⟨U,hUV,hPlane⟩ := H₂ G hχ g (hg.trans_le (min_le_right _ _)) ω₂ Jhat₁ Jhat₂ hφ hc hzero hUVguard
    refine ⟨U, ?_, ?_⟩
    · simpa only [W, ho] using hUV
    · dsimp only [m]
      simp_rw [ite_eq_right h]
      simpa only [n₁, ho] using hPlane

end TiltedIsing.Impl.Reference
