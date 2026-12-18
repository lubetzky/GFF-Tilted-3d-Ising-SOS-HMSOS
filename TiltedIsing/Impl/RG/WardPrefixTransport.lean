-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardUVCutoffTransport
public import TiltedIsing.Impl.RG.WardTerminalAssembly
public import TiltedIsing.Impl.Reference.C3WardSelectedPrefixVolume
public import TiltedIsing.Impl.Reference.ReceivingInteraction

/-! # The fixed-stop Ward volume passage with the signed UV scalar -/

public section

open Filter Set
open scoped SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference GMT20Parameters Packet7R1 TwoBlock

/-- The same ordinary receiving vacua and ratios control every finite
prefix of the labelled Ward run, independently of the two profiles. -/
theorem packet8WardPrefix_guards_of_receivingVacua
    (D : AdaptedInfraredCutoffData) (g : ℂ)
    (hRatio : ∀ j, ‖nativeStepRatio D g j‖ < 1)
    (hVac : ∀ j, ∀ᶠ L : ℝ in atTop, nativeReceivingVacuum D g L j ≠ 0)
    (ω₁ ω₂ : ℤˣ) (a₁ a₂ : ℝ → (ℤ × ℤ) → ℂ) (H : ℕ) :
    ∀ᶠ L : Ici (1 : ℝ) in atTop, ∀ k < H,
      ‖nativeStepRatio D g k‖ < 1 ∧
      scalarPart (packet7C3WardAbsorbedWeight D g L.val k
        (packet7C3WardAbsorbedMarks D g L.val ω₁ ω₂ (a₁ L.val) (a₂ L.val) k)).ordinary ≠ 0 := by
  have hAll : ∀ᶠ L : ℝ in atTop, ∀ k ∈ Finset.range H,
      nativeReceivingVacuum D g L k ≠ 0 :=
    (eventually_all_finset (Finset.range H)).mpr fun k _ => hVac k
  have hVal : Tendsto (fun L : Ici (1 : ℝ) => L.val) atTop atTop :=
    (tendsto_comp_val_Ici_atTop (f := id) (a := (1 : ℝ))).mpr tendsto_id
  filter_upwards [hVal.eventually hAll] with L hL
  intro k hk
  exact ⟨hRatio k, hL k (Finset.mem_range.mpr hk)⟩

/-- The selected fixed-stop volume limits use the same UV value as the
mixed derivative of the signed run. The two coupling radii are intersected
before the labels, the tests, and the stop. -/
theorem packet8WardPrefix_volumes_of_shellGuards
    (D : AdaptedInfraredCutoffData)
    (hχ : ∀ q, D.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (P : GMT20WardTorusParameters)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ R : ℝ, 0 < R ∧ ∀ (g r : ℝ), |g| < R →
      ∀ (a b : Bool) (ψ : ℝ × ℝ → ℝ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)),
        Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂ →
        let A := packet7C3Parameters D
        let J := packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂
        let p₁ := packet8ProfileFourier J₁
        let p₂ := packet8ProfileFourier J₂
        let φ p := p₁ (A.chart (-p)) * p₂ (A.chart p)
        HasCompactSupport p₁ → HasCompactSupport p₂ →
        Continuous φ → HasCompactSupport φ → φ 0 = 0 →
        let f₁ L := packet7C3WardPeriodizedFourier D L p₁
        let f₂ L := packet7C3WardPeriodizedFourier D L p₂
        let S L := packet7C3WardTestedShellScalar D (g : ℂ) L
          (packet8ChiralitySign a) (packet8ChiralitySign b) (f₁ L) (f₂ L)
        let T L := packet7C3WardTestedTerminalScalar D (g : ℂ) L
          (packet8ChiralitySign a) (packet8ChiralitySign b) (f₁ L) (f₂ L)
        ∃ uv : ℂ, Tendsto (packet9UVScalarAt D g J) atTop (𝓝 uv) ∧
          ∀ H : ℕ, (∀ᶠ L : Ici (1 : ℝ) in atTop,
            let V := gmt20NativePotential A packet7C3UVProfile (packet7InitialRadius D)
              packet7Gaussian g
            let M := packet7C3WardAbsorbedMarks D g L.val
              (packet8ChiralitySign a) (packet8ChiralitySign b) (f₁ L.val) (f₂ L.val)
            ∀ k < H, ‖A.scalarRatio (limitLocalValues (packet7InitialRadius D) (V k))‖ < 1 ∧
              TwoBlock.scalarPart (packet7C3WardAbsorbedWeight D g L.val k (M k)).ordinary ≠ 0) →
          Tendsto (fun L : Ici (1 : ℝ) => (∑ j ∈ Finset.range H, S L.val j) + T L.val H)
            atTop (𝓝 (packet7C3WardTestedPlaneValue D P
              (packet8ChiralitySign a) (packet8ChiralitySign b) φ g - uv)) := by
  obtain ⟨Ru, hRu, hCutoff⟩ := packet8WardUV_cutoff_tendsto_on_disc D ε hε hsmall
  obtain ⟨δ, hδ, hVolume⟩ := packet7C3WardSelectedPrefix_volume_of_shellGuards D hχ P
  let A := packet7C3Parameters D
  let Δ := ‖(A.discriminant : ℂ)‖
  have hΔ : 0 < Δ := norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr A.discriminant_pos.ne')
  refine ⟨min Ru (δ * Δ), lt_min hRu (mul_pos hδ hΔ), ?_⟩
  intro g r hg a b ψ J₁ J₂ hTests _ J p₁ p₂ φ hp₁ hp₂ hφ hcφ hzero f₁ f₂ S T
  have hRatio : ‖(g : ℂ) / (A.discriminant : ℂ)‖ < δ := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    exact (div_lt_iff₀ hΔ).mpr (hg.trans_le (min_le_right _ _))
  let ω : Fin 2 → ℤˣ := ![packet8ChiralitySign a, packet8ChiralitySign b]
  let p : Fin 2 → (ℝ × ℝ) → ℂ := ![p₁, p₂]
  have hp (i : Fin 2) : HasCompactSupport (p i) := by
    fin_cases i
    · exact hp₁
    · exact hp₂
  obtain ⟨Vuv, _, _, hVuv⟩ := hVolume ω
  obtain ⟨hUV, _, hPrefix⟩ := hVuv g hRatio p hp hφ hcφ hzero
  refine ⟨_, ?_, hPrefix⟩
  apply packet8WardUV_volume_tendsto_of_cutoffAgreement D g a b J₁ J₂
  · exact (hCutoff g r (hg.trans_le (min_le_left _ _)) a b ψ J₁ J₂ hTests).mono
      fun _ h => h.2
  · exact hUV

end TiltedIsing.Impl.RG.Weak51
