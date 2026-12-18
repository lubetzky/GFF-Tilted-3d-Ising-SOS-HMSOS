-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepWickRunningIntegration
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourcePropagatorMemory
public import TiltedIsing.Impl.RG.InfraredTorusRemainderFourier
import TiltedIsing.Impl.RG.JetKernelLowFourierSupport
import TiltedIsing.Impl.RG.JetKernelSymbolContinuity
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic

/-! # Exact twisted quotient shells for the adapted running multipliers

Corollary 5.35 [`cor:infrared-torus`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. Sampling the bulk multiplier on
the shifted grid is exact periodization, including the two derivative
labels. The nonzero image terms in the source proof compare a contraction
at nearby lifts with a planar contraction on those same lifts.
-/

public section
open MeasureTheory
open scoped ContDiff
namespace TiltedIsing.Impl.RG

/-- Fourier multiplier of the pairing with both derivative labels. -/
@[expose] noncomputable def jetShellJetSymbol
    (w : Fin 2) (g : (ℝ × ℝ) → ℂ) (m m' : JetMultiIndex) (q : ℝ × ℝ) : ℂ :=
  jetLegMultiplier (jetBlackLabel w) m q * jetLegMultiplier (jetWhiteLabel w) m' q * g q

/-- Fourier symbol with the same black and white derivatives as the bulk Wick pairing. -/
@[expose] noncomputable def jetRunningShellJetSymbol
    (D : AdaptedInfraredCutoffData) (k : ℕ) (w : Fin 2)
    (a : ℝ × ℝ → ℂ) (Z c : ℂ) (reference : Bool) (m m' : JetMultiIndex)
    (q : ℝ × ℝ) : ℂ :=
  jetShellJetSymbol w (jetWickAdaptedRunningMultiplier D k w a Z c reference) m m' q

/-- The bulk jet is the source-normalized inverse Fourier transform of this symbol. -/
theorem jetShellJetSymbol_inverse
    (g : Fin 2 → (ℝ × ℝ) → ℂ) (w : Fin 2) (m m' : JetMultiIndex) (x : ℤ × ℤ) :
    jetShellMultiplierJets (fun u => jetShellInverseDensity 1 (g u)) m m' w x =
      shellInverseFourierInterpolation (jetShellJetSymbol w (g w) m m') (x.1, x.2) := by
  unfold jetShellMultiplierJets shellInverseFourierInterpolation
  rw [← Measure.volume_eq_prod, ← Complex.volume_preserving_equiv_real_prod.integral_comp
    Complex.measurableEquivRealProd.measurableEmbedding, ← integral_smul]
  apply integral_congr_ae
  filter_upwards [] with q
  have hphase : jetShellPhase (jetBlackLabel w) q (jetShellSite x) =
      Complex.exp (Complex.I * (momentumPairing (q.re, q.im) (x.1, x.2) : ℂ)) := by
    fin_cases w <;> simp [jetShellPhase, jetBlackLabel, jetLabelSign, jetShellSite,
      momentumPairing, Complex.inner, mul_comm]
  rw [hphase]
  simp only [jetShellInverseDensity, jetShellJetSymbol, one_mul, Complex.real_smul, Complex.ofReal_inv]
  simp only [Complex.measurableEquivRealProd_apply]
  ring

/-- Inverse Fourier formula for the two differentiated running quotients. -/
theorem jetRunningShellJetSymbol_inverse
    (D : AdaptedInfraredCutoffData) (k : ℕ) (w : Fin 2)
    (a : ℝ × ℝ → ℂ) (Z c : ℂ) (reference : Bool) (m m' : JetMultiIndex)
    (x : ℤ × ℤ) :
    jetShellMultiplierJets (fun u => jetShellInverseDensity 1
      (jetWickAdaptedRunningMultiplier D k u a Z c reference)) m m' w x =
    shellInverseFourierInterpolation (jetRunningShellJetSymbol D k w a Z c reference m m')
      (x.1, x.2) :=
  jetShellJetSymbol_inverse _ w m m' x

/-- The torus Wick pairing, evaluated on the reciprocal grid shifted by
the residual boundary character of the given flavor. -/
@[expose] noncomputable def jetFiniteVolumeShellJet
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ)
    (g : (ℝ × ℝ) → ℂ) (w : Fin 2) (m m' : JetMultiIndex)
    (q : (ℤ × ℤ) ⧸ Γ) : ℂ := by
  classical
  let x := infraredTorusImageEquiv Γ (q, 0)
  exact (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℂ)⁻¹ *
    ∑ χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ,
      jetShellJetSymbol w g m m'
        (infraredCharacterMomentum (infraredShiftedCharacter Γ τ χ)) *
      Complex.exp (Complex.I * (momentumPairing
        (infraredCharacterMomentum (infraredShiftedCharacter Γ τ χ)) (x.1, x.2) : ℂ))

/-- The torus Wick pairing, evaluated on the reciprocal grid shifted by
the residual boundary character of the given flavor. -/
@[expose] noncomputable def jetFiniteVolumeRunningShellJet
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (w : Fin 2)
    (a : ℝ × ℝ → ℂ) (Z c : ℂ) (reference : Bool) (m m' : JetMultiIndex)
    (q : (ℤ × ℤ) ⧸ Γ) : ℂ :=
  jetFiniteVolumeShellJet Γ τ (jetWickAdaptedRunningMultiplier D k w a Z c reference) w m m' q

/-- The lattice Fourier series of a differentiated bulk shell recovers
its actual symbol on the principal momentum square. -/
theorem jetShellJetSymbol_lattice_fourier
    (D : AdaptedInfraredCutoffData) (k : ℕ) (w : Fin 2)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) (m m' : JetMultiIndex)
    (hm : jetWickAdaptedRadius D k < Real.pi)
    (hsupp : Function.support (g w) ⊆ adaptedInfraredMomentumAnnulus D k)
    (hg : ContDiff ℝ ∞ (g w)) :
    let f := jetShellMultiplierJets (fun u => jetShellInverseDensity 1 (g u)) m m' w
    Summable (fun x => ‖f x‖) ∧
      ∀ q : ℝ × ℝ, |q.1| ≤ Real.pi ∧ |q.2| ≤ Real.pi →
        (∑' z : ℤ × ℤ, f z *
          Complex.exp (-Complex.I * (momentumPairing q (z.1, z.2) : ℂ))) =
          jetShellJetSymbol w (g w) m m' q := by
  dsimp only
  let f := jetShellJetSymbol w (g w) m m'
  have hf : ContDiff ℝ ∞ f :=
    ((jetLegMultiplier_contDiff _ _).mul (jetLegMultiplier_contDiff _ _)).mul hg
  have hz : ∀ x : Fin 2 → ℝ, (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart f x = 0 := by
    rintro x ⟨i, hi⟩
    let p : ℂ := ⟨2 * Real.pi * x 0, 2 * Real.pi * x 1⟩
    have hcoord : |2 * Real.pi * x i| ≤ ‖p‖ := by
      fin_cases i
      · exact Complex.abs_re_le_norm p
      · exact Complex.abs_im_le_norm p
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hcoord
    have hlower : Real.pi ≤ ‖p‖ :=
      (by nlinarith only [mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2 * Real.pi)] :
        Real.pi ≤ 2 * Real.pi * |x i|).trans hcoord
    have hzero : g w (p.re, p.im) = 0 := by
      by_contra hne
      exact (not_lt_of_ge hlower) ((jetShell_adaptedAnnulus_le_lowRadius D le_rfl p
        (hsupp hne)).trans_lt hm)
    change f (p.re, p.im) = 0
    simp [f, jetShellJetSymbol, hzero]
  have hs := jetSmoothKernel_lattice_summable f hf hz
  simp_rw [jetShellJetSymbol_inverse]
  exact ⟨hs, infraredSymbol_lattice_fourier f hf.continuous hz hs.of_norm⟩

/-- Exact twisted periodization for smooth shell multipliers and both derivative labels. -/
theorem jetFiniteVolumeShellJet_eq_periodization
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (w : Fin 2)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) (m m' : JetMultiIndex)
    (hm : jetWickAdaptedRadius D k < Real.pi)
    (hsupp : Function.support (g w) ⊆ adaptedInfraredMomentumAnnulus D k)
    (hg : ContDiff ℝ ∞ (g w))
    (q : (ℤ × ℤ) ⧸ Γ) :
    jetFiniteVolumeShellJet Γ τ (g w) w m m' q =
      infraredTwistedPeriodization Γ (fun γ => τ γ)
        (jetShellMultiplierJets (fun u => jetShellInverseDensity 1 (g u)) m m' w) q := by
  obtain ⟨hs, hfourier⟩ := jetShellJetSymbol_lattice_fourier D k w g m m' hm hsupp hg
  rw [← infraredTorusImageCovariance_lift Γ τ]
  symm
  exact infraredTorusImageCovariance_fourier_of_lattice_fourier Γ τ hτ _ hs _ hfourier _

/-- Exact twisted periodization for either running quotient and all
derivative labels. The same `a`, `Z` and `c` are used on both sides. -/
theorem jetFiniteVolumeRunningShellJet_eq_periodization
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (w : Fin 2)
    (a : ℝ × ℝ → ℂ) (Z c : ℂ) (reference : Bool) (m m' : JetMultiIndex)
    (hm : jetWickAdaptedRadius D k < Real.pi) (ha : ContDiff ℝ ∞ a)
    (hnz : ∀ q ∈ adaptedInfraredMomentumAnnulus D k,
      a q * linearDispersion D.shell w q ≠ 0 ∧
        a q * linearDispersion D.shell w q +
          (localDispersion D.shell w q - linearDispersion D.shell w q) / Z ≠ 0)
    (q : (ℤ × ℤ) ⧸ Γ) :
    jetFiniteVolumeRunningShellJet Γ τ D k w a Z c reference m m' q =
      infraredTwistedPeriodization Γ (fun γ => τ γ)
        (jetShellMultiplierJets (fun u => jetShellInverseDensity 1
          (jetWickAdaptedRunningMultiplier D k u a Z c reference)) m m' w) q :=
  jetFiniteVolumeShellJet_eq_periodization Γ τ hτ D k w
    (fun u => jetWickAdaptedRunningMultiplier D k u a Z c reference) m m' hm
    (jetWickAdaptedRunningMultiplier_support D k w a Z c reference)
    (jetWickAdaptedRunningMultiplier_contDiff D k w a Z c reference ha hnz) q

/-- The hypothesis realizes the finite grid evaluation of every source jet
as twisted periodization, with no remainder at the shell level. -/
theorem sourceRGShellBounds_grid_eq_periodization
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c₁ cΓ : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) (w : Fin 2) (m m' : JetMultiIndex)
    (hm : jetWickAdaptedRadius D k < Real.pi) (hg : SourceRGShellBounds D k κ c₁ cΓ g)
    (q : (ℤ × ℤ) ⧸ Γ) :
    jetFiniteVolumeShellJet Γ τ (g w) w m m' q =
      infraredTwistedPeriodization Γ (fun γ => τ γ)
        (jetShellMultiplierJets (fun u => jetShellInverseDensity 1 (g u)) m m' w) q :=
  jetFiniteVolumeShellJet_eq_periodization Γ τ hτ D k w g m m' hm
    (hg.1.1 w) (contDiff_infty.mpr (hg.2 w)) q

/-- For the actual running quotients, the chart support and regularity
follow from the cutoff and the nonvanishing normalized denominators.
-/
theorem sourceRGShellBounds_of_runningMultiplier
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c₁ cΓ : ℝ)
    (a : ℝ × ℝ → ℂ) (Z c : ℂ) (reference : Bool) (ha : ContDiff ℝ ∞ a)
    (hnz : ∀ w, ∀ q ∈ adaptedInfraredMomentumAnnulus D k,
      a q * linearDispersion D.shell w q ≠ 0 ∧
        a q * linearDispersion D.shell w q +
          (localDispersion D.shell w q - linearDispersion D.shell w q) / Z ≠ 0)
    (hcontrol : Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing D (fun w => jetWickAdaptedRunningMultiplier D k w a Z c reference))
      κ (infraredScale D.shell k) c₁ cΓ)) :
    SourceRGShellBounds D k κ c₁ cΓ
      (fun w => jetWickAdaptedRunningMultiplier D k w a Z c reference) :=
  ⟨⟨fun w => jetWickAdaptedRunningMultiplier_support D k w a Z c reference, hcontrol⟩,
    fun w => contDiff_infty.mp
      (jetWickAdaptedRunningMultiplier_contDiff D k w a Z c reference ha (hnz w))⟩

end TiltedIsing.Impl.RG
