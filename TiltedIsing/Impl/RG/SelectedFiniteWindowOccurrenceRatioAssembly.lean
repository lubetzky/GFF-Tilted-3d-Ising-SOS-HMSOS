-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowSharedRecurrence
import all TiltedIsing.Impl.RG.RouteBReferenceScalarWindowLimit

/-! # Physical occurrence assembly with a ratio comparison -/

public section

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- A common bound on the signed measures passes their fixed test
through the UV cutoff. This also applies to rows restricted to an
ordered colour pair and extended by zero. -/
theorem finiteWindowOccurrence_hasSum_of_pricedCutoffVariation
    {I : Type*} (u : ℕ → I → VM 0 2) (v : I → VM 0 2)
    (e : I → ℝ≥0∞) (he : (∑' o, e o) ≠ ⊤)
    (T : Pos 0 2 → ℂ) (hT : Measurable T) (C : ℝ) (hC : ∀ x, ‖T x‖ ≤ C)
    (s : ℂ) (read : ℕ → ℂ) (z : ℂ)
    (hv : ∀ o, (v o).variation univ ≤ e o)
    (hu : ∀ᶠ N : ℕ in atTop, ∀ o, (u N o).variation univ ≤ e o)
    (hVar : ∀ o, Tendsto (fun N => VectorMeasure.etvDist (u N o) (v o)) atTop (𝓝 0))
    (hRead : ∀ᶠ N : ℕ in atTop, HasSum (fun o => s *
      ∫ᵛ x, T x ∂[ContinuousLinearMap.mul ℝ ℂ; u N o]) (read N))
    (hLimit : Tendsto read atTop (𝓝 z)) :
    HasSum (fun o => s * ∫ᵛ x, T x ∂[ContinuousLinearMap.mul ℝ ℂ; v o]) z := by
  let B := ContinuousLinearMap.mul ℝ ℂ
  let f (o : I) := ∫ᵛ x, T x ∂[B; v o]
  have hC₀ : 0 ≤ C := (norm_nonneg (T 0)).trans (hC 0)
  have hSum : Summable f := by
    apply ((ENNReal.summable_toReal he).mul_left (C * ‖B‖)).of_norm_bounded
    intro o
    have hFin : e o ≠ ⊤ := ne_top_of_le_ne_top he (ENNReal.le_tsum o)
    letI : IsFiniteMeasure (v o).variation := ⟨(hv o).trans_lt hFin.lt_top⟩
    have hNorm := VectorMeasure.norm_integral_le_of_norm_le_const (μ := v o) (B := B)
      (ae_of_all _ hC)
    exact hNorm.trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hFin (hv o))
      (mul_nonneg hC₀ (norm_nonneg _)))
  have hCV := tendsto_signedOccurrenceSum_of_variation u v
    (fun _ _ => T) (fun _ => T) hC₀ (.of_forall fun _ _ => ⟨hT, hC⟩)
    (fun _ _ => tendsto_const_nhds) e he hu hv hVar
  have hReadLimit := (hCV.const_mul s).congr'
    (hRead.mono fun N hN => by simpa only [tsum_mul_left] using hN.tsum_eq)
  have heq : s * (∑' o, f o) = z := tendsto_nhds_unique hReadLimit hLimit
  exact heq ▸ hSum.hasSum.mul_left s

/-- Physical cutoff rows and their signed read supply the occurrence
passage when the moving ratio gives the tested scalar comparison.
The finite-window rows can already be restricted to the chosen pair. -/
theorem p267OccurrenceRows_of_cutoffRead_and_ratioDifference
    (D : AdaptedInfraredCutoffData) (g cap : ℝ) (Z : ℕ → ℝ → ℂ)
    (U : ℕ → Bool → Bool → ℝ → ℕ → SelectedP180ScalarOccurrence → VM 0 2)
    (A : ℕ → Bool → Bool → ℝ → SelectedP180ScalarOccurrence → VM 0 2)
    (B : ℕ → Bool → Bool → SelectedP180ScalarOccurrence → VM 0 2)
    (m : ℕ → Bool → Bool → SelectedP180ScalarOccurrence → ℝ≥0∞)
    (hPrice : ∀ j a b, (∑' o, m j a b o) ≠ ⊤)
    (hPlanePrice : ∀ j a b o, (B j a b o).variation univ ≤ m j a b o)
    (hPhysicalPrice : ∀ j a b, ∀ᶠ L : ℝ in atTop, ∀ o, (A j a b L o).variation univ ≤ m j a b o)
    (hPhysicalPlane : ∀ j a b o, Tendsto (fun L => VectorMeasure.etvDist (A j a b L o) (B j a b o))
      atTop (𝓝 0)) :
    let c := packet7InitialRadius D
    let Q := packet7C3Parameters D
    let test (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)) (L : ℝ) (x : Pos 0 2) :=
      packet8PeriodicShellTest (c/2) L
        (fun p => packet8ProfileFourier J₁ (Q.chart p) * packet8ProfileFourier J₂ (-Q.chart p))
        (x (.inr 0) - x (.inr 1))
    let exterior (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)) (L : ℝ) (Y : VM 0 2) :=
      ((c/2 : ℝ) : ℂ)^2 * ∫ᵛ x, test J₁ J₂ L x ∂[ContinuousLinearMap.mul ℝ ℂ; Y]
    let profiles a b := packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1)
    let bare a b J₁ J₂ := packet9BareProfileFourier (profiles a b J₁ J₂) (packet9InitialDensity D g)
    let value j L a b J₁ J₂ := gmt20SignedShellScalar Q packet7C3UVProfile c packet7Gaussian (g : ℂ)
      (fun k => Z k L) (bare a b J₁ J₂) j L
    (∀ j a b, ∀ᶠ L : ℝ in atTop,
      (∀ᶠ M : ℕ in atTop, ∀ o, (U j a b L M o).variation univ ≤ m j a b o) ∧
      ∀ o, Tendsto (fun M => VectorMeasure.etvDist (U j a b L M o) (A j a b L o)) atTop (𝓝 0)) →
    (∀ j a b ψ J₁ J₂, Packet8WardTestProfiles (packet8NativeBall cap) ψ J₁ J₂ →
      ∀ᶠ L : ℝ in atTop, AnalyticAt ℂ (value j L a b J₁ J₂) 0 ∧ ∀ hL : 0 < L,
        (∀ᶠ M : ℕ in atTop, AnalyticAt ℂ (shell ⟨D,L,hL,M⟩ g (bare a b J₁ J₂) j) 0) ∧
        Tendsto (fun M : ℕ => gmt20MixedDerivative (shell ⟨D,L,hL,M⟩ g (bare a b J₁ J₂) j))
          atTop (𝓝 (gmt20MixedDerivative (value j L a b J₁ J₂)))) →
    (∀ j a b ψ J₁ J₂, Packet8WardTestProfiles (packet8NativeBall cap) ψ J₁ J₂ →
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
        HasSum (fun o => exterior J₁ J₂ L (U j a b L M o))
          (gmt20MixedDerivative (shell ⟨D,L,hL,M⟩ g (bare a b J₁ J₂) j))) →
    (∀ j a b ψ J₁ J₂, Packet8WardTestProfiles (packet8NativeBall cap) ψ J₁ J₂ →
      Tendsto (fun L => packet9ShellScalarAt D g (profiles a b J₁ J₂) j L -
        gmt20MixedDerivative (value j L a b J₁ J₂)) atTop (𝓝 0)) →
    P267OccurrenceRows D g cap Z := by
  intro c Q test exterior profiles bare value hCutoff hAnalytic hFinite hCompare
  refine ⟨A,B,m,hPrice,hPlanePrice,hPhysicalPrice,hPhysicalPlane,?_⟩
  intro j a b ψ J₁ J₂ hJ
  have hAn := hAnalytic j a b ψ J₁ J₂ hJ
  obtain ⟨_, C, _, hTest⟩ := packet8_selectedPeriodicCorrelation_tendsto D hJ
  refine ⟨hAn,?_,hCompare j a b ψ J₁ J₂ hJ⟩
  filter_upwards [hCutoff j a b,hPhysicalPrice j a b,hAn,hFinite j a b ψ J₁ J₂ hJ,
    hTest,eventually_gt_atTop (0 : ℝ)] with L hCut hA hAn hSigned hT hL
  exact finiteWindowOccurrence_hasSum_of_pricedCutoffVariation (U j a b L) (A j a b L) (m j a b)
    (hPrice j a b) (test J₁ J₂ L) hT.1 C hT.2 (((c/2 : ℝ) : ℂ)^2)
    (fun M => gmt20MixedDerivative (shell ⟨D,L,hL,M⟩ g (bare a b J₁ J₂) j))
    (gmt20MixedDerivative (value j L a b J₁ J₂)) hA hCut.1 hCut.2 (hSigned hL) (hAn.2 hL).2

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
