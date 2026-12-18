-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3SeedPinnedFourier
public import TiltedIsing.Impl.Reference.C3QuarticOccupiedRestartInput
import Mathlib.Tactic

/-! # Fourier readout on the actual ordinary UV restart -/

public section

open Filter MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG TwoBlock

/-- The actual source-free UV-removed coordinate on the compact-width
coupling disc, expressed as a sum of pinned Fourier coefficients.
The retained row specifies the basis order, and its momenta remain
at the original period. This is the untrimmed ordinary leaf of the
restart in §5.7.1 [`sec:sharp-source-flow`]. -/
theorem packet7C3WardUVRestart_retainedFourier_of_cutoffLimits_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Set.Ioi 0) :
    ∃ γ > 0, ∀ (G : AdaptedInfraredCutoffData), packet7InitialRadius G / 2 ∈ K →
      let s := packet7InitialRadius G / 2
      let c := packet7InitialRadius G
      let P := packet7C3Parameters G
      ∀ (L : ℝ) (hL : 0 < L) (hs : 0 < s) [Fact (0 < s*L)], 1 ≤ s*L →
      ∀ (k : ℤ), (2 : ℝ)^k ≤ s → ∀ (top : NativeUVC3TopDilation),
      (∀ (M : ℕ) n, P.uvCutoff L ((M : ℤ)+k+1) n = nativeUVC3TopCutoff (s*L) top M n) →
      ∀ (u : Finset (Fin (4*irDim c L))) (hu : 2 ≤ u.card)
        (i : Fin u.card → Fin (irDim c L)) (p : Fin u.card → Bool),
      (∀ j, u.orderEmbOfFin rfl j = phiIdx (i j) (p j)) →
      let m j := (irEquiv c L).symm (i j)
      let labels j := (decide ((m j).2 = 1), !(p j))
      (∑ j, packet7C3RetainedPhaseSign (!(p j)) • referenceDensityShellMomentum (s*L) (m j).1.val) = 0 →
      ∀ (U : (Fin u.card → Bool × Bool) → ℕ → VectorMeasure ((Fin u.card ⊕ Fin 0) → ℝ × ℝ) ℂ),
      (∀ β r, IsFiniteMeasure (U β r).variation) →
      (∀ β r, Tendsto (fun M : ℕ => VectorMeasure.etvDist (U β r)
        (nativeUVC3TopCoefficient (s*L) s (mul_pos hs hL) hs top 0 M (r+1) Fin.elim0 β
          (.inl ⟨0, by omega⟩))) atTop (𝓝 0)) →
      ∀ g : ℂ, ‖g / (P.discriminant : ℂ)‖ < γ →
        HasSum (fun r => (g / (P.discriminant : ℂ))^(r+1) *
          ((L : ℂ)^2 * (packet7C3SeedPhysicalFactor G u.card : ℂ) * (∏ j, if p j then (1 : ℂ) else -1)) *
            ∑ π : Equiv.Perm (Fin u.card), (π.sign : ℂ) *
              ∫ᵛ x, packet7C3RetainedFourierPhase (s*L) (fun j => (m (π j)).1.val)
                (fun j => !(p (π j))) x ∂[ContinuousLinearMap.mul ℝ ℂ; U (labels ∘ π) r])
          (((L : ℂ)^2)^u.card *
            (basis _).coord u (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L)) := by
  obtain ⟨γ, hγ, H⟩ := packet7C3WardUVRestart_restoredOrders_of_cutoffLimits_on_compact K hK hpos
  refine ⟨γ, hγ, ?_⟩
  intro G hWidth s c P L hL hs hFact hSide k hk top htop u hu i p hrow m labels hzero U hU hLim g hg
  let T := s*L
  let d : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
  have hsums := (H G hWidth L hL hs hSide k hk top htop u hu U hLim g hg).mul_left
    (((L : ℂ)^2)^u.card)
  refine HasSum.congr_fun hsums fun r => Eq.symm ?_
  have hpair := packet7C3WardRetainedTest_pair_restored_eq_pinnedFourier c L T (mul_pos hs hL) d u i p
    hrow (fun β => U β r) (fun β => hU β r) hzero
  have hfactor := packet7C3SeedRetainedArea_eq_physicalFactor G L hL u.card
  dsimp only at hfactor
  change (((L : ℂ)^2)^u.card) * ((d⁻¹ * ((T : ℂ)^2)⁻¹)^u.card * (T : ℂ)^2) =
    (L : ℂ)^2 * (packet7C3SeedPhysicalFactor G u.card : ℂ) at hfactor
  dsimp only at hpair
  change (((L : ℂ)^2)^u.card) * ((g / (P.discriminant : ℂ))^(r+1) *
    ∑ β, ∫ᵛ x, packet7C3WardRetainedTest c L T d u β Fin.elim0 x
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (U β r)]) = _
  rw [hpair]
  simp only [← hfactor]
  ring

end TiltedIsing.Impl.Reference
