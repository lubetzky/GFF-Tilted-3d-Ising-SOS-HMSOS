-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3SeedFourierSeries
import Mathlib.Tactic

/-! # Evaluated prepared coordinate on the compact-width native restart -/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG TwoBlock

/-- Evaluation in the coupling gives the signed retained Fourier
coordinate of the native UV restart. The degree-two case is included
before the kinetic subtraction and field rescaling. -/
theorem packet7C3UVRestart_coord_eq_pinnedFourier_of_cutoffLimits_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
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
      let V β r := (g / (P.discriminant : ℂ))^(r+1) • U β r
      ∀ hV : ∀ β, (∑' r, (V β r).variation univ) ≠ ⊤,
      let W β := referenceUV_sumCoefficients (V β) (hV β)
      ((L : ℂ)^2)^u.card * (basis _).coord u
          (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L) =
        ((L : ℂ)^2 * (packet7C3SeedPhysicalFactor G u.card : ℂ) * (∏ j, if p j then (1 : ℂ) else -1)) *
          ∑ π : Equiv.Perm (Fin u.card), (π.sign : ℂ) *
            ∫ᵛ x, packet7C3RetainedFourierPhase (s*L) (fun j => (m (π j)).1.val)
              (fun j => !(p (π j))) x ∂[ContinuousLinearMap.mul ℝ ℂ; W (labels ∘ π)] := by
  obtain ⟨γ, hγ, H⟩ := packet7C3WardUVRestart_retainedFourier_of_cutoffLimits_on_compact K hK hpos
  refine ⟨γ, hγ, ?_⟩
  intro G hWidth s c P L hL hs hFact hSide k hk top htop u hu i p hrow m labels hzero U hU hLim g hg V hV W
  let C := (L : ℂ)^2 * (packet7C3SeedPhysicalFactor G u.card : ℂ) * (∏ j, if p j then (1 : ℂ) else -1)
  let d := g / (P.discriminant : ℂ)
  have hnative := H G hWidth L hL hs hSide k hk top htop u hu i p hrow hzero U hU hLim g hg
  have hseries := (packet7C3RetainedFourier_hasSum_of_orderMass (s*L) (fun j => (m j).1.val)
    labels d U hU hV).mul_left C
  refine hnative.unique (HasSum.congr_fun hseries fun r => ?_)
  change d^(r+1) * C * _ = C * (d^(r+1) * _)
  rw [mul_comm (d^(r+1)) C, mul_assoc]
  rfl

/-- The prepared ordinary UV leaf, for degree at least four and zero
total signed momentum, is the signed Fourier symbol of the evaluated
pinned measure at that period. The same coupling and field ratio are
used on both sides. The remaining volume factor is the original torus
area, with the basis colour sign of the chosen ordered word. -/
theorem packet7C3PreparedUVRestart_coord_eq_pinnedFourier_of_cutoffLimits_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ γ > 0, ∀ (G : AdaptedInfraredCutoffData), packet7InitialRadius G / 2 ∈ K →
      let s := packet7InitialRadius G / 2
      let c := packet7InitialRadius G
      let P := packet7C3Parameters G
      ∀ (L : ℝ) (hL : 0 < L) (hs : 0 < s) [Fact (0 < s*L)], 1 ≤ s*L →
      ∀ (k : ℤ), (2 : ℝ)^k ≤ s → ∀ (top : NativeUVC3TopDilation),
      (∀ (M : ℕ) n, P.uvCutoff L ((M : ℤ)+k+1) n = nativeUVC3TopCutoff (s*L) top M n) →
      ∀ (u : Finset (Fin (4*irDim c L))) (hu : 4 ≤ u.card)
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
      let V β r := (g / (P.discriminant : ℂ))^(r+1) • U β r
      ∀ hV : ∀ β, (∑' r, (V β r).variation univ) ≠ ⊤,
      let W β := referenceUV_sumCoefficients (V β) (hV β)
      ∀ z : ℂ,
        ((L : ℂ)^2)^u.card * (basis _).coord u
          (gmt20NativeShellInput P c L z (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L)) =
        (1+z)⁻¹ ^ (u.card/2) *
          ((L : ℂ)^2 * (packet7C3SeedPhysicalFactor G u.card : ℂ) * (∏ j, if p j then (1 : ℂ) else -1)) *
          ∑ π : Equiv.Perm (Fin u.card), (π.sign : ℂ) *
            ∫ᵛ x, packet7C3RetainedFourierPhase (s*L) (fun j => (m (π j)).1.val)
              (fun j => !(p (π j))) x ∂[ContinuousLinearMap.mul ℝ ℂ; W (labels ∘ π)] := by
  obtain ⟨γ, hγ, H⟩ := packet7C3UVRestart_coord_eq_pinnedFourier_of_cutoffLimits_on_compact K hK hpos
  refine ⟨γ, hγ, ?_⟩
  intro G hWidth s c P L hL hs hFact hSide k hk top htop u hu i p hrow m labels hzero U hU hLim g hg V hV W z
  have he := H G hWidth L hL hs hSide k hk top htop u (by omega) i p hrow hzero U hU hLim g hg hV
  rw [packet7C3Prepared_coord_of_card_ne_two P c L z _ u (by omega), mul_left_comm, he, ← mul_assoc]

end TiltedIsing.Impl.Reference
