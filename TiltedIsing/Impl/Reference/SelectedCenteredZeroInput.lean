-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryUVBound
public import TiltedIsing.Impl.Reference.SelectedCenteredKineticRestoration
import all TiltedIsing.Impl.Reference.ReceivingContractions
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic

/-! # The signed ordinary exponent in the first centered shell

The ordinary restart and the kinetic subtraction are tested on the same
fixed exterior carrier and the same Haar-restored probes. The scalar
field division then acts on the full incoming coefficient once.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- The positive exterior coordinates of the incoming ordinary action
used by the centered vacuum and pair on shell zero. The term at index
zero includes the subtracted kinetic coefficient. Each coupling order
is in the native field units after incoming normalization.
The same ordinary coefficients have the orderwise total-variation
limit on the compact width set. The localized action gives the exact connected scalar by
`nativeCenteredLogCoefficient_eq_localizedKinetic`. -/
theorem nativeCenteredZeroInput_coord_hasSum_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) (ρ : ℝ) (hρ : 0 < ρ) :
    let Side := {T : ℝ // 1 ≤ T}
    ∃ κ > 0, ∃ d > 0, ∃ C > 0,
      ∃ (U : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → K → Side → ℕ →
          VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (Uplane : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → K → ℕ →
          VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ),
        (∀ (f : ℕ) (hf : 2 ≤ f) (β : Fin f → Bool × Bool) (r : ℕ) (η : ℝ≥0∞), 0 < η →
          ∀ᶠ T in (atTop : Filter Side), ∀ w : K,
            VectorMeasure.etvDist (U f hf β w T r) (Uplane f hf β w r) ≤ η) ∧
        (∀ (w : K) (T : Side) (u : ℂ), ‖u‖ < d →
          letI : Fact (0 < T.val) := ⟨zero_lt_one.trans_le T.property⟩
          let A (f r : ℕ) : ℝ≥0∞ := if hf : 2 ≤ f then
            ∑ β, ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus T ∘ x)
              ∂(U f hf β w T r).variation
            else 0
          (∑' f : ℕ, ENNReal.ofReal (ρ^f) *
            ∑' r : ℕ, ENNReal.ofReal (‖u‖^(r+1)) * A f (r+1)) ≤ ENNReal.ofReal (C * ‖u‖)) ∧
        ∀ (G : AdaptedInfraredCutoffData) (hG : packet7InitialRadius G / 2 ∈ K),
          let P := packet7C3Parameters G
          let c := packet7InitialRadius G
          let s := c/2
          ∀ (L : ℝ), 0 < L → ∀ (hSide : 1 ≤ s*L),
          let T := s*L
          let side : Side := ⟨T, hSide⟩
          letI : Fact (0 < T) := ⟨zero_lt_one.trans_le hSide⟩
          let w : K := ⟨s, hG⟩
          let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
          ∀ (g : ℂ), ‖g / (P.discriminant : ℂ)‖ < d →
          let z := nativeStepRatio G g 0
          let V := gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L
          let J := rescaleEven (1 + z)⁻¹ (V - nativeCenteredKinetic P c L 0 z)
          ∀ (u : Finset (Fin (4*irDim c L))) (hu : 2 ≤ u.card),
            let ordinary (r : ℕ) :=
              (g / (P.discriminant : ℂ))^(r+1) *
                ∑ β, ∫ᵛ y, packet7C3WardRetainedTest c L T a u β
                  (Fin.elim0 : Fin 0 → ReferenceUVSquareTorus T → ℂ) y
                ∂[ContinuousLinearMap.mul ℝ ℂ;
                  referenceUV_restoreCoefficient T (U u.card hu β w side (r+1))]
            let kinetic :=
              ∑ v : ℤˣ, ∫ᵛ y, (basis _).coord u (ExteriorAlgebra.ιMulti ℂ 2
                (fun i => packet7C3RetainedPositionProbe c L T a
                  (decide (v = 1), i = 0) (y (.inl i))))
                ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T
                  (nativeCenteredC3KineticCoefficient P s T 0 z a v)]
            HasSum (fun r : ℕ => (1+z)⁻¹ ^ (u.card/2) *
              (ordinary r - if r = 0 then kinetic else 0)) ((basis _).coord u J) := by
  intro Side
  obtain ⟨κ, hκ, d, hd, C, hC, U, Uplane, hplane, hmass, H⟩ :=
    nativeOrdinaryUVRestart_signedMass_on_compact K hK hpos ρ hρ
  refine ⟨κ, hκ, d, hd, C, hC, U, Uplane, hplane, hmass, ?_⟩
  intro G hG P c s L hL hSide T side w a g hg z V J u hu ordinary kinetic
  have hOrd : HasSum ordinary ((basis _).coord u V) :=
    H G hG L hL hSide g hg u hu
  have hs : 0 < s := hpos hG
  letI periodPositive : Fact (0 < s*L) := ⟨mul_pos hs hL⟩
  have hc : c = 2*s := by dsimp only [s]; ring
  have ha : a ≠ 0 := by
    dsimp only [a]
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (mul_pos (pow_pos hs _) P.sqrtDisc_pos)).ne')
  have hKin : (basis _).coord u (nativeCenteredKinetic P c L 0 z) = kinetic :=
    nativeCenteredKinetic_coord_eq_restoredPairings P hc hs hL 0 z a ha u
  have hsK : HasSum (fun r : ℕ => if r = 0 then kinetic else 0) kinetic := hasSum_ite_eq 0 kinetic
  have h := (hOrd.sub hsK).mul_left ((1+z)⁻¹ ^ (u.card/2))
  change HasSum _ ((basis _).coord u (rescaleEven (1 + z)⁻¹
    (V - nativeCenteredKinetic P c L 0 z)))
  rw [coord_rescaleEven, map_sub, hKin]
  exact h

end TiltedIsing.Impl.Reference.Packet7R1
