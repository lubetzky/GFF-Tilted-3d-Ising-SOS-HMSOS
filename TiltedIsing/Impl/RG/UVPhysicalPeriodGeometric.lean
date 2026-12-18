-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVPhysicalPeriodUniformMass
import all TiltedIsing.Impl.RG.UVPhysicalCoefficientGeometric
import TiltedIsing.Impl.RG.UVOrderedExteriorReadout
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Tactic

/-! # Geometric physical coefficient majorants at fixed period -/

public section

open scoped ENNReal TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TwoBlock GMT20Parameters

/-- A single exponential rate controls all retained Taylor coefficients at admissible
periods. The multiplicative constant may depend on the period and exterior degree. -/
theorem packet9UV_physicalTaylor_geometric_uniformInPeriod
    (D : AdaptedInfraredCutoffData) (hs : 0 < packet7InitialRadius D / 2)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    let c := packet7InitialRadius D
    let s := c / 2
    let P := packet7C3Parameters D
    ∃ A > (0 : ℝ), ∀ {L : ℝ}, 0 < L → 1 ≤ s*L → ∀ [Fact (0 < s*L)],
    ∀ {d : ℕ} (u : Finset (Fin (2*d))), Even u.card → 2 ≤ u.card →
    let T := s*L
    ∃ C ≥ (0 : ℝ),
      ∀ (k : ℤ), (2 : ℝ)^k ≤ s → ∀ (top : NativeUVC3TopDilation) (M : ℕ), 1 ≤ M →
      c ≤ gmt20NativeUVRadius ((M : ℤ)+k+1) →
      (∀ n, P.uvCutoff L ((M : ℤ)+k+1) n = nativeUVC3TopCutoff T top M n) →
      ∀ (m r : ℕ) [Nonempty (Fin (r+m))],
      ∀ (v : Fin u.card → IRPair c L × Bool), Function.Injective v →
      ∀ (w : Fin m → ℤˣ) (n : Fin m → ℤ × ℤ),
        let J := fun i => packet8UVPlaneWave L (w i) (packet8UVTransfer D L (n i))
        let S := Finset.univ.image fun i => phiIdx ((irEquiv c L) (v i).1) (v i).2
        let raw g t := coordV2 S (gmt20NativeRestrictModes c c L
          (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian g J L ((M : ℤ)+k+1) t))
        ‖taylorV2 r raw‖ ≤ C * A^(m+r) := by
  intro c s P
  let F : ℂ := Real.sqrt (s^3 * P.sqrtDisc)
  let B := max ‖((P.discriminant : ℂ)⁻¹)‖ₑ ‖((P.sqrtDisc : ℂ)*(s : ℂ))⁻¹‖ₑ
  obtain ⟨a, ha, b, hb, γ, hγ, C, hC, hBound⟩ :=
    packet9UV_signedTaylor_weighted_bound_uniformInPeriod D hs ε hε hsmall
  let w₀ := min 1 (min a (min b γ))
  let A := max 1 (B * w₀⁻¹)
  have hw : 0 < w₀ := lt_min zero_lt_one (lt_min ha (lt_min hb hγ))
  have hA : A ≠ ⊤ := by
    have hB : B ≠ ⊤ := by dsimp [B]; finiteness
    exact (max_lt_iff.mpr ⟨by simp,
      (ENNReal.mul_ne_top hB (ENNReal.inv_ne_top.mpr hw.ne')).lt_top⟩).ne
  have hBig : 0 < A.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le (le_max_left _ _)).ne' hA
  refine ⟨A.toReal, hBig, ?_⟩
  intro L hL hT₁ _ d u hu hf T
  let C₀ := ENNReal.ofReal ((1 + packet8UVTorusSize D L)^2) * C
  let K := ‖F / (T : ℂ)^2‖ₑ^u.card * (2 * ‖(u.card.factorial : ℂ) * (T : ℂ)^2‖ₑ * C₀)
  have hK : K ≠ ⊤ := by
    have hC₀ : C₀ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC
    dsimp [K]
    finiteness
  have hCK : K*w₀⁻¹^u.card ≠ ⊤ :=
    ENNReal.mul_ne_top hK (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hw.ne'))
  refine ⟨(K*w₀⁻¹^u.card).toReal, ENNReal.toReal_nonneg, ?_⟩
  intro k hk top M hM hN htop m r _ v hv w n J S raw
  let q (i : Fin u.card) := phiIdx ((irEquiv c L) (v i).1) (v i).2
  have hq : Function.Injective q := by
    intro i j h
    obtain ⟨h₁, h₂⟩ := phiIdx_inj.mp h
    exact hv (Prod.ext ((irEquiv c L).injective h₁) h₂)
  have h := hBound hL hT₁ k hk top M hM hN htop d m r u hu hf v hv w n
  let sign := (basis _).repr ((List.ofFn fun i => gen (q i)).prod) S
  change γ^r*b^m*a^u.card*‖sign*taylorV2 r raw‖ₑ ≤ B^(m+r)*K at h
  have hSign : ‖sign‖ₑ = 1 := enorm_wordSign_of_injective q hq
  rw [enorm_mul, hSign, one_mul] at h
  have h' : ‖taylorV2 r raw‖ₑ ≤ (K*w₀⁻¹^u.card) * A^(m+r) := by
    refine (geometric_of_jointWeight ha hb hγ h).trans ?_
    gcongr
    exact le_max_right _ _
  have hf := ENNReal.toReal_le_toReal (a := ‖taylorV2 r raw‖ₑ)
    (b := (K*w₀⁻¹^u.card) * A^(m+r)) (by finiteness)
    (ENNReal.mul_ne_top hCK (ENNReal.pow_ne_top hA))
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_enorm] using hf.mpr h'

end TiltedIsing.Impl.RG.Weak51
