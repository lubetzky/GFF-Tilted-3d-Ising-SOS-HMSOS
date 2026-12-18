-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVInputRevised
import Mathlib.Tactic.Ring

/-! # Positive-field ultraviolet data for the restart -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TwoBlock GMT20Parameters

/-- The physical branch of the coefficient dictionary on the retained field carrier. -/
@[expose] def Packet9UVPositiveFieldDictionary (D : AdaptedInfraredCutoffData)
    (K : FamilyV2) (L : ℝ) (N : ℤ) : Prop :=
  let P := packet7C3Parameters D
  let B := packet7InitialRadius D
  ∀ (f m r : ℕ), 2 ≤ f → ∀ (v : Fin f → IRPair B L × Bool)
      (ω : Fin m → ℤˣ) (n : Fin m → ℤ × ℤ),
    let J := fun i => packet8UVPlaneWave L (ω i) (packet8UVTransfer D L (n i))
    let a := fun i => (irEquiv B L) (v i).1
    let S := Finset.univ.image fun i => phiIdx (a i) (v i).2
    let sign := (basis _).repr ((List.ofFn fun i => phi (v i).2 (a i)).prod) S
    let raw := fun g t => coordV2 S (gmt20NativeRestrictModes B B L
      (gmt20SignedUVWeight P packet7C3UVProfile B packet7Gaussian g J L N t))
    let μ := K f m (fun i => ((v i).1.2, (v i).2)) ω r L N 0
    let factor := packet8UVPhysicalOrderFactor D r m *
      Real.rpow (packet8UVDiscriminant D) ((f : ℝ) / 4)
    AnalyticAt ℂ (fun z : ℂ × (Fin m → ℂ) => raw z.1 z.2) 0 ∧
    sign * taylorV2 r raw =
      if ∀ i, packet7C3UVProfile.cutoff P L N (v i).1.1.val ≠ 0 then
        (factor : ℂ) * projectionV2 L
          (fun i => let k := adaptedMode L (v i).1.1.val; if (v i).2 then k else -k)
          (fun j => (2 * Real.pi / L * (n j).1, 2 * Real.pi / L * (n j).2)) μ
      else 0

/-- Joint weighted mass of the unscaled retained positive-field measures. -/
@[expose] def Packet9UVPositiveFieldUnitMass (D : AdaptedInfraredCutoffData)
    (K : FamilyV2) (a b γ c C L : ℝ) (N : ℤ) : Prop :=
  let A := max a (a * Real.rpow (packet8UVDiscriminant D) (1 / 4))
  (∑' f : ℕ, ∑' m : ℕ, ∑' r : ℕ, ENNReal.ofReal A ^ (f + 2) * ENNReal.ofReal b ^ m *
    ENNReal.ofReal γ ^ r * massV2 D K c L N (f + 2) m r 0 false) ≤ ENNReal.ofReal C

/-- Joint weighted mass with the exact coupling, source and field conversion. -/
@[expose] def Packet9UVPositiveFieldPhysicalMass (D : AdaptedInfraredCutoffData)
    (K : FamilyV2) (a b γ c C L : ℝ) (N : ℤ) : Prop :=
  (∑' f : ℕ, ∑' m : ℕ, ∑' r : ℕ, ENNReal.ofReal a ^ (f + 2) * ENNReal.ofReal b ^ m *
    ENNReal.ofReal γ ^ r * ENNReal.ofReal (packet8UVPhysicalOrderFactor D r m *
      Real.rpow (packet8UVDiscriminant D) (((f + 2 : ℕ) : ℝ) / 4)) *
    massV2 D K c L N (f + 2) m r 0 false) ≤ ENNReal.ofReal C

/-- Positive-field part on its original period and cutoff range.
The same measure family carries the signed dictionary, cutoff limits and absolute mass. -/
@[expose] def Packet9UVPositiveFieldP180 (D : AdaptedInfraredCutoffData)
    (a bu γu bg γg c c' C : ℝ) : Prop :=
  0 < a ∧ 0 < c' ∧ c' < c ∧ 0 < C ∧ 0 < bu ∧ 0 < bg ∧
  bg ≤ Real.sqrt (packet8UVDiscriminant D) * bu ∧
  Packet8UVRadiusTransport D γg γu ∧ Packet8UVVacuumZeroFree D γg ∧
  ∃ K : FamilyV2,
    (∀ f m α ω r, 2 ≤ f → limitsV2 D c' (fun L N => K f m α ω r L N 0)) ∧
    ∀ L, 8 ≤ packet8UVTorusSize D L → ∀ N, packet7InitialRadius D ≤ gmt20NativeUVRadius N →
      Packet9UVPositiveFieldDictionary D K L N ∧
      (∀ f m α ω r, 2 ≤ f →
        let μ := K f m α ω r L N 0
        μ.variation univ < ⊤ ∧ μ.variation (cellV2 (f + m) L)ᶜ = 0 ∧ (Odd f → μ = 0)) ∧
      Packet9UVPositiveFieldUnitMass D K a bu γu c C L N

/-- Specializing at the physical cutoff gives the retained-field dictionary. -/
theorem packet9UVPositiveFieldDictionary_of_dictionaryV2
    {D : AdaptedInfraredCutoffData} {K : FamilyV2} {L : ℝ} {N : ℤ}
    (h : dictionaryV2 D K L N) : Packet9UVPositiveFieldDictionary D K L N := by
  intro f m r hf v ω n
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, f = k + 2 := ⟨f - 2, by omega⟩
  exact h true N le_rfl 0 (fun _ => ⟨rfl, rfl⟩) (k + 2) m r v ω n

/-- The corresponding data give the package with the original radii and signed measures. -/
theorem packet9UVPositiveFieldP180_of_gaussianUVAtV2
    {D : AdaptedInfraredCutoffData} {a bu γu bg γg c c' C : ℝ}
    (ha : 0 < a) (h : Packet8GaussianUVAtV2 D a bu γu bg γg c c' C) :
    Packet9UVPositiveFieldP180 D a bu γu bg γg c c' C := by
  obtain ⟨K, hLim, hFinite⟩ := h.kernels
  refine ⟨ha, h.quadratic.2.1, h.quadratic.2.2.1, h.bound_pos,
    h.sources.2.1, h.sources.1, h.sources.2.2, h.coupling, h.vacuum, K, ?_, ?_⟩
  · intro f m α ω r hf
    exact hLim f m α ω r (Or.inl hf)
  · intro L hL N hN
    obtain ⟨hDict, hMeasure, _, hMass, _, _⟩ := hFinite L hL N hN
    exact ⟨packet9UVPositiveFieldDictionary_of_dictionaryV2 hDict,
      fun f m α ω r _ => hMeasure f m α ω r 0, hMass⟩

/-- The transported radii absorb the two inverse discriminant powers.
The positive field factor is paid for by the degree weight already present. -/
theorem packet9UVPositiveFieldPhysicalMass_of_unitMass
    {D : AdaptedInfraredCutoffData} {K : FamilyV2} {a bu γu bg γg c C L : ℝ} {N : ℤ}
    (ha : 0 < a) (hbu : 0 < bu) (hbg : 0 < bg)
    (hb : bg ≤ Real.sqrt (packet8UVDiscriminant D) * bu)
    (hγ : Packet8UVRadiusTransport D γg γu)
    (hMass : Packet9UVPositiveFieldUnitMass D K a bu γu c C L N) :
    Packet9UVPositiveFieldPhysicalMass D K a bg γg c C L N := by
  let Δ := packet8UVDiscriminant D
  let A := max a (a * Δ ^ (1 / (4 : ℝ)))
  have hΔ : 0 < Δ := packet8UVDiscriminant_pos D
  have hA : 0 ≤ A := ha.le.trans (le_max_left _ _)
  unfold Packet9UVPositiveFieldPhysicalMass
  refine le_trans (ENNReal.tsum_le_tsum fun f => ENNReal.tsum_le_tsum fun m =>
    ENNReal.tsum_le_tsum fun r => ?_) hMass
  refine mul_le_mul' ?_ le_rfl
  have hfactor : packet8UVPhysicalOrderFactor D r m =
      (Δ ^ r)⁻¹ * ((Real.sqrt Δ) ^ m)⁻¹ := by
    unfold packet8UVPhysicalOrderFactor
    change Δ ^ (-(r : ℝ) - (m : ℝ) / 2) = _
    rw [show -(r : ℝ) - (m : ℝ) / 2 = -(r : ℝ) + -((1 / 2 : ℝ) * m) by ring,
      Real.rpow_add hΔ, Real.rpow_neg hΔ.le, Real.rpow_neg hΔ.le,
      Real.rpow_natCast, Real.rpow_mul_natCast hΔ.le, Real.sqrt_eq_rpow]
  have hfield (f : ℕ) : a ^ f * Δ ^ ((f : ℝ) / 4) ≤ A ^ f := by
    rw [show (f : ℝ) / 4 = (1 / 4 : ℝ) * f by ring,
      Real.rpow_mul_natCast hΔ.le, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (le_max_right _ _) f
  have hsource : bg ^ m * ((Real.sqrt Δ) ^ m)⁻¹ ≤ bu ^ m := by
    rw [← div_eq_mul_inv, ← div_pow]
    exact pow_le_pow_left₀ (by positivity)
      ((div_le_iff₀ (Real.sqrt_pos.2 hΔ)).2 (by simpa [mul_comm] using hb)) m
  have hγg : 0 < γg := hγ.1
  have hcoupling : γg ^ r * (Δ ^ r)⁻¹ ≤ γu ^ r := by
    rw [← div_eq_mul_inv, ← div_pow]
    exact pow_le_pow_left₀ (by positivity)
      ((div_le_iff₀ hΔ).2 (by simpa [mul_comm] using hγ.2.2)) r
  change _ ≤ ENNReal.ofReal A ^ (f + 2) * ENNReal.ofReal bu ^ m * ENNReal.ofReal γu ^ r
  rw [hfactor, ← ENNReal.ofReal_pow ha.le, ← ENNReal.ofReal_pow hbg.le,
    ← ENNReal.ofReal_pow hγ.1.le, ← ENNReal.ofReal_pow hA,
    ← ENNReal.ofReal_pow hbu.le, ← ENNReal.ofReal_pow hγ.2.1.le]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ a ^ (f + 2)),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ a ^ (f + 2) * bg ^ m),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ a ^ (f + 2) * bg ^ m * γg ^ r),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ A ^ (f + 2)),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ A ^ (f + 2) * bu ^ m)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (a ^ (f + 2) * Δ ^ (((f + 2 : ℕ) : ℝ) / 4)) *
        (bg ^ m * ((Real.sqrt Δ) ^ m)⁻¹) * (γg ^ r * (Δ ^ r)⁻¹) := by simp only [Δ, Real.rpow_eq_pow]; ring
    _ ≤ _ := by
      gcongr
      exact hfield (f + 2)

end TiltedIsing.Impl.RG.Weak51
