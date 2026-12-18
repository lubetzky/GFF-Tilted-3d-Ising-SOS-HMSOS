-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardPointShellCutoffBounds
public import TiltedIsing.Impl.RG.WardMergerFiniteCutoffLimits
import TiltedIsing.Impl.RG.FirstSourcesFiniteAlgebraNorm
import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePhysicalRow
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock
open TiltedIsing.Impl.RG.FirstSourceGaussianBanach

noncomputable local instance (m : ℕ) : FiniteDimensional ℂ (Alg m) :=
  Module.Finite.of_basis (basis _)

noncomputable local instance (m : ℕ) : NormedRing (Alg m) :=
  firstSourceFiniteAlgebraNormedRing (Alg m)

noncomputable local instance (m : ℕ) : NormedAlgebra ℂ (Alg m) :=
  firstSourceFiniteAlgebraNormedAlgebra (Alg m)

/-- The common point-shell estimate yields the Ward terminal bound
after passing the UV cutoff on the actual tested marks. The finite test
budgets are fixed before the stop and the period. -/
theorem packet8Ward_terminal_of_pointShell_and_UVBudgets
    (D : AdaptedInfraredCutoffData) (g : ℝ) (κ ε : ℝ)
    (G Z : ℝ≥0∞) (hZ : 0 < Z) (hg : ‖(g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖ₑ ≤ G)
    (ω : Fin 2 → ℤˣ) (a : Fin 2 → Set.Ici (1 : ℝ) → (ℤ × ℤ) → ℂ)
    (S : Fin 2 → Set.Ici (1 : ℝ) → Finset (ℤ × ℤ))
    (A C : ℝ) (B : Fin 2 → ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hB : ∀ i, 0 ≤ B i) :
    let s := packet7InitialRadius D / 2
    let hs := packet7C3PositionScale_pos D
    let hL (L : Set.Ici (1 : ℝ)) := zero_lt_one.trans_le L.property
    let hT (L : Set.Ici (1 : ℝ)) : Fact (0 < s*L.val) := ⟨mul_pos hs (hL L)⟩
    let UV (L : Set.Ici (1 : ℝ)) (N : ℤ) :=
      packet7C3WardUVWeight D (g : ℂ) L.val N (ω 0) (ω 1) (a 0 L) (a 1 L)
    (∀ H : ℕ, ∀ᶠ L : Set.Ici (1 : ℝ) in atTop, @PointShellDecay D g L.val (hT L) κ ε H) →
    (∀ᶠ L : Set.Ici (1 : ℝ) in atTop,
      haveI := hT L
      let T := s*L.val
      let J i := packet7C3WardSpatialProfile T (S i L) (a i L)
      1 ≤ T ∧ (∀ i p, p ∉ S i L → a i L p = 0) ∧
      (∀ i, ‖wordFactor D g L.val (fun _ : Fin 1 => ω i) 0‖ₑ *
        (∫⁻ z, ‖J i z‖ₑ) ≤ ENNReal.ofReal (B i) * Z^1) ∧
      (∃ P : ℝ≥0∞, (∀ z, ‖J 1 z‖ₑ ≤ P) ∧
        ‖wordFactor D g L.val ω 0‖ₑ * ((∫⁻ z, ‖J 0 z‖ₑ)*P) ≤ ENNReal.ofReal A * Z^2) ∧
      (∀ᶠ N : ℤ in atTop, ∃ (k : ℤ) (M : ℕ) (top : NativeUVC3TopDilation),
        N = (M : ℤ)+k+1 ∧ (2 : ℝ)^k ≤ s ∧ 1 ≤ M ∧
        (∀ n, (packet7C3Parameters D).uvCutoff L.val N n = nativeUVC3TopCutoff T top M n) ∧
        (∀ x ∈ closedBall (0 : ℂ) (3/2 : ℝ), scalarPart (gmt20NativeUVWeight
          (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D)
          packet7Gaussian (x*g) L.val N) ≠ 0) ∧
        referenceUV_uvJointMass G Z (nativeUVC3TopSteinerInputMass T s (hT L).out hs top M 0 κ ε⁻¹) ≤
          ENNReal.ofReal C)) →
    (∀ᶠ L : Set.Ici (1 : ℝ) in atTop,
      Tendsto (fun N : ℤ => (UV L N).normalizedMarks.2.2) atTop
        (𝓝 (packet7C3UVMarkLimit (fun N : ℤ => (UV L N).normalizedMarks.2.2)))) →
    (∀ᶠ L : Set.Ici (1 : ℝ) in atTop,
      ∀ (i : Fin 2) (u : Finset (Fin (4*irDim (packet7InitialRadius D) L.val))), u.Nonempty →
        ∃ c, Tendsto (fun N : ℤ => (basis _).coord u
          (if i = 0 then (UV L N).normalizedMarks.1 else (UV L N).normalizedMarks.2.1)) atTop (𝓝 c)) →
    ∃ C' r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ H, ∀ᶠ L : Set.Ici (1 : ℝ) in atTop,
        ‖packet7C3WardTestedTerminalScalar D (g : ℂ) L.val (ω 0) (ω 1) (a 0 L) (a 1 L) H‖ ≤ C'*r^H := by
  intro s hs hL hT UV hLocal hData hMixed hSingleton
  let K := max (A*C) (B 0*B 1*C^2)
  have hK : 0 ≤ K := (mul_nonneg hA hC).trans (le_max_left _ _)
  have hq : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  refine packet8Ward_terminal_of_cutoffResponseBounds D g (ω 0) (ω 1) (a 0) (a 1) K hK hMixed hSingleton ?_ ?_ ?_
  · intro H
    filter_upwards [hLocal H, hData] with L hLocalL hDataL
    letI := hT L
    obtain ⟨hSide, hSupport, _, ⟨P, hP, hProfile⟩, hCutoff⟩ := hDataL
    filter_upwards [hCutoff] with N hN
    obtain ⟨k, M, top, rfl, hk, hM, hTop, hVac, hMass⟩ := hN
    exact (cutoff_stem_bound_of_pointShellDecay D g L.val (hL L) k hs hk hSide top M hM hTop
      ω (fun i => S i L) (fun i => a i L) hSupport hVac G Z hZ κ ε A C hA hC H hLocalL hg
      P hP hProfile hMass).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hq _))
  · intro j n
    filter_upwards [hLocal (j+1+n), hData] with L hLocalL hDataL
    letI := hT L
    obtain ⟨hSide, hSupport, hProfile, _, hCutoff⟩ := hDataL
    filter_upwards [hCutoff] with N hN
    obtain ⟨k, M, top, rfl, hk, hM, hTop, hVac, hMass⟩ := hN
    exact (cutoff_merger_bound_of_pointShellDecay D g L.val (hL L) k hs hk hSide top M hM hTop
      ω (fun i => S i L) (fun i => a i L) hSupport hVac G Z hZ κ ε B hB C hC j (some n) hLocalL hg
      hProfile hMass).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hq _)) (pow_nonneg hq _))
  · intro H
    filter_upwards [hLocal H, hData] with L hLocalL hDataL
    letI := hT L
    obtain ⟨hSide, hSupport, hProfile, _, hCutoff⟩ := hDataL
    filter_upwards [hCutoff] with N hN
    obtain ⟨k, M, top, rfl, hk, hM, hTop, hVac, hMass⟩ := hN
    have h := cutoff_merger_bound_of_pointShellDecay D g L.val (hL L) k hs hk hSide top M hM hTop
      ω (fun i => S i L) (fun i => a i L) hSupport hVac G Z hZ κ ε B hB C hC H none hLocalL hg
      hProfile hMass
    simp only [Option.getD_none, pow_zero, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hq _))

end TiltedIsing.Impl.RG.Weak51.WardMerger
