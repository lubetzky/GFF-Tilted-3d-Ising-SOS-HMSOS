-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardComplexPointShell
import Mathlib.Tactic

public section

open Filter MeasureTheory Metric
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock

variable (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ)
  (hL : 0 < L) (k : ℤ) (hs : 0 < packet7InitialRadius D / 2)
  (hk : (2 : ℝ)^k ≤ packet7InitialRadius D / 2)
  [Fact (0 < (packet7InitialRadius D / 2)*L)]
  (hside : 1 ≤ (packet7InitialRadius D / 2)*L)
  (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
  (htop : ∀ n, (packet7C3Parameters D).uvCutoff L ((M : ℤ)+k+1) n =
    nativeUVC3TopCutoff ((packet7InitialRadius D / 2)*L) top M n)
  (ω : Fin 2 → ℤˣ) (S : Fin 2 → Finset (ℤ × ℤ)) (a : Fin 2 → (ℤ × ℤ) → ℂ)
  (ha : ∀ i p, p ∉ S i → a i p = 0)
  (hVac : ∀ x ∈ closedBall (0 : ℂ) (3/2 : ℝ),
    scalarPart (gmt20NativeUVWeight (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) packet7Gaussian (x*g) L ((M : ℤ)+k+1)) ≠ 0)

include hk hside hM htop ha hVac in
/-- The point-shell estimate bounds the full finite-cutoff mixed
insertion after summing all activity orders and degrees. -/
theorem complexCutoff_stem_bound_of_pointShellDecay
    (G Z : ℝ≥0∞) (_hZ : 0 < Z) (κ ε A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (H : ℕ)
    (hLocal : ComplexWardPointShellDecay D g L κ ε H)
    (hg : ‖g / ((packet7C3Parameters D).discriminant : ℂ)‖ₑ ≤ G) :
    let s := packet7InitialRadius D / 2
    let T := s*L
    let J i := packet7C3WardSpatialProfile T (S i) (a i)
    let W := nativeUVC3TopSteinerInputMass T s (mul_pos hs hL) hs top M 0 κ ε⁻¹
    ∀ P : ℝ≥0∞, (∀ z, ‖J 1 z‖ₑ ≤ P) →
      ‖complexWardWordFactor D g L ω 0‖ₑ * ((∫⁻ z, ‖J 0 z‖ₑ) * P) ≤ ENNReal.ofReal A * Z^2 →
      referenceUV_uvJointMass G Z W ≤ ENNReal.ofReal B →
      ‖complexWardStem D g L true H 0 (packet7C3WardUVWeight D g L ((M : ℤ)+k+1)
        (ω 0) (ω 1) (a 0) (a 1)).normalizedMarks.2.2‖ ≤ A*B*q^H := by
  intro s T J W P hP hA' hMass
  have hDegree := complexPinnedWord_stem_degree_of_pointShellDecay D g L hL hs top M ω S a
    G Z P κ ε A hA hside H hLocal hg hP hA'
  have hStem := complexWardStem_enorm_le_of_pinnedDegreeBounds
    D g L hL k hs hk hside top M hM htop ω S a ha hVac
    H G Z (ENNReal.ofReal B) (ENNReal.ofReal (A * q^H)) W hMass hDegree
  have hq : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ofReal_norm]
  refine hStem.trans_eq ?_
  rw [← ENNReal.ofReal_mul (show 0 ≤ A * q^H by positivity)]
  congr 1
  ring

include hk hside hM htop ha hVac in
/-- The same point-shell estimate bounds both the delayed and immediate
finite-cutoff mergers, with their respective two-label scale factors. -/
theorem complexCutoff_merger_bound_of_pointShellDecay
    (G Z : ℝ≥0∞) (_hZ : 0 < Z) (κ ε : ℝ)
    (B : Fin 2 → ℝ) (hB : ∀ i, 0 ≤ B i) (C : ℝ) (hC : 0 ≤ C) (j : ℕ) (n : Option ℕ)
    (hLocal : ComplexWardPointShellDecay D g L κ ε (match n with | none => j | some k => j+1+k))
    (hg : ‖g / ((packet7C3Parameters D).discriminant : ℂ)‖ₑ ≤ G) :
    let s := packet7InitialRadius D / 2
    let T := s*L
    let J i := packet7C3WardSpatialProfile T (S i) (a i)
    let W := nativeUVC3TopSteinerInputMass T s (mul_pos hs hL) hs top M 0 κ ε⁻¹
    let UV := packet7C3WardUVWeight D g L ((M : ℤ)+k+1) (ω 0) (ω 1) (a 0) (a 1)
    (∀ i, ‖complexWardWordFactor D g L (fun _ : Fin 1 => ω i) 0‖ₑ * (∫⁻ z, ‖J i z‖ₑ) ≤
      ENNReal.ofReal (B i) * Z^1) →
    referenceUV_uvJointMass G Z W ≤ ENNReal.ofReal C →
    ‖complexWardMerger D g L j n UV.normalizedMarks.1 UV.normalizedMarks.2.1‖ ≤
      (B 0 * B 1 * C^2) * q^(2*j) * q^(n.getD 0) := by
  intro s T J W UV hProfile hMass
  let t := (ENNReal.ofReal (B 0) * ENNReal.ofReal (B 1)) *
    (ENNReal.ofReal q ^ (2*j) * ENNReal.ofReal q ^ n.getD 0)
  have hDegree := complexPinnedWord_pair_degree_of_pointShellDecay D g L hL hs top M ω S a
    G Z (fun i => ENNReal.ofReal (B i)) κ ε hside j n hLocal hg hProfile
  have hPair := complexWardMerger_enorm_le_of_pinnedDegreeBounds
    D g L hL k hs hk hside top M hM htop ω S a ha hVac j n G Z (ENNReal.ofReal C) t W hMass hDegree
  have hq : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hB₀ := hB 0
  have hB₁ := hB 1
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ofReal_norm]
  refine hPair.trans_eq ?_
  unfold t
  simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_pow, pow_two]
  ac_rfl

end TiltedIsing.Impl.RG.Weak51.WardMerger
