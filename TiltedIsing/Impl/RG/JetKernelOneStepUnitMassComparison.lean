-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepPhysicalComparison
import Mathlib.Tactic

/-! # The concrete pre-trimming norm compared to unit-pairing mass

 This transports the actual signed masked carrier
operator, with its normalization and branching scalar, into the
extended nonnegative primitive mass before any datum sum.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The actual normalized pre-trimming summand is bounded by its
unit-Gram signed mass, with exact engineering and factorial costs.
No finite-norm or output-summability hypothesis is needed here. -/
theorem JetKernel.oneStepMaskedContraction_pretrimNorm_le_unitMass
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ} [Nonempty (Fin r)]
    (a : GaussianOccurrenceFamily (Fin r) (q + q + (n + 2)))
    (heven : ∀ i, Even (a.words i).length)
    (mask : (i : Fin r) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin r → JetKernel p) (g : JetKernelOneStepPairingData p)
    (κ ρ s cΓ : ℝ) (ζ : ℂ)
    (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ) (hζ : ζ ≠ 0) :
    (((JetKernel.oneStepMaskedContraction g a (by omega) heven mask K).smul
      ((Nat.factorial r : ℂ)⁻¹)).normalize ζ).pretrimNorm κ ρ s ≤
    ∑' u : (Fin (n + 2) → JetLeg) × RGAnchoredPositionTuple (n + 1),
      ENNReal.ofReal ((4 / (r.factorial : ℝ) *
        (1 / Real.sqrt (2 * ‖ζ‖)) ^ (n + 2) *
          (Real.sqrt cΓ / ρ) ^ (q + q)) *
        ((s ^ 2)⁻¹ * jetPositionWeight κ s u.2.val) *
        (‖jetKernelOneStepNormalizedContraction a (jetKernelOneStepUnitPairing s cΓ g.value)
          (jetKernelOneStepMaskedInput a mask (fun i => ((K i).rescaleJets s).smul
            (((ρ ^ (a.words i).length * (Real.sqrt s) ^ (a.words i).length : ℝ)) : ℂ)))
          u.1 u.2.val‖ / ((n + 2).factorial : ℝ))) := by
  have hraw := JetKernel.oneStepMaskedContraction_normalized_pretrimNorm_le
    g a heven mask K ζ κ ρ s hs.le
  apply hraw.trans
  have hfac : ((n + 2).factorial : ENNReal)⁻¹ =
      ENNReal.ofReal (((n + 2).factorial : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity)]
    simp
  rw [hfac]
  unfold jetKernelOneStepOrderedMass
  simp_rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro u
  have hpoint := jetKernelOneStep_physical_coefficient_le a heven mask K g.value
    ρ s cΓ ζ hρ hs hcΓ hζ u.1 u.2.val
  have hweight : 0 ≤ jetPositionWeight κ s u.2.val / ((n + 2).factorial : ℝ) := by
    unfold jetPositionWeight
    positivity
  have hh := mul_le_mul_of_nonneg_right hpoint hweight
  have hh' :
      (ρ ^ (n + 2) * (s / 2) ^ ((n + 2 : ℝ) / 2 - 2) *
        ‖ζ⁻¹ ^ ((n + 2) / 2)‖ * ‖(r.factorial : ℂ)⁻¹‖) *
        (s / 2) ^ jetWordOrder u.1 *
          ‖jetKernelOneStepNormalizedContraction a g.value (jetKernelOneStepMaskedInput a mask K)
            u.1 u.2.val‖ * (jetPositionWeight κ s u.2.val / ((n + 2).factorial : ℝ)) ≤
      (4 / (r.factorial : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖)) ^ (n + 2) *
          (Real.sqrt cΓ / ρ) ^ (q + q)) *
        ((s ^ 2)⁻¹ * jetPositionWeight κ s u.2.val) *
        (‖jetKernelOneStepNormalizedContraction a (jetKernelOneStepUnitPairing s cΓ g.value)
          (jetKernelOneStepMaskedInput a mask (fun i => ((K i).rescaleJets s).smul
            (((ρ ^ (a.words i).length * (Real.sqrt s) ^ (a.words i).length : ℝ)) : ℂ)))
          u.1 u.2.val‖ / ((n + 2).factorial : ℝ)) := by
    convert hh using 1 <;> push_cast <;> ring
  apply le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hh')
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [norm_mul, norm_pow, norm_div, norm_one, Complex.norm_ofNat,
    div_pow, one_pow]
  ring

/-- The same concrete comparison at any nonconstant external degree. -/
theorem JetKernel.oneStepMaskedContraction_pretrimNorm_le_unitMass_of_nonconstant
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ} [Nonempty (Fin r)]
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (hn : 2 ≤ n)
    (heven : ∀ i, Even (a.words i).length)
    (mask : (i : Fin r) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin r → JetKernel p) (g : JetKernelOneStepPairingData p)
    (κ ρ s cΓ : ℝ) (ζ : ℂ)
    (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ) (hζ : ζ ≠ 0) :
    (((JetKernel.oneStepMaskedContraction g a (by omega) heven mask K).smul
      ((Nat.factorial r : ℂ)⁻¹)).normalize ζ).pretrimNorm κ ρ s ≤
    ∑' u : (Fin n → JetLeg) × {x : Fin n → ℤ × ℤ // x ⟨0, by omega⟩ = 0},
      ENNReal.ofReal ((4 / (r.factorial : ℝ) *
        (1 / Real.sqrt (2 * ‖ζ‖)) ^ n *
          (Real.sqrt cΓ / ρ) ^ (q + q)) *
        ((s ^ 2)⁻¹ * jetPositionWeight κ s u.2.val) *
        (‖jetKernelOneStepNormalizedContraction a (jetKernelOneStepUnitPairing s cΓ g.value)
          (jetKernelOneStepMaskedInput a mask (fun i => ((K i).rescaleJets s).smul
            (((ρ ^ (a.words i).length * (Real.sqrt s) ^ (a.words i).length : ℝ)) : ℂ)))
          u.1 u.2.val‖ / (n.factorial : ℝ))) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact JetKernel.oneStepMaskedContraction_pretrimNorm_le_unitMass
    a heven mask K g κ ρ s cΓ ζ hρ hs hcΓ hζ

end TiltedIsing.Impl.RG

/-!
## Assembly statements (this continuation)

These declarations implement on the actual occurrence and jet carriers.

### `JetKernel.oneStepMaskedContraction_pretrimNorm_le_unitMass`

```lean
theorem JetKernel.oneStepMaskedContraction_pretrimNorm_le_unitMass
 {p: Fin 2 → ℝ × ℝ} {r q n: ℕ} [Nonempty (Fin r)]
 (a: GaussianOccurrenceFamily (Fin r) (q + q + (n + 2)))
 (heven: ∀ i, Even (a.words i).length)
 (mask: (i: Fin r) → (Fin (a.words i).length → JetLeg) → Prop)
 (K: Fin r → JetKernel p) (g: JetKernelOneStepPairingData p)
 (κ ρ s cΓ : ℝ) (ζ : ℂ)
 (hρ : 0 < ρ) (hs: 0 < s) (hcΓ : 0 < cΓ) (hζ : ζ ≠ 0):
 (((JetKernel.oneStepMaskedContraction g a (by omega) heven mask K).smul
 ((Nat.factorial r: ℂ)⁻¹)).normalize ζ).pretrimNorm κ ρ s ≤
 ∑' u: (Fin (n + 2) → JetLeg) × RGAnchoredPositionTuple (n + 1),
 ENNReal.ofReal ((4 / (r.factorial: ℝ) *
 (1 / Real.sqrt (2 * ‖ζ‖)) ^ (n + 2) *
 (Real.sqrt cΓ / ρ) ^ (q + q)) *
 ((s ^ 2)⁻¹ * jetPositionWeight κ s u.2.val) *
 (‖jetKernelOneStepNormalizedContraction a (jetKernelOneStepUnitPairing s cΓ g.value)
 (jetKernelOneStepMaskedInput a mask (fun i => ((K i).rescaleJets s).smul
 (((ρ ^ (a.words i).length * (Real.sqrt s) ^ (a.words i).length: ℝ)): ℂ)))
 u.1 u.2.val‖ / ((n + 2).factorial: ℝ)))
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.

### `JetKernel.oneStepMaskedContraction_pretrimNorm_le_unitMass_of_nonconstant`

```lean
theorem JetKernel.oneStepMaskedContraction_pretrimNorm_le_unitMass_of_nonconstant
 {p: Fin 2 → ℝ × ℝ} {r q n: ℕ} [Nonempty (Fin r)]
 (a: GaussianOccurrenceFamily (Fin r) (q + q + n))
 (hn: 2 ≤ n)
 (heven: ∀ i, Even (a.words i).length)
 (mask: (i: Fin r) → (Fin (a.words i).length → JetLeg) → Prop)
 (K: Fin r → JetKernel p) (g: JetKernelOneStepPairingData p)
 (κ ρ s cΓ : ℝ) (ζ : ℂ)
 (hρ : 0 < ρ) (hs: 0 < s) (hcΓ : 0 < cΓ) (hζ : ζ ≠ 0):
 (((JetKernel.oneStepMaskedContraction g a (by omega) heven mask K).smul
 ((Nat.factorial r: ℂ)⁻¹)).normalize ζ).pretrimNorm κ ρ s ≤
 ∑' u: (Fin n → JetLeg) × {x: Fin n → ℤ × ℤ // x ⟨0, by omega⟩ = 0},
 ENNReal.ofReal ((4 / (r.factorial: ℝ) *
 (1 / Real.sqrt (2 * ‖ζ‖)) ^ n *
 (Real.sqrt cΓ / ρ) ^ (q + q)) *
 ((s ^ 2)⁻¹ * jetPositionWeight κ s u.2.val) *
 (‖jetKernelOneStepNormalizedContraction a (jetKernelOneStepUnitPairing s cΓ g.value)
 (jetKernelOneStepMaskedInput a mask (fun i => ((K i).rescaleJets s).smul
 (((ρ ^ (a.words i).length * (Real.sqrt s) ^ (a.words i).length: ℝ)): ℂ)))
 u.1 u.2.val‖ / (n.factorial: ℝ)))
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.
-/
