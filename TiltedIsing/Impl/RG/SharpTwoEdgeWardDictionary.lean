-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SharpTwoEdgeWardAssembly
public import TiltedIsing.Impl.RG.ReferenceDensitySymmetricCharacterMatch
public import TiltedIsing.Impl.RG.ReferenceDensityFullBubbleBound
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! # Dictionary: Ward transfer coefficients ↔ source-order-two coefficient measures

GMT20 (4.11): the periodized interaction is determined by the sampled Fourier potential
`v̂(2πq/L)`. This file

* builds, from any absolutely summable sample `s : ℤ² → ℂ`, the continuous torus function
  `referenceDensityFourierTorusFunction L s` whose unnormalized Haar Fourier readout is `s`
  (even when `s` is even);
* applies it to the Ward potential (`gmt20WardTorusPotential`), and
* proves the exact identity (`gmt20WardTransferCoefficient_eq_torusCoefficientPairing`): the
  order-`r` Ward transfer coefficient equals `2 λ² (λ²Z²)ʳ` times the pairing of the
  coefficient measure `referenceUV_torusCoefficient` at source order two (chiralities
  `(!ω, ω)`, no surviving fermions) with the lifted source character of the transfers
  `(-k, k)`. Here `λ = 1/(Z√Δ)`, so `λ²Z² = 1/Δ`: the Ward coupling `g` is the coupling
  `g/Δ`.

The identity uses `gmt20WardConnectedSeries_coeff` (GMT20 normalization) and the source-
symmetrized character match `referenceDensitySymmetricCharacterMatch` at `m = 2`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

/-- The continuous torus function with prescribed absolutely summable Fourier samples:
`(1/L²) Σ_p s(p) e_{-p}`. -/
noncomputable def referenceDensityFourierTorusFunction (L : ℝ) (s : ℤ × ℤ → ℂ)
    (z : ReferenceUVSquareTorus L) : ℂ :=
  ((L : ℂ) ^ 2)⁻¹ * ∑' p : ℤ × ℤ, s p * referenceDensityTorusCharacter L (-p) z

private theorem torusCharacter_norm_one (L : ℝ) (p : ℤ × ℤ) (z : ReferenceUVSquareTorus L) :
    ‖referenceDensityTorusCharacter L p z‖ = 1 := by
  simp only [referenceDensityTorusCharacter, norm_mul, fourier_apply, Circle.norm_coe, mul_one]

theorem referenceDensityFourierTorusFunction_continuous (L : ℝ) (s : ℤ × ℤ → ℂ)
    (hs : Summable fun p => ‖s p‖) : Continuous (referenceDensityFourierTorusFunction L s) := by
  apply continuous_const.mul
  apply continuous_tsum (u := fun p => ‖s p‖)
  · intro p
    exact continuous_const.mul (referenceDensityTorusCharacter_continuous L (-p))
  · exact hs
  · intro p z
    simp only [norm_mul, torusCharacter_norm_one, mul_one, le_refl]

theorem referenceDensityFourierTorusFunction_even (L : ℝ) (s : ℤ × ℤ → ℂ)
    (heven : ∀ p, s (-p) = s p) (z : ReferenceUVSquareTorus L) :
    referenceDensityFourierTorusFunction L s (-z) = referenceDensityFourierTorusFunction L s z := by
  unfold referenceDensityFourierTorusFunction
  apply congrArg (fun x : ℂ => ((L : ℂ) ^ 2)⁻¹ * x)
  calc
    _ = ∑' p : ℤ × ℤ, s (-p) * referenceDensityTorusCharacter L (-(-p)) z := by
      apply tsum_congr
      intro p
      rw [heven p]
      simp only [referenceDensityTorusCharacter, Prod.fst_neg, Prod.snd_neg, fourier_apply,
        zsmul_neg, neg_zsmul]
    _ = _ := (Equiv.neg (ℤ × ℤ)).tsum_eq
      (fun p => s p * referenceDensityTorusCharacter L (-p) z)

/-- The unnormalized Haar Fourier readout of the torus function is the prescribed sample. -/
theorem referenceDensityFourierTorusFunction_integral_character (L : ℝ) [Fact (0 < L)]
    (hL : 0 < L) (s : ℤ × ℤ → ℂ) (hs : Summable fun p => ‖s p‖) (p : ℤ × ℤ) :
    (∫ z, referenceDensityFourierTorusFunction L s z * referenceDensityTorusCharacter L p z) =
      s p := by
  let G := ReferenceUVSquareTorus L
  let f (q : ℤ × ℤ) (z : G) := s q * referenceDensityTorusCharacter L (-q + p) z
  have hf (q : ℤ × ℤ) : Integrable (f q) volume := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact continuous_const.mul (referenceDensityTorusCharacter_continuous L (-q + p))
  have hnorm (q : ℤ × ℤ) (z : G) : ‖f q z‖ = ‖s q‖ := by
    simp only [f, norm_mul, torusCharacter_norm_one, mul_one]
  have hsum : Summable (fun q => ∫ z : G, ‖f q z‖) := by
    simp_rw [hnorm, integral_const, smul_eq_mul]
    exact hs.mul_left _
  have hpoint (z : G) : referenceDensityFourierTorusFunction L s z *
      referenceDensityTorusCharacter L p z = ((L : ℂ) ^ 2)⁻¹ * ∑' q, f q z := by
    unfold referenceDensityFourierTorusFunction
    rw [mul_assoc, ← tsum_mul_right]
    apply congrArg (((L : ℂ) ^ 2)⁻¹ * ·)
    apply tsum_congr
    intro q
    rw [mul_assoc, referenceDensityTorusCharacter_mul]
  rw [show (fun z : G => referenceDensityFourierTorusFunction L s z *
      referenceDensityTorusCharacter L p z) = fun z : G =>
        ((L : ℂ) ^ 2)⁻¹ * ∑' q, f q z from funext hpoint]
  rw [integral_const_mul, ← integral_tsum_of_summable_integral_norm hf hsum]
  have hc (q : ℤ × ℤ) : (∫ z : G, f q z) = if q = p then s q * (L : ℂ) ^ 2 else 0 := by
    rw [show (fun z => f q z) = fun z : G =>
      s q * referenceDensityTorusCharacter L (-q + p) z from rfl,
      integral_const_mul, referenceDensityTorusCharacter_integral]
    by_cases hq : q = p
    · simp [hq]
    · have hzero : -q + p ≠ 0 := fun h => hq (by simpa using (eq_neg_of_add_eq_zero_right h).symm)
      simp [hq, hzero]
  simp_rw [hc]
  rw [tsum_eq_single p fun q hq => ite_eq_right hq, ite_eq_left rfl]
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  field_simp

/-- The periodized Ward interaction potential on the square torus (GMT20 (4.11)). -/
noncomputable def gmt20WardTorusPotential (P : GMT20WardTorusParameters) (L : ℝ) :
    ReferenceUVSquareTorus L → ℂ :=
  referenceDensityFourierTorusFunction L (gmt20WardPotentialSample P L)

/-- The Haar Fourier readout of the periodized Ward potential is the sampled potential. -/
theorem gmt20WardTorusPotential_readout (P : GMT20WardTorusParameters) (L : ℝ) [Fact (0 < L)]
    (hL : 0 < L) (hv : Summable fun t => ‖gmt20WardPotentialSample P L t‖) :
    (fun q => ∫ z, gmt20WardTorusPotential P L z * referenceDensityTorusCharacter L q z) =
      gmt20WardPotentialSample P L :=
  funext fun q => referenceDensityFourierTorusFunction_integral_character L hL _ hv q

/-- **Dictionary.** The Ward transfer coefficient is `2 λ² (λ²Z²)ʳ` times the character
pairing of the source-order-two coefficient measure, at every cutoff split
`h + n = N` whose infrared scale cutoff vanishes. -/
theorem gmt20WardTransferCoefficient_eq_torusCoefficientPairing (P : GMT20WardTorusParameters)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hv : Summable fun t => ‖gmt20WardPotentialSample P L t‖)
    (k : ℤ × ℤ) (ω : Bool) (N : ℕ) (h : ℤ) (n : ℕ) (hupper : h + (n : ℤ) = N)
    (hIR : ∀ q, referenceDensityScaleCutoff L h q = 0) (r : ℕ) :
    let lam : ℂ := ((P.wavefunction.val * Real.sqrt P.discriminant.val : ℝ) : ℂ)⁻¹
    let χ : Fin 2 → Bool := fun i => if i = 0 then !ω else ω
    let p : Fin 2 → ℤ × ℤ := fun i => if i = 0 then -k else k
    let ν := referenceUV_torusCoefficient (r := r) L hL (gmt20WardTorusPotential P L) χ
      (Fin.elim0 : Fin 0 → Bool × Bool) N h n (Sum.inr 0)
    let f := referenceDensityLiftedSourceCharacter L p
    gmt20WardTransferCoefficient P L hL N k ω r =
      2 * lam ^ 2 * (lam ^ 2 * (P.wavefunction.val : ℂ) ^ 2) ^ r *
        ((∫ᵛ x, (f x).re ∂•ν) + Complex.I * ∫ᵛ x, (f x).im ∂•ν) := by
  intro lam χ p ν f
  have : Nonempty (Fin (r + 2)) := ⟨⟨0, by omega⟩⟩
  have hmatch := referenceDensitySymmetricCharacterMatch (r := r) (m := 2) L hL N h n hupper hIR
    (gmt20WardTorusPotential P L)
    (referenceDensityFourierTorusFunction_continuous L _ hv)
    (referenceDensityFourierTorusFunction_even L _ (gmt20WardPotentialSample_neg P L)) χ p 0
  simp only [gmt20WardTorusPotential_readout P L hL hv] at hmatch
  have hJ : (fun j : Fin 2 => ({⟨χ j, p j, 1⟩} : ReferenceDensityTorusSource)) =
      fun i => if i = 0 then {⟨!ω, -k, 1⟩} else {⟨ω, k, 1⟩} := by
    funext i
    fin_cases i <;> simp [χ, p]
  have hp : ∑ j, p j = 0 := by simp [p, Fin.sum_univ_two]
  rw [hJ, hp, ite_eq_left (rfl : (0 : ℤ × ℤ) = 0)] at hmatch
  have hc := gmt20WardConnectedSeries_coeff P L hL N
    (fun i => if i = 0 then {⟨!ω, -k, 1⟩} else {⟨ω, k, 1⟩}) r
  dsimp only at hc
  unfold gmt20WardTransferCoefficient
  dsimp only
  rw [hc, hmatch]
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  simp only [Nat.factorial_two, Nat.cast_ofNat, even_two, Even.neg_pow, one_pow, mul_one]
  field_simp
  ring

/-- The dictionary at the infrared endpoint `h = j_L - 1` used by the higher source orders. -/
theorem gmt20WardTransferCoefficient_eq_torusCoefficientPairing_infrared
    (P : GMT20WardTorusParameters) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (hv : Summable fun t => ‖gmt20WardPotentialSample P L t‖)
    (k : ℤ × ℤ) (ω : Bool) (n : ℕ)
    (hn : 0 ≤ referenceDensityTorusIRScaleIndex L - 1 + (n : ℤ)) (r : ℕ) :
    let h := referenceDensityTorusIRScaleIndex L - 1
    let N := (h + (n : ℤ)).toNat
    let lam : ℂ := ((P.wavefunction.val * Real.sqrt P.discriminant.val : ℝ) : ℂ)⁻¹
    let χ : Fin 2 → Bool := fun i => if i = 0 then !ω else ω
    let p : Fin 2 → ℤ × ℤ := fun i => if i = 0 then -k else k
    let ν := referenceUV_torusCoefficient (r := r) L hL (gmt20WardTorusPotential P L) χ
      (Fin.elim0 : Fin 0 → Bool × Bool) N h n (Sum.inr 0)
    let f := referenceDensityLiftedSourceCharacter L p
    gmt20WardTransferCoefficient P L hL N k ω r =
      2 * lam ^ 2 * (lam ^ 2 * (P.wavefunction.val : ℂ) ^ 2) ^ r *
        ((∫ᵛ x, (f x).re ∂•ν) + Complex.I * ∫ᵛ x, (f x).im ∂•ν) :=
  gmt20WardTransferCoefficient_eq_torusCoefficientPairing P L hL hv k ω _ _ n
    (Int.toNat_of_nonneg hn).symm (referenceDensityScaleCutoff_at_infraredEndpoint_eq_zero L hL) r

end TiltedIsing.Impl.RG

/-!
## Statement

### `gmt20WardTransferCoefficient_eq_torusCoefficientPairing` (PROVED; exact identity)

- For every `L > 0` with absolutely summable sampled potential (`hv`; for the source's
  Gaussian, `gmt20WardPotentialSample_summable_of_gaussian`), every transfer `k`, chirality
  `ω`, order `r`, and cutoff split `h + n = N` with vanishing infrared cutoff at `h`:
  `gmt20WardTransferCoefficient P L hL N k ω r = 2 λ² (λ²Z²)ʳ · ⟨ν_{N,r}, e_{(-k,k)}⟩`,
  `ν_{N,r} = referenceUV_torusCoefficient L hL (gmt20WardTorusPotential P L) (!ω, ω) ∅ N h n
  (inr 0)`, `e` the lifted source character (real and imaginary parts paired separately).
- `gmt20WardTorusPotential P L` is the periodized potential of GMT20 (4.11), built from its
  Fourier samples; its readout is exactly `gmt20WardPotentialSample P L`.
- Use: estimates for the source-order-two measures, paired with this character,
  become `hcoef`/`hloc` (or `hSize`/`hDiff`) for the Ward transfer coefficients, after the
  coupling rescaling `g ↦ g/Δ` and the reindexing `N = h + n`. Total-variation bounds
  uniform in `N` are NOT available at source order two (the free density cumulant has
  total variation of order `L² log(L 2^N)`), so only the tested (character) form can hold.
-/
