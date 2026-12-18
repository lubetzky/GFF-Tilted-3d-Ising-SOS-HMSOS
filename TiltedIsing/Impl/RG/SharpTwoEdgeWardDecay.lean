-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SharpTwoEdgeWardModulation
public import TiltedIsing.Impl.RG.SharpTwoEdgeWardReferenceBridge
public import TiltedIsing.Impl.RG.ReferenceDensityCharacterAnalytic
import Mathlib.Tactic

/-! # `hfix`(b): the decay in the transfer `k` from the momentum modulation

`SharpTwoEdgeWardModulation` proves, for every `σ ∈ ℝ²`,
`T_r(k) = e_σ(∓k) · T_r^σ(k)` (`gmt20WardTransferCoefficient_eq_modulated`), where `T_r^σ` is
the transfer coefficient of the model whose interaction sample is `e_σ(-q) v̂(q)` and the sign is
`-` for `ω = true`, `+` for `ω = false`. For the source's Gaussian (manuscript §5.7.2 [`sec:height-covariance`],
`v̂₀(q) = e^{-|q|²/4}`) the modulated sample is again absolutely summable, so it is the readout
of a continuous torus potential, and the modulated coefficient is a pairing of the
source-order-two coefficient measure for that potential with the transfer character
(`gmt20WardModulatedTransferCoefficient_eq_torusCoefficientPairing`, through the reflected
dictionary `referenceDensitySymmetricCharacterMatch_reflect`, which needs no evenness).

Choosing `σ` among the four directions `(±c, 0), (0, ±c)` gives the factor
`e^{-c max(|k₁|,|k₂|)} ≤ e^{-c(|k₁|+|k₂|)/2}`; a bound on the modulated coefficients that is
uniform in `k` (e.g. a total-variation bound, since the character has modulus one) then yields
`GMT20WardTransferCoefficientBound` with a summable majorant
(`gmt20WardTransferCoefficientBound_of_modulatedVariationBound`).
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace TiltedIsing.Impl.RG

/-! ### The modulated transfer coefficient and the exact factorization -/

/-- The transfer source chiralities `(!ω, ω)`. -/
def gmt20WardTransferChirality (ω : Bool) (i : Fin 2) : Bool := if i = 0 then !ω else ω

/-- The transfer source momenta `(-k, k)`. -/
def gmt20WardTransferMomentum (k : ℤ × ℤ) (i : Fin 2) : ℤ × ℤ := if i = 0 then -k else k

/-- The order-`r` transfer coefficient of the model with the modulated interaction sample
`e_σ(-q) v̂(q)`; at `σ = 0` it is `gmt20WardTransferCoefficient`. -/
noncomputable def gmt20WardModulatedTransferCoefficient (P : GMT20WardTorusParameters) (L : ℝ)
    (hL : 0 < L) (N : ℕ) (k : ℤ × ℤ) (ω : Bool) (r : ℕ) (σ : ℝ × ℝ) : ℂ :=
  let lam : ℂ := ((P.wavefunction.val * Real.sqrt P.discriminant.val : ℝ) : ℂ)⁻¹
  (L : ℂ) ^ 2 * (lam ^ 2 * (lam ^ 2 * (P.wavefunction.val : ℂ) ^ 2) ^ r) *
    referenceDensityTorusPolarizedCoefficient L hL N
      (referenceDensityModulatedSample σ (gmt20WardPotentialSample P L))
      (fun j => ({⟨gmt20WardTransferChirality ω j, gmt20WardTransferMomentum k j, 1⟩} :
        ReferenceDensityTorusSource)) r

/-- The modulation prefactor at the transfer sources. -/
noncomputable def gmt20WardTransferModulationFactor (σ : ℝ × ℝ) (ω : Bool) (k : ℤ × ℤ) : ℂ :=
  ∏ j, referenceDensityModulationFactor σ (gmt20WardTransferChirality ω j)
    (gmt20WardTransferMomentum k j)

theorem gmt20WardTransferModulationFactor_norm (σ : ℝ × ℝ) (ω : Bool) (k : ℤ × ℤ) :
    ‖gmt20WardTransferModulationFactor σ ω k‖ =
      Real.exp (-(if ω then (1 : ℝ) else -1) * (σ.1 * (k.1 : ℝ) + σ.2 * (k.2 : ℝ))) := by
  unfold gmt20WardTransferModulationFactor
  rw [Fin.prod_univ_two]
  cases ω <;>
    simp [gmt20WardTransferChirality, gmt20WardTransferMomentum,
      referenceDensityModulationFactor, referenceDensityMomentumCharacter_norm]
  ring_nf

private theorem transferSources_eq (k : ℤ × ℤ) (ω : Bool) :
    (fun j : Fin 2 => ({⟨gmt20WardTransferChirality ω j, gmt20WardTransferMomentum k j, 1⟩} :
        ReferenceDensityTorusSource)) =
      fun i => if i = 0 then {⟨!ω, -k, 1⟩} else {⟨ω, k, 1⟩} := by
  funext i
  fin_cases i <;> simp [gmt20WardTransferChirality, gmt20WardTransferMomentum]

/-- **Exact factorization** (PROVED): `T_r(k) = e_σ(∓k) T_r^σ(k)` for every `σ`. -/
theorem gmt20WardTransferCoefficient_eq_modulated (P : GMT20WardTorusParameters) (L : ℝ)
    (hL : 0 < L) (N : ℕ) (k : ℤ × ℤ) (ω : Bool) (r : ℕ) (σ : ℝ × ℝ) :
    gmt20WardTransferCoefficient P L hL N k ω r =
      gmt20WardTransferModulationFactor σ ω k *
        gmt20WardModulatedTransferCoefficient P L hL N k ω r σ := by
  have hc := gmt20WardConnectedSeries_coeff P L hL N
    (fun i => if i = 0 then {⟨!ω, -k, 1⟩} else {⟨ω, k, 1⟩}) r
  dsimp only at hc
  have hmod := referenceDensityTorusPolarizedCoefficient_modulation L hL N
    (gmt20WardPotentialSample P L) (gmt20WardTransferChirality ω) (gmt20WardTransferMomentum k)
    r σ
  rw [transferSources_eq] at hmod
  unfold gmt20WardTransferCoefficient gmt20WardModulatedTransferCoefficient
    gmt20WardTransferModulationFactor
  dsimp only
  rw [hc, hmod, transferSources_eq]
  ring

/-! ### Choice of the modulation direction -/

/-- The four modulation directions `(±c, 0), (0, ±c)`. -/
def referenceDensityModulationDirections (c : ℝ) : Set (ℝ × ℝ) :=
  {(c, 0), (-c, 0), (0, c), (0, -c)}

theorem exists_modulationDirection (c : ℝ) (hc : 0 ≤ c) (τ : ℝ) (hτ : τ = 1 ∨ τ = -1)
    (a b : ℝ) : ∃ σ ∈ referenceDensityModulationDirections c,
      -τ * (σ.1 * a + σ.2 * b) ≤ -(c / 2) * (|a| + |b|) := by
  have hab : ∀ x y : ℝ, |y| ≤ |x| → -(c * |x|) ≤ -(c / 2) * (|x| + |y|) := by
    intro x y h
    nlinarith [abs_nonneg x, abs_nonneg y]
  have m1 : ((c, 0) : ℝ × ℝ) ∈ referenceDensityModulationDirections c := by
    simp [referenceDensityModulationDirections]
  have m2 : ((-c, 0) : ℝ × ℝ) ∈ referenceDensityModulationDirections c := by
    simp [referenceDensityModulationDirections]
  have m3 : ((0, c) : ℝ × ℝ) ∈ referenceDensityModulationDirections c := by
    simp [referenceDensityModulationDirections]
  have m4 : ((0, -c) : ℝ × ℝ) ∈ referenceDensityModulationDirections c := by
    simp [referenceDensityModulationDirections]
  rcases le_total |b| |a| with h | h
  · have H := hab a b h
    rcases hτ with rfl | rfl <;> rcases le_total 0 a with ha | ha
    · exact ⟨_, m1, by rw [abs_of_nonneg ha] at H ⊢; linarith⟩
    · exact ⟨_, m2, by rw [abs_of_nonpos ha] at H ⊢; linarith⟩
    · exact ⟨_, m2, by rw [abs_of_nonneg ha] at H ⊢; linarith⟩
    · exact ⟨_, m1, by rw [abs_of_nonpos ha] at H ⊢; linarith⟩
  · have H := hab b a h
    rcases hτ with rfl | rfl <;> rcases le_total 0 b with hb | hb
    · exact ⟨_, m3, by rw [abs_of_nonneg hb] at H ⊢; linarith⟩
    · exact ⟨_, m4, by rw [abs_of_nonpos hb] at H ⊢; linarith⟩
    · exact ⟨_, m4, by rw [abs_of_nonneg hb] at H ⊢; linarith⟩
    · exact ⟨_, m3, by rw [abs_of_nonpos hb] at H ⊢; linarith⟩

/-- **The decay factor** (PROVED). A bound on the modulated coefficients in the four
directions gives the exponentially decaying bound on the transfer coefficient. -/
theorem gmt20WardTransferCoefficient_norm_mul_le_of_modulated (P : GMT20WardTorusParameters)
    (L : ℝ) (hL : 0 < L) (N : ℕ) (k : ℤ × ℤ) (ω : Bool) (r : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (X B : ℝ) (hX : 0 ≤ X)
    (hB : ∀ σ ∈ referenceDensityModulationDirections c,
      ‖gmt20WardModulatedTransferCoefficient P L hL N k ω r σ‖ * X ≤ B) :
    ‖gmt20WardTransferCoefficient P L hL N k ω r‖ * X ≤
      B * Real.exp (-(c / 2) * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) := by
  obtain ⟨σ, hσ, hle⟩ := exists_modulationDirection c hc (if ω then 1 else -1)
    (by cases ω <;> simp) (k.1 : ℝ) (k.2 : ℝ)
  rw [gmt20WardTransferCoefficient_eq_modulated P L hL N k ω r σ, norm_mul,
    gmt20WardTransferModulationFactor_norm, mul_assoc, mul_comm B]
  exact mul_le_mul (Real.exp_le_exp.mpr hle) (hB σ hσ)
    (mul_nonneg (norm_nonneg _) hX) (Real.exp_pos _).le

/-- `exp(-b|n|)` is summable over `ℤ` for `b > 0`. -/
theorem summable_int_exp_neg_mul_abs {b : ℝ} (hb : 0 < b) :
    Summable fun n : ℤ => Real.exp (-b * |(n : ℝ)|) := by
  have hr : Real.exp (-b) < 1 :=
    (Real.exp_lt_exp.mpr (by linarith : -b < 0)).trans_eq Real.exp_zero
  have hgeo := summable_geometric_of_lt_one (Real.exp_pos (-b)).le hr
  have hnat : Summable fun n : ℕ => Real.exp (-b * |(n : ℝ)|) := by
    refine hgeo.congr fun n => ?_
    rw [abs_of_nonneg (Nat.cast_nonneg n), ← Real.exp_nat_mul]
    ring_nf
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa using hnat
  · simpa using hnat

/-- The decaying majorant is summable over `ℤ²`. -/
theorem summable_exp_neg_mul_abs_add {c : ℝ} (hc : 0 < c) (B : ℝ) :
    Summable fun k : ℤ × ℤ => B * Real.exp (-(c / 2) * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) := by
  have h1 := summable_int_exp_neg_mul_abs (half_pos hc)
  have h2 := h1.mul_of_nonneg h1 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  refine (h2.mul_left B).congr fun k => ?_
  rw [← Real.exp_add]
  congr 2
  ring

/-! ### The modulated coefficient as a pairing of the measure -/

theorem referenceDensityFourierTorusFunction_neg (L : ℝ) (s : ℤ × ℤ → ℂ)
    (z : ReferenceUVSquareTorus L) :
    referenceDensityFourierTorusFunction L s (-z) =
      referenceDensityFourierTorusFunction L (fun q => s (-q)) z := by
  unfold referenceDensityFourierTorusFunction
  apply congrArg (fun x : ℂ => ((L : ℂ) ^ 2)⁻¹ * x)
  calc
    _ = ∑' p : ℤ × ℤ, s (-(-p)) * referenceDensityTorusCharacter L (-(-p)) z := by
      apply tsum_congr
      intro p
      rw [neg_neg]
      simp only [referenceDensityTorusCharacter, Prod.fst_neg, Prod.snd_neg, fourier_apply,
        zsmul_neg, neg_zsmul, neg_neg]
    _ = _ := (Equiv.neg (ℤ × ℤ)).tsum_eq
      (fun p => s (-p) * referenceDensityTorusCharacter L (-p) z)

/-- The torus potential of the reflected modulation `-σ`: its reflected readout is the
modulated sample `e_σ(-q) v̂(q)` used by `gmt20WardModulatedTransferCoefficient`. -/
noncomputable def gmt20WardModulatedTorusPotential (P : GMT20WardTorusParameters) (L : ℝ)
    (σ : ℝ × ℝ) : ReferenceUVSquareTorus L → ℂ :=
  referenceDensityFourierTorusFunction L
    (referenceDensityModulatedSample (-σ) (gmt20WardPotentialSample P L))

theorem gmt20WardModulatedTorusPotential_reflectedReadout (P : GMT20WardTorusParameters)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (σ : ℝ × ℝ)
    (hs : Summable fun q =>
      ‖referenceDensityModulatedSample (-σ) (gmt20WardPotentialSample P L) q‖) :
    (fun q => ∫ z, gmt20WardModulatedTorusPotential P L σ (-z) *
        referenceDensityTorusCharacter L q z) =
      referenceDensityModulatedSample σ (gmt20WardPotentialSample P L) := by
  funext q
  unfold gmt20WardModulatedTorusPotential
  simp_rw [referenceDensityFourierTorusFunction_neg]
  have hs' : Summable fun p =>
      ‖referenceDensityModulatedSample (-σ) (gmt20WardPotentialSample P L) (-p)‖ :=
    (Equiv.neg (ℤ × ℤ)).summable_iff.mpr hs
  rw [referenceDensityFourierTorusFunction_integral_character L hL _ hs' q]
  unfold referenceDensityModulatedSample referenceDensityMomentumCharacter
  rw [gmt20WardPotentialSample_neg]
  congr 2
  simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
  push_cast
  ring

/-- **Dictionary for the modulated coefficient** (PROVED). At every cutoff split with vanishing
infrared cutoff, the modulated transfer coefficient is `2 λ² (λ²Z²)ʳ` times the character
pairing of the source-order-two coefficient measure for the (non-even) potential
`gmt20WardModulatedTorusPotential P L σ`. -/
theorem gmt20WardModulatedTransferCoefficient_eq_torusCoefficientPairing
    (P : GMT20WardTorusParameters) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (σ : ℝ × ℝ)
    (hs : Summable fun q => ‖referenceDensityModulatedSample (-σ) (gmt20WardPotentialSample P L) q‖)
    (k : ℤ × ℤ) (ω : Bool) (N : ℕ) (h : ℤ) (n : ℕ) (hupper : h + (n : ℤ) = N)
    (hIR : ∀ q, referenceDensityScaleCutoff L h q = 0) (r : ℕ) :
    let lam : ℂ := ((P.wavefunction.val * Real.sqrt P.discriminant.val : ℝ) : ℂ)⁻¹
    let ν := referenceUV_torusCoefficient (r := r) L hL (gmt20WardModulatedTorusPotential P L σ)
      (gmt20WardTransferChirality ω) (Fin.elim0 : Fin 0 → Bool × Bool) N h n (Sum.inr 0)
    let f := referenceDensityLiftedSourceCharacter L (gmt20WardTransferMomentum k)
    gmt20WardModulatedTransferCoefficient P L hL N k ω r σ =
      2 * lam ^ 2 * (lam ^ 2 * (P.wavefunction.val : ℂ) ^ 2) ^ r *
        ((∫ᵛ x, (f x).re ∂•ν) + Complex.I * ∫ᵛ x, (f x).im ∂•ν) := by
  intro lam ν f
  have : Nonempty (Fin (r + 2)) := ⟨⟨0, by omega⟩⟩
  have hmatch := referenceDensitySymmetricCharacterMatch_reflect (r := r) (m := 2) L hL N h n
    hupper hIR (gmt20WardModulatedTorusPotential P L σ)
    (referenceDensityFourierTorusFunction_continuous L _ hs) (gmt20WardTransferChirality ω)
    (gmt20WardTransferMomentum k) 0
  simp only [gmt20WardModulatedTorusPotential_reflectedReadout P L hL σ hs] at hmatch
  have hp : ∑ j, gmt20WardTransferMomentum k j = 0 := by
    simp [gmt20WardTransferMomentum, Fin.sum_univ_two]
  rw [hp, ite_eq_left (rfl : (0 : ℤ × ℤ) = 0)] at hmatch
  unfold gmt20WardModulatedTransferCoefficient
  dsimp only
  rw [hmatch]
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  simp only [Nat.factorial_two, Nat.cast_ofNat, even_two, Even.neg_pow, one_pow, mul_one]
  field_simp
  ring

/-! ### The restated premise and `hfix`(b) -/

/-- **Premise for `hfix`(b) (the `m = 2` analogue of the m ≥ 3 infrared-split bound, mixed channel, modulated
potentials; NOT proved).** At the infrared split `h = j_L - 1`, eventually in the band length
`n` (`N = h + n`), for each of the four modulation directions `σ` of size `c` and every order
`r`, the total variation of the source-order-two coefficient measure (chiralities `(!ω, ω)`,
no surviving fermions) for the potential `gmt20WardModulatedTorusPotential P L σ` satisfies
`‖ν‖ ρʳ ≤ A`. The potentials are complex and NOT even (`w(-z)` is the potential of `-σ`). -/
def ReferenceUVInfraredModulatedVariationBound (P : GMT20WardTorusParameters) (L : ℝ)
    [Fact (0 < L)] (hL : 0 < L) (ω : Bool) (c ρ A : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ σ ∈ referenceDensityModulationDirections c, ∀ r : ℕ,
    (referenceUV_torusCoefficient (r := r) L hL (gmt20WardModulatedTorusPotential P L σ)
      (gmt20WardTransferChirality ω) (Fin.elim0 : Fin 0 → Bool × Bool)
      (referenceDensityTorusIRScaleIndex L - 1 + (n : ℤ)).toNat
      (referenceDensityTorusIRScaleIndex L - 1) n (Sum.inr 0)).variation.real Set.univ *
        ρ ^ r ≤ A

/-- **`hfix`(b) from the modulated variation bound** (PROVED; conditional helper). With
`λ = (Z√Δ)⁻¹`, the premise gives `GMT20WardTransferCoefficientBound` at radius `ρ/‖λ²Z²‖`
(`= ρΔ`) with the summable majorant `‖2λ²‖·2A·e^{-c(|k₁|+|k₂|)/2}`. -/
theorem gmt20WardTransferCoefficientBound_of_modulatedVariationBound
    (P : GMT20WardTorusParameters) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (ω : Bool) (c ρ A : ℝ)
    (hc : 0 ≤ c) (hρ : 0 ≤ ρ)
    (hs : ∀ σ ∈ referenceDensityModulationDirections c,
      Summable fun q => ‖referenceDensityModulatedSample (-σ) (gmt20WardPotentialSample P L) q‖)
    (H : ReferenceUVInfraredModulatedVariationBound P L hL ω c ρ A) :
    let lam : ℂ := ((P.wavefunction.val * Real.sqrt P.discriminant.val : ℝ) : ℂ)⁻¹
    GMT20WardTransferCoefficientBound P L hL ω (ρ / ‖lam ^ 2 * (P.wavefunction.val : ℂ) ^ 2‖)
      (fun k => ‖2 * lam ^ 2‖ * (2 * A) * Real.exp (-(c / 2) * (|(k.1 : ℝ)| + |(k.2 : ℝ)|))) := by
  intro lam
  have hZ : (P.wavefunction.val : ℂ) ≠ 0 := by exact_mod_cast P.wavefunction.property.ne'
  have hlam : lam ≠ 0 := by
    refine inv_ne_zero ?_
    have : 0 < P.wavefunction.val * Real.sqrt P.discriminant.val :=
      mul_pos P.wavefunction.property (Real.sqrt_pos.mpr P.discriminant.property)
    exact_mod_cast this.ne'
  have hκ : ‖lam ^ 2 * (P.wavefunction.val : ℂ) ^ 2‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (mul_ne_zero (pow_ne_zero _ hlam) (pow_ne_zero _ hZ))
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp H
  set h := referenceDensityTorusIRScaleIndex L - 1 with hh
  refine Filter.eventually_atTop.mpr ⟨(h + (n₀ : ℤ)).toNat, fun N hN k r => ?_⟩
  have hN' : h + (n₀ : ℤ) ≤ (N : ℤ) := le_trans (Int.self_le_toNat _) (by exact_mod_cast hN)
  set n := ((N : ℤ) - h).toNat with hn
  have hnz : (n : ℤ) = (N : ℤ) - h := Int.toNat_of_nonneg (by omega)
  have hnn : n₀ ≤ n := by omega
  have hNeq : N = (h + (n : ℤ)).toNat := by omega
  have hupper : h + (n : ℤ) = (N : ℤ) := by omega
  have hR : 0 ≤ (ρ / ‖lam ^ 2 * (P.wavefunction.val : ℂ) ^ 2‖) ^ r := by positivity
  refine gmt20WardTransferCoefficient_norm_mul_le_of_modulated P L hL N k ω r c hc _ _ hR
    fun σ hσ => ?_
  have key := gmt20WardModulatedTransferCoefficient_eq_torusCoefficientPairing P L hL σ
    (hs σ hσ) k ω N h n hupper (referenceDensityScaleCutoff_at_infraredEndpoint_eq_zero L hL) r
  have hb := hn₀ n hnn σ hσ r
  rw [← hNeq] at hb
  simp only at key
  rw [key]
  set ν := referenceUV_torusCoefficient (r := r) L hL (gmt20WardModulatedTorusPotential P L σ)
    (gmt20WardTransferChirality ω) (Fin.elim0 : Fin 0 → Bool × Bool) N h n (Sum.inr 0)
  have : IsFiniteMeasure ν.variation :=
    referenceUV_torusCoefficient_finiteVariation L hL _ _ Fin.elim0 N h n (Sum.inr 0)
  set f := referenceDensityLiftedSourceCharacter L (gmt20WardTransferMomentum k)
  have hpair := referenceDensityComplexTest_norm_le_variation ν f
    fun x => (referenceDensityLiftedSourceCharacter_norm L _ x).le
  set X := (∫ᵛ x, (f x).re ∂•ν) + Complex.I * ∫ᵛ x, (f x).im ∂•ν
  calc ‖2 * lam ^ 2 * (lam ^ 2 * (P.wavefunction.val : ℂ) ^ 2) ^ r * X‖ *
        (ρ / ‖lam ^ 2 * (P.wavefunction.val : ℂ) ^ 2‖) ^ r
      = ‖2 * lam ^ 2‖ * (‖X‖ * ρ ^ r) := by
        rw [norm_mul, norm_mul, norm_pow, div_pow]
        field_simp
    _ ≤ ‖2 * lam ^ 2‖ * (2 * ν.variation.real Set.univ * ρ ^ r) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpair (by positivity))
          (norm_nonneg _)
    _ ≤ ‖2 * lam ^ 2‖ * (2 * A) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hb (by norm_num)

/-! ### Summability of the modulated Gaussian sample -/

/-- For the source's Gaussian potential the modulated sample is absolutely summable for every
`τ`. -/
theorem referenceDensityModulatedSample_summable_of_gaussian (P : GMT20WardTorusParameters)
    (hP : P.adaptedPotential = gmt20GaussianPotential) (L : ℝ) (hL : L ≠ 0) (τ : ℝ × ℝ) :
    Summable fun q => ‖referenceDensityModulatedSample τ (gmt20WardPotentialSample P L) q‖ := by
  set a : ℝ := (2 * Real.pi / L) ^ 2 / 4 with ha_def
  have ha : 0 < a := by
    have : 0 < (2 * Real.pi / L) ^ 2 := by
      have : 2 * Real.pi / L ≠ 0 := div_ne_zero (by positivity) hL
      positivity
    positivity
  have h1 := summable_int_exp_neg_mul_sq (half_pos ha)
  have h2 : Summable fun t : ℤ × ℤ =>
      Real.exp (-(a / 2) * (t.1 : ℝ) ^ 2) * Real.exp (-(a / 2) * (t.2 : ℝ) ^ 2) :=
    h1.mul_of_nonneg h1 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  have h3 := h2.mul_left (Real.exp (τ.1 ^ 2 / (2 * a)) * Real.exp (τ.2 ^ 2 / (2 * a)))
  have hquad (s x : ℝ) : -(s * x) - a * x ^ 2 ≤ s ^ 2 / (2 * a) + -(a / 2) * x ^ 2 := by
    have hsq : 0 ≤ (s + a * x) ^ 2 / (2 * a) := by positivity
    have hid : (s + a * x) ^ 2 / (2 * a) = s ^ 2 / (2 * a) + s * x + a / 2 * x ^ 2 := by
      field_simp
      ring
    linarith
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_) h3
  rw [referenceDensityModulatedSample, norm_mul, referenceDensityMomentumCharacter_norm,
    gmt20WardPotentialSample, P.adaptedPotentialFourier_of_gaussian hP, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  simp only [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have e1 := hquad τ.1 (q.1 : ℝ)
  have e2 := hquad τ.2 (q.2 : ℝ)
  simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  have hval : -((2 * Real.pi / L * (q.1 : ℝ)) ^ 2 + (2 * Real.pi / L * (q.2 : ℝ)) ^ 2) / 4 =
      -(a * (q.1 : ℝ) ^ 2) - a * (q.2 : ℝ) ^ 2 := by
    rw [ha_def]; ring
  rw [hval]
  nlinarith [e1, e2]

/-! ### The iterated mixed limit with the modulated premise -/

/-- **The iterated mixed limit with the modulated variation bound** (PROVED;
conditional helper). As `referenceTwoEdgeCutoffLimit_mixed_gaussian_of_zeroFree`, with `hBound`
replaced by `ReferenceUVInfraredModulatedVariationBound` at some `c > 0` and radius `ρ` with
`|g| < ρΔ`, for all large `L`. Remaining named inputs: `hZF`, `hMod`, `hZero`. -/
theorem referenceTwoEdgeCutoffLimit_mixed_gaussian_of_modulatedVariationBound
    (P : GMT20WardTorusParameters) (hP : P.adaptedPotential = gmt20GaussianPotential)
    (ω : Bool) (x : ℝ × ℝ) (hτ : |P.bareQuartic| < 4 * Real.pi * P.discriminant.val)
    (ε : ℝ) (hZF : GMT20WardZeroFreeRadius P ε) (hg : |P.bareQuartic| < ε)
    (hMod : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∃ c ρ A : ℝ, 0 < c ∧
      |P.bareQuartic| < ρ * P.discriminant.val ∧
        @ReferenceUVInfraredModulatedVariationBound P L ⟨hL⟩ hL ω c ρ A)
    (hZero : GMT20WardZeroTransferLimit P ω) :
    let d : ℂ := ((P.wavefunction.val ^ 2 * P.discriminant.val : ℝ) : ℂ)⁻¹ /
      ((4 * Real.pi : ℝ) : ℂ)
    let a : ℂ := ((P.bareQuartic * P.wavefunction.val ^ 2 : ℝ) : ℂ)
    ReferenceTwoEdgeCutoffLimit P false (!ω) ω
      (momentumPairing (P.momentumChart.symm (1, 0)) x,
        momentumPairing (P.momentumChart.symm (0, 1)) x)
      ((((4 * Real.pi ^ 2 : ℝ) : ℂ))⁻¹ * ∫ p, gmt20WardSymbol d a p *
        Complex.exp (Complex.I * (momentumPairing p x : ℂ))) := by
  refine referenceTwoEdgeCutoffLimit_mixed_gaussian_of_zeroFree P hP ω x hτ ε hZF hg ?_ hZero
  filter_upwards [hMod] with L hL' hL
  obtain ⟨c, ρ, A, hc, hρ, H⟩ := hL' hL
  have : Fact (0 < L) := ⟨hL⟩
  have hρ0 : 0 ≤ ρ := by
    by_contra hneg
    have : ρ * P.discriminant.val < 0 := mul_neg_of_neg_of_pos (not_le.mp hneg)
      P.discriminant.property
    linarith [abs_nonneg P.bareQuartic]
  have hB := gmt20WardTransferCoefficientBound_of_modulatedVariationBound P L hL ω c ρ A hc.le
    hρ0 (fun σ _ => referenceDensityModulatedSample_summable_of_gaussian P hP L hL.ne' (-σ)) H
  simp only at hB
  rw [gmt20WardCouplingRescale_norm, div_inv_eq_mul] at hB
  exact ⟨_, _, hρ, summable_exp_neg_mul_abs_add hc _, hB⟩

end TiltedIsing.Impl.RG

/-!
## Statements

### `gmt20WardTransferCoefficient_eq_modulated` (PROVED; exact identity, no premise)
* Source objects: the transfer `T_{L,N}(k)` of GMT20 (4.9)–(4.15) at the sources
  `ρ_{!ω}(-k), ρ_ω(k)` (`gmt20WardTransferCoefficient`, `SharpTwoEdgeWardAssembly`), its
  interaction `Σ_p L² v̂(p) ρ_true(p) ρ_false(-p)` (`referenceDensityTorusInteraction`).
* Statement: for all `P, L > 0, N, k, ω, r` and every `σ ∈ ℝ²`,
  `T_r(k) = e_σ(∓k) · T_r^σ(k)`, `e_σ(q) = exp(σ·q)`, `-` for `ω = true`, `+` for
  `ω = false`; `T_r^σ` uses the sample `e_σ(-q) v̂(q)`.
* Reason: chirality-`false` momentum is conserved by the diagonal Gaussian
  (`gaussianExpectation_pairScaling`), and the cumulant is multilinear.

### `gmt20WardTransferCoefficient_norm_mul_le_of_modulated` (PROVED; algebra)
* For `c ≥ 0`, `X ≥ 0`: if `‖T_r^σ(k)‖ X ≤ B` for the four `σ ∈ {(±c,0),(0,±c)}`, then
  `‖T_r(k)‖ X ≤ B e^{-c(|k₁|+|k₂|)/2}`. `B` may depend on everything.

### `gmt20WardModulatedTransferCoefficient_eq_torusCoefficientPairing` (PROVED; dictionary)
* Premises: `hs` (absolute summability of the modulated sample at `-σ`; discharged for the
  Gaussian by `referenceDensityModulatedSample_summable_of_gaussian`), `h + n = N`, vanishing
  infrared cutoff at `h`.
* Statement: `T_r^σ(k) = 2λ²(λ²Z²)ʳ ⟨ν, e_{(-k,k)}⟩`, `ν` the
  `referenceUV_torusCoefficient` for the potential `w_σ = gmt20WardModulatedTorusPotential P L σ`
  (the torus function with readout `e_{-σ}(-q) v̂(q)`), chiralities `(!ω, ω)`, no fermions.
  `w_σ` is complex and not even (`w_σ(-z) = w_{-σ}(z)`); the identity uses the new reflected
  dictionary `referenceDensitySymmetricCharacterMatch_reflect` (no evenness hypothesis).

### `ReferenceUVInfraredModulatedVariationBound` (NAMED PREMISE; NOT proved)
* The `m = 2`, mixed-channel analogue of the m ≥ 3 target, for the four modulated potentials:
  `∀ᶠ n, ∀ σ ∈ dirs c, ∀ r, ‖ν_{N,r}(w_σ)‖_TV ρʳ ≤ A`, at `h = j_L - 1`, `N = h + n`.
* Quantifier order: `P, L, ω, c, ρ, A` fixed first, then eventually in `n`, then `σ, r`.
* Differences from the m ≥ 3 target: source order two (it is stated for `m ≥ 3`); only the mixed channel
  `(!ω, ω)` (at source order two the same-chirality channel has total variation of order
  `L² log(L2^N)` at `r = 0`, so no uniform bound can hold there; the mixed channel vanishes at
  `r = 0`); complex, non-even potentials (`ReferenceUVTorusPotentialBounds` contains
  `even`, so the present hypothesis class does not contain `w_σ`); only the base bound, not
  the difference bound.

### `gmt20WardTransferCoefficientBound_of_modulatedVariationBound` (PROVED; conditional helper)
* Premises: `0 ≤ c`, `0 ≤ ρ`, `hs` for the four directions, `H` (the premise above).
* Conclusion: `GMT20WardTransferCoefficientBound P L hL ω (ρ/‖λ²Z²‖)
  (k ↦ ‖2λ²‖·2A·e^{-c(|k₁|+|k₂|)/2})`; the majorant is summable for `c > 0`
  (`summable_exp_neg_mul_abs_add`), and `ρ/‖λ²Z²‖ = ρΔ` (`gmt20WardCouplingRescale_norm`).

### `referenceTwoEdgeCutoffLimit_mixed_gaussian_of_modulatedVariationBound` (PROVED; helper)
* The iterated mixed limit with `hBound` replaced by: for all large `L`, some `c > 0`, `ρ` with
  `|g| < ρΔ`, `A`, and the premise above. `hs` is discharged for the Gaussian. Remaining named
  inputs: `hZF` (`GMT20WardZeroFreeRadius`), `hMod`, `hZero` (`GMT20WardZeroTransferLimit`).
* The consumer needs `ρ(L) > |g|/Δ` for every large `L`: a radius shrinking with `L` (as the
  fixed-`L` constants of O2 allow) does not suffice.
-/
