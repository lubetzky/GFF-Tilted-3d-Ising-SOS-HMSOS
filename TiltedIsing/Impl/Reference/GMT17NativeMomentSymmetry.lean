-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeFourierJet
public import TiltedIsing.Impl.Reference.GMT17NativeCovarianceSymmetry
public import TiltedIsing.Impl.Reference.GMT17NativeQuarticLocalization
import Mathlib.Tactic

/-! # Appendix B on the centered finite kinetic moments

The Fermi phase in the Fourier derivative restores the phase stripped
from the quadratic kernel. The two centered lifts at a half-period
boundary have equal weights under reflections and the exchange of axes. -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock

/-- Diagonal rooted coefficient in the Majorana variables of (B.6), with
the Fermi phase restored but with the signed lift still present. -/
@[expose] noncomputable def shiftedQuadraticRow (n : ℕ) (V : Alg (pairCount n))
    (γ : Fin 4) (r : Position) : ℂ :=
  positionCharacter (fermiPoint γ) r * rootedQuadratic n V γ r

theorem kineticA_shifted (n : ℕ) (V : Alg (pairCount n)) (γ : Fin 4) :
    kineticA n V γ = ∑ r ∈ relativePositions n,
      liftWeight n r * ((r.1 : ℂ) * Complex.I) * shiftedQuadraticRow n V γ r := by
  rw [kineticA_eq_moment]
  apply Finset.sum_congr rfl
  intro r _
  unfold shiftedQuadraticRow
  ring

theorem kineticB_shifted (n : ℕ) (V : Alg (pairCount n)) (γ : Fin 4) :
    kineticB n V γ = ∑ r ∈ relativePositions n,
      liftWeight n r * ((r.2 : ℂ) * Complex.I) * shiftedQuadraticRow n V γ r := by
  rw [kineticB_eq_moment]
  apply Finset.sum_congr rfl
  intro r _
  unfold shiftedQuadraticRow
  ring

private theorem mem_relativePositions (n : ℕ) (r : Position) :
    r ∈ relativePositions n ↔
      (-(n + 2 : ℤ) ≤ r.1 ∧ r.1 ≤ n + 2) ∧
      (-(n + 2 : ℤ) ≤ r.2 ∧ r.2 ≤ n + 2) := by
  unfold relativePositions
  exact Finset.mem_product.trans (and_congr Finset.mem_Icc Finset.mem_Icc)

private theorem reflectY_mem_relativePositions (n : ℕ) (r : Position) :
    reflectY r ∈ relativePositions n ↔ r ∈ relativePositions n := by
  rw [mem_relativePositions, mem_relativePositions]
  simp only [reflectY]
  omega

private theorem swap_mem_relativePositions (n : ℕ) (r : Position) :
    r.swap ∈ relativePositions n ↔ r ∈ relativePositions n := by
  rw [mem_relativePositions, mem_relativePositions]
  exact and_comm

theorem liftWeight_reflectY (n : ℕ) (r : Position) :
    liftWeight n (reflectY r) = liftWeight n r := by
  simp [reflectY, liftWeight]

theorem liftWeight_swap (n : ℕ) (r : Position) :
    liftWeight n r.swap = liftWeight n r := by
  simp [liftWeight, mul_comm]

theorem liftWeight_star (n : ℕ) (r : Position) :
    star (liftWeight n r) = liftWeight n r := by
  unfold liftWeight
  split_ifs <;> simp [star_mul]

theorem sum_relative_reflectY (n : ℕ) (f : Position → ℂ) :
    (∑ r ∈ relativePositions n, f (reflectY r)) = ∑ r ∈ relativePositions n, f r := by
  apply Finset.sum_nbij' reflectY reflectY
  · exact fun r hr => (reflectY_mem_relativePositions n r).2 hr
  · exact fun r hr => (reflectY_mem_relativePositions n r).2 hr
  · exact fun r _ => Prod.ext rfl (neg_neg r.2)
  · exact fun r _ => Prod.ext rfl (neg_neg r.2)
  · exact fun _ _ => rfl

theorem sum_relative_swap (n : ℕ) (f : Position → ℂ) :
    (∑ r ∈ relativePositions n, f r.swap) = ∑ r ∈ relativePositions n, f r := by
  apply Finset.sum_nbij' Prod.swap Prod.swap
  · exact fun r hr => (swap_mem_relativePositions n r).2 hr
  · exact fun r hr => (swap_mem_relativePositions n r).2 hr
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl

/-- The horizontal conjugate reflection (B.1) makes the first slope purely
imaginary and the second slope real for the actual centered Fourier moments. -/
theorem kinetic_moments_reality_of_reflectY (n : ℕ) (V : Alg (pairCount n))
    (γ : Fin 4)
    (h : ∀ r : Position, shiftedQuadraticRow n V γ (reflectY r) =
      star (shiftedQuadraticRow n V γ r)) :
    star (kineticA n V γ) = -kineticA n V γ ∧
      star (kineticB n V γ) = kineticB n V γ := by
  rw [kineticA_shifted, kineticB_shifted]
  constructor
  · rw [star_sum, ← Finset.sum_neg_distrib, ← sum_relative_reflectY n
      (fun r => -(liftWeight n r * ((r.1 : ℂ) * Complex.I) * shiftedQuadraticRow n V γ r))]
    apply Finset.sum_congr rfl
    intro r _
    rw [liftWeight_reflectY n r, h r]
    simp only [star_mul, liftWeight_star, star_intCast, Complex.star_def, Complex.conj_I, reflectY]
    ring
  · rw [star_sum, ← sum_relative_reflectY n
      (fun r => liftWeight n r * ((r.2 : ℂ) * Complex.I) * shiftedQuadraticRow n V γ r)]
    apply Finset.sum_congr rfl
    intro r _
    rw [liftWeight_reflectY n r, h r]
    simp only [star_mul, liftWeight_star, star_intCast, Complex.star_def, Complex.conj_I,
      reflectY, Int.cast_neg]
    ring

/-- The identical-block exchange (B.2) preserves the two centered moments. -/
theorem kinetic_moments_eq_of_interchangeBlocks (n : ℕ) (V : Alg (pairCount n))
    (γ : Fin 4)
    (h : ∀ r : Position, shiftedQuadraticRow n V (interchangeBlocks γ) r =
      shiftedQuadraticRow n V γ r) :
    kineticA n V (interchangeBlocks γ) = kineticA n V γ ∧
      kineticB n V (interchangeBlocks γ) = kineticB n V γ := by
  simp only [kineticA_shifted, kineticB_shifted, h, and_self]

/-- The chirality exchange and reflection (B.3) preserve the horizontal
moment and reverse the vertical moment. -/
theorem kinetic_moments_eq_of_interchangeChiralities_reflectY
    (n : ℕ) (V : Alg (pairCount n)) (γ : Fin 4)
    (h : ∀ r : Position, shiftedQuadraticRow n V (interchangeChiralities γ) (reflectY r) =
      shiftedQuadraticRow n V γ r) :
    kineticA n V (interchangeChiralities γ) = kineticA n V γ ∧
      kineticB n V (interchangeChiralities γ) = -kineticB n V γ := by
  rw [kineticA_shifted, kineticA_shifted, kineticB_shifted, kineticB_shifted]
  constructor
  · rw [← sum_relative_reflectY n
      (fun r => liftWeight n r * ((r.1 : ℂ) * Complex.I) *
        shiftedQuadraticRow n V (interchangeChiralities γ) r)]
    apply Finset.sum_congr rfl
    intro r _
    rw [liftWeight_reflectY n r, h r]
    rfl
  · rw [← sum_relative_reflectY n
      (fun r => liftWeight n r * ((r.2 : ℂ) * Complex.I) *
        shiftedQuadraticRow n V (interchangeChiralities γ) r), ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rw [liftWeight_reflectY n r, h r]
    simp only [reflectY, Int.cast_neg]
    ring

/-- The diagonal conjugate reflection (B.4) gives (B.8) at the first
derivative. The conjugation of the factor i in the moment supplies the minus. -/
theorem kineticA_eq_of_diagonal_star (n : ℕ) (V : Alg (pairCount n)) (γ : Fin 4)
    (h : ∀ r : Position,
      shiftedQuadraticRow n V γ r = diagonalPairFactor γ *
        star (shiftedQuadraticRow n V (interchangeDiagonal γ) r.swap)) :
    kineticA n V γ =
      -diagonalPairFactor γ * star (kineticB n V (interchangeDiagonal γ)) := by
  rw [kineticA_shifted, kineticB_shifted, star_sum, Finset.mul_sum,
    ← sum_relative_swap n (fun r =>
      -diagonalPairFactor γ *
        star (liftWeight n r * ((r.2 : ℂ) * Complex.I) *
          shiftedQuadraticRow n V (interchangeDiagonal γ) r))]
  apply Finset.sum_congr rfl
  intro r _
  simp only [h r, liftWeight_swap, star_mul, liftWeight_star, star_intCast,
    Complex.star_def, Complex.conj_I, Prod.snd_swap]
  ring

/-- Assemble (6.21) from the four Appendix B identities on the diagonal
kernel. Lean chirality `true` corresponds to the odd paper labels. -/
theorem kinetic_readout_of_momentSymmetries (n : ℕ) (V : Alg (pairCount n))
    (hY : ∀ γ r, shiftedQuadraticRow n V γ (reflectY r) =
      star (shiftedQuadraticRow n V γ r))
    (hBlocks : ∀ γ r, shiftedQuadraticRow n V (interchangeBlocks γ) r =
      shiftedQuadraticRow n V γ r)
    (hChirality : ∀ γ r,
      shiftedQuadraticRow n V (interchangeChiralities γ) (reflectY r) =
        shiftedQuadraticRow n V γ r)
    (hDiagonal : ∀ γ r, shiftedQuadraticRow n V γ r = diagonalPairFactor γ *
      star (shiftedQuadraticRow n V (interchangeDiagonal γ) r.swap)) :
    star (ratio n V) = ratio n V ∧
      ∀ γ, kineticA n V γ = Complex.I * ratio n V ∧
        kineticB n V γ = if plusChirality γ then -ratio n V else ratio n V := by
  obtain ⟨hA, hB⟩ := kinetic_moments_reality_of_reflectY n V 0 (hY 0)
  have hdiag := kineticA_eq_of_diagonal_star n V 0 (hDiagonal 0)
  change kineticA n V 0 = -Complex.I * star (kineticB n V 0) at hdiag
  rw [hB] at hdiag
  have hz : ratio n V = -kineticB n V 0 := by
    rw [ratio, hdiag]
    calc
      -Complex.I * (-Complex.I * kineticB n V 0) =
          (Complex.I * Complex.I) * kineticB n V 0 := by ring
      _ = _ := by rw [Complex.I_mul_I, neg_one_mul]
  have ha : kineticA n V 0 = Complex.I * ratio n V := by
    rw [hdiag, hz]
    ring
  have hb : kineticB n V 0 = -ratio n V := by rw [hz, neg_neg]
  have h13 := kinetic_moments_eq_of_interchangeBlocks n V 0 (hBlocks 0)
  have h12 := kinetic_moments_eq_of_interchangeChiralities_reflectY n V 0 (hChirality 0)
  have h34 := kinetic_moments_eq_of_interchangeChiralities_reflectY n V 2 (hChirality 2)
  change kineticA n V 2 = kineticA n V 0 ∧ kineticB n V 2 = kineticB n V 0 at h13
  change kineticA n V 1 = kineticA n V 0 ∧ kineticB n V 1 = -kineticB n V 0 at h12
  change kineticA n V 3 = kineticA n V 2 ∧ kineticB n V 3 = -kineticB n V 2 at h34
  have hB1 : kineticB n V 1 = ratio n V := by rw [h12.2, hb, neg_neg]
  have hB3 : kineticB n V 3 = ratio n V := by rw [h34.2, h13.2, hb, neg_neg]
  refine ⟨by rw [hz, star_neg, hB], ?_⟩
  intro γ
  fin_cases γ
  · exact ⟨ha, hb⟩
  · exact ⟨h12.1.trans ha, hB1⟩
  · exact ⟨h13.1.trans ha, h13.2.trans hb⟩
  · exact ⟨h34.1.trans (h13.1.trans ha), hB3⟩

/-- The rooted quartic readout (6.33) is real when (B.1) conjugates
each signed term to the term with reflected positions. The parities
of the lifts are already carried by `quarticPermutationTerm`. -/
theorem ell_star_of_reflected_terms (n : ℕ) (V : Alg (pairCount n))
    (h : ∀ x y z σ, star (quarticPermutationTerm n V x y z σ) =
      quarticPermutationTerm n V (reflectY x) (reflectY y) (reflectY z) σ) :
    star (ell n V) = ell n V := by
  let f (x y z : Position) := liftWeight n x * liftWeight n y * liftWeight n z *
    ∑ σ : Equiv.Perm (Fin 4), quarticPermutationTerm n V x y z σ
  have hf (x y z : Position) : star (f x y z) = f (reflectY x) (reflectY y) (reflectY z) := by
    simp only [f, star_mul, liftWeight_star, star_sum, liftWeight_reflectY, h]
    ring
  change star (∑ x ∈ relativePositions n, ∑ y ∈ relativePositions n,
      ∑ z ∈ relativePositions n, f x y z) = _
  simp only [star_sum, hf]
  have hz (x y : Position) := sum_relative_reflectY n (f x y)
  have hy (x : Position) := sum_relative_reflectY n
    (fun y => ∑ z ∈ relativePositions n, f x y z)
  simp_rw [hz, hy]
  exact sum_relative_reflectY n (fun x =>
    ∑ y ∈ relativePositions n, ∑ z ∈ relativePositions n, f x y z)

end TiltedIsing.Impl.Reference.GMT17Native
