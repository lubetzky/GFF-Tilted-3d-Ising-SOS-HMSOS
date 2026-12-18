-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredTorusSpatial
public import TiltedIsing.Impl.RG.InfraredTorusRemainderGram
public import TiltedIsing.Impl.RG.InfraredTorusFinalModes
import Mathlib.Tactic

/-! # Scale bounds on twisted tori

Source node Corollary 5.35 [`cor:infrared-torus`]. All kernels below are
actual absolutely convergent image sums. Reciprocal counting and the
Fourier/Gram identification are proved from the direct-period basis.
-/

public section
open Classical MeasureTheory
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- Squared Gram bound for the actual image sum. The Hilbert measure is
normalized counting measure on the actual shifted quotient spectrum. -/
@[expose] def HasInfraredTorusSquaredGramBound
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (P : InfraredTorusPeriodBasis Γ) (η : AddChar Γ ℂ) (f : ℤ × ℤ → ℂ) (cap : ℝ) : Prop :=
  let τ := infraredTorusBoundaryExtension P η
  let point := fun χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ =>
    infraredCharacterMomentum (infraredShiftedCharacter Γ τ χ)
  let v : ℝ := (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℝ)⁻¹
  ∃ A W : (ℤ × ℤ) → Lp ℂ 2 (infraredDiscreteMomentumMeasure Finset.univ point v),
    (∀ x y, (∑' γ : Γ, η γ * f (x - y + γ.val)) = ⟪A x, W y⟫_ℂ) ∧
    (∀ x, ‖A x‖ ^ 2 ≤ cap) ∧ (∀ y, ‖W y‖ ^ 2 ≤ cap)

theorem HasInfraredTorusSquaredGramBound.mono
    {Γ : AddSubgroup (ℤ × ℤ)} [Fintype ((ℤ × ℤ) ⧸ Γ)]
    {P : InfraredTorusPeriodBasis Γ} {η : AddChar Γ ℂ} {f : ℤ × ℤ → ℂ} {a b : ℝ}
    (h : HasInfraredTorusSquaredGramBound Γ P η f a) (hab : a ≤ b) :
    HasInfraredTorusSquaredGramBound Γ P η f b := by
  obtain ⟨A, W, hi, hA, hW⟩ := h
  exact ⟨A, W, hi, fun x => (hA x).trans hab, fun y => (hW y).trans hab⟩

/-- The three order-zero norms in Corollary 5.35 [`cor:infrared-torus`], with one common
constant before the torus, twist, scale and flavor data. -/
@[expose] def InfraredTorusNormEstimates (D : InfraredShellData)
    (B b cstar C : ℝ) : Prop :=
  ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (P : InfraredTorusPeriodBasis Γ) (n : ℝ), 0 < n →
    (∀ x, momentumNorm (P.linear x) ≤ B * n * momentumNorm x) →
    (∀ x, b * n * momentumNorm x ≤ momentumNorm (P.linear x)) →
    ∀ (η : AddChar Γ ℂ), (∀ γ, ‖η γ‖ = 1) →
    ∀ j flavor, cstar ≤ n * infraredScale D j → ∀ rem : Bool,
      let f := if rem then fun x => shellCovariance D j flavor x - linearShellCovariance D j flavor x
        else shellCovariance D j flavor
      (∀ q, ‖infraredTwistedPeriodization Γ η f q‖ ≤
        C * infraredScale D j ^ (if rem then 2 else 1)) ∧
      (∑ q : (ℤ × ℤ) ⧸ Γ, ‖infraredTwistedPeriodization Γ η f q‖) ≤
        C / (if rem then 1 else infraredScale D j) ∧
      HasInfraredTorusSquaredGramBound Γ P η f
        (C * infraredScale D j ^ (if rem then 2 else 1))

/-- Assemble the three explicit torus norm bounds from actual spatial
image bounds and the two actual Fourier Gram constructions. -/
theorem infraredTorus_uniform_norm_estimates
    (D : InfraredShellData) (B b cstar : ℝ) (hB : 0 ≤ B) (hb : 0 < b) (hc : 0 < cstar) :
    ∃ C : ℝ, 0 < C ∧ InfraredTorusNormEstimates D B b cstar C := by
  obtain ⟨Cs, c, hCs, hcp, hsp⟩ := infraredTorus_uniform_spatial_estimates D B b cstar hb hc 0
  obtain ⟨Cg, hCg, hg⟩ := infraredTorus_basis_shell_gram D B b cstar hB hb hc
  obtain ⟨Cr, hCr, hr⟩ := infraredTorus_basis_remainder_gram D B b cstar hB hb hc
  let C := Cs + Cg + Cr
  have hCsC : Cs ≤ C := by dsimp [C]; linarith
  have hCgC : Cg ≤ C := by dsimp [C]; linarith
  have hCrC : Cr ≤ C := by dsimp [C]; linarith
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro Γ inst P n hn hupper hlower η hη j flavor hstop rem f
  have hs : 0 < infraredScale D j := by simp [infraredScale, D.dStar.property]
  have hzero : infraredTorusPlanarPartial D j flavor 0 0 rem = f := by
    cases rem <;> funext x <;>
      simp [f, infraredTorusPlanarPartial, shellMultiPartial, shellPartialXIterate,
        shellPartialYIterate, shellCovarianceRemainderInterpolation,
        shellCovarianceInterpolation_at_lattice, linearShellCovarianceInterpolation_at_lattice]
  have hsp₀ := hsp Γ P n hn hupper hlower η hη 0 0 rfl j flavor hstop rem
  simp only [hzero, Nat.add_zero, pow_zero, mul_one] at hsp₀
  refine ⟨?_, ?_, ?_⟩
  · intro q
    have he : Real.exp (-c * Real.sqrt (infraredScale D j * infraredTorusDistance Γ q)) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcp.le) (Real.sqrt_nonneg _))
    calc
      _ ≤ Cs * infraredScale D j ^ (if rem then 2 else 1) *
        Real.exp (-c * Real.sqrt (infraredScale D j * infraredTorusDistance Γ q)) := (hsp₀.1 q).2
      _ ≤ Cs * infraredScale D j ^ (if rem then 2 else 1) :=
        mul_le_of_le_one_right (by positivity) he
      _ ≤ _ := mul_le_mul_of_nonneg_right hCsC (by positivity)
  · calc
      _ ≤ ∑ q : (ℤ × ℤ) ⧸ Γ,
        Real.exp ((c / 2) * Real.sqrt (infraredScale D j * infraredTorusDistance Γ q)) *
          ‖infraredTwistedPeriodization Γ η f q‖ := by
        apply Finset.sum_le_sum
        intro q hq
        exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))
      _ ≤ Cs / (if rem then 1 else infraredScale D j) := hsp₀.2
      _ ≤ _ := div_le_div_of_nonneg_right hCsC (by split_ifs <;> positivity)
  · cases rem
    · apply HasInfraredTorusSquaredGramBound.mono (P := P) (η := η)
        (f := shellCovariance D j flavor)
        (a := Cg * infraredScale D j) (hg Γ P n hn hupper hlower η hη j flavor hstop)
      simpa only [Bool.false_eq_true, ↓reduceIte, pow_one] using
        mul_le_mul_of_nonneg_right hCgC hs.le
    · exact HasInfraredTorusSquaredGramBound.mono (P := P) (η := η)
        (f := fun x => shellCovariance D j flavor x - linearShellCovariance D j flavor x)
        (a := Cr * infraredScale D j ^ 2) (hr Γ P n hn hupper hlower η hη j flavor hstop)
        (mul_le_mul_of_nonneg_right hCrC (sq_nonneg _))

/-- The stopping modes and their unnormalized polynomial integral,
including every zero eigenvalue (Corollary 5.35 [`cor:infrared-torus`]). -/
@[expose] def InfraredTorusFinalModeEstimates (B : ℝ) : Prop :=
  ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (P : InfraredTorusPeriodBasis Γ) (n r a : ℝ), 0 ≤ n → 0 ≤ r → n * r ≤ a →
    (∀ x, momentumNorm (P.linear x) ≤ B * n * momentumNorm x) →
    ∀ (η : Fin 2 → AddChar Γ ℂ) (S : Finset (Fin 2 × AddChar ((ℤ × ℤ) ⧸ Γ) ℂ)),
    (∀ z ∈ S, momentumNorm (infraredCharacterMomentum
      (infraredShiftedCharacter Γ (infraredTorusBoundaryExtension P (η z.1)) z.2)) ≤ r) →
    (S.card : ℝ) ≤ 2 * (B * a / Real.pi + 1) ^ 2 ∧
      ∀ μ : Fin S.card → ℂ, Grassmann.berezin S.card
        (Grassmann.bilinearExp S.card (Matrix.diagonal μ)) = ∏ i, μ i

/-- `cor:infrared-torus` (Corollary 5.35 [`cor:infrared-torus`]): all periodized derivative and
weighted estimates, the three explicit norms for both kernels, and the
bounded final unnormalized integral, for every unitary boundary character.
-/
theorem infraredTorusNode (D : InfraredShellData) (B b cstar : ℝ)
    (hB : 0 ≤ B) (hb : 0 < b) (hc : 0 < cstar) :
    (∀ m : ℕ, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      InfraredTorusSpatialEstimates D B b cstar m C c) ∧
    (∃ C : ℝ, 0 < C ∧ InfraredTorusNormEstimates D B b cstar C) ∧
    InfraredTorusFinalModeEstimates B := by
  refine ⟨infraredTorus_uniform_spatial_estimates D B b cstar hb hc,
    infraredTorus_uniform_norm_estimates D B b cstar hB hb hc, ?_⟩
  intro Γ inst P n r a hn hr hstop hupper η S hS
  exact ⟨infraredTorus_basis_final_two_flavor_modes Γ P B n r a hB hn hr hstop hupper η S hS,
    infraredTorus_final_unnormalized_integral S.card⟩

end TiltedIsing.Impl.RG
