-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ExactSectorCanonicalProjection
public import TiltedIsing.Impl.RG.ExactSectorSignedMatchingSum
public import TiltedIsing.Impl.Lozenge.CanonicalExtension

/-! # Nonzero physical-sector coefficient and cancellation

See the proof of Proposition 4.11 [`prop:exact-sector`]. The only external input is the torus
parity-sign rule. Finiteness, nonempty physical sector, and positivity
of its zero-source partition are proved internally.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers TiltedIsing.Impl.Sos Filter Topology
noncomputable section
open scoped Classical BigOperators

/-- The finite physical sector really is nonempty, using the source's
nonintegral down-set threshold (§4.1.1 [`sec:canonical-extension`]; the proof of Proposition 4.11 [`prop:exact-sector`]). -/
theorem exactSectorPhysicalMatchings_nonempty (n Θ₁ Θ₂ : ℕ+) :
    (exactSectorPhysicalMatchings n Θ₁ Θ₂).Nonempty := by
  obtain ⟨M,hM⟩ := gammaCompatible_nonempty n Θ₁ Θ₂ (1/2) (by
    intro z hz
    have he : z*2 = (1 : ℤ) := by
      exact_mod_cast (show (z : ℝ)*2 = 1 by linarith)
    omega)
  refine ⟨M,Finset.mem_filter.mpr ⟨Fintype.complete M,?_⟩⟩
  intro p
  have hthird := congrArg (fun q : ℤ × ℤ × ℤ => q.2.2) (hM p)
  simpa [matchingPeriodHom,physicalMatchingEquiv,matchingEquiv_of_injective,physicalPeriods,
    sub_eq_add_neg,add_comm,neg_add]
    using hthird

/-- The physical-sector sum of the actual canonical weights with an
arbitrary matching observable, the proof of Proposition 4.11 [`prop:exact-sector`]. -/
def exactSectorPhysicalSourceSum (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (hR : 2 ≤ historyRadius β)
    (S : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → ℂ) : ℂ :=
  ∑ M ∈ exactSectorPhysicalMatchings n Θ₁ Θ₂,
    exactSectorCanonicalWeight K hK β hR S M

/-- The bivariate physical coefficient factors by the source's common
sign and auxiliary-weight monomial, conditional on the honeycomb-parity input. -/
theorem exactSectorCoefficient_factor_of_paritySignInput
    (hInput : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (hR : 2 ≤ historyRadius β)
    (S : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → ℂ)
    (ω : Fin 3 → ℂ)
    (M₀ : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM₀ : M₀ ∈ exactSectorPhysicalMatchings n Θ₁ Θ₂) :
    (exactSectorCanonicalPolynomial K hK β hR S ω).coeff
      (exactSectorTargetExponent n Θ₁ Θ₂) =
      ((torusMatchingSign n Θ₁ Θ₂ M₀ : ℂ) *
        torusSectorMonomial ω (physicalTorusOrientationCounts n Θ₁ Θ₂)) *
      exactSectorPhysicalSourceSum K hK β hR S := by
  rw [exactSectorCanonicalPolynomial_coeff,
    torusFixedCountCoefficient_factor_of_paritySignInput n Θ₁ Θ₂
      (physicalTorusOrientationCounts n Θ₁ Θ₂) _ ω M₀ hInput
      ((exactSector_orientationCounts n Θ₁ Θ₂ M₀).mp (Finset.mem_filter.mp hM₀).2)]
  unfold torusPositiveFixedCountSum exactSectorPhysicalSourceSum
  rw [← exactSectorPhysicalMatchings_eq_counts]

/-- The actual zero-source physical sum is positive once all canonical
matching weights are finite. It is not a nonvanishing premise. -/
theorem exactSectorPhysicalSourceSum_zero_pos_of_finite
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (hR : 2 ≤ historyRadius β)
    (hf : ∀ M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂),
      canonicalCompletion K hK β hR M ≠ ⊤) :
    0 < (exactSectorPhysicalSourceSum K hK β hR (fun _ : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) => 0)).re ∧
      exactSectorPhysicalSourceSum K hK β hR (fun _ : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) => 0) ≠ 0 := by
  have hpos (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
      0 < (canonicalCompletion K hK β hR M).toReal :=
    ENNReal.toReal_pos (canonicalCompletion_pos K hK β hR M).ne' (hf M)
  have hp : 0 < ∑ M ∈ exactSectorPhysicalMatchings n Θ₁ Θ₂,
      (canonicalCompletion K hK β hR M).toReal :=
    Finset.sum_pos (fun M _ => hpos M) (exactSectorPhysicalMatchings_nonempty n Θ₁ Θ₂)
  have hre : (exactSectorPhysicalSourceSum K hK β hR (fun _ : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) => 0)).re =
      ∑ M ∈ exactSectorPhysicalMatchings n Θ₁ Θ₂,
        (canonicalCompletion K hK β hR M).toReal := by
    simp [exactSectorPhysicalSourceSum,exactSectorCanonicalWeight]
  refine ⟨hre.symm ▸ hp,?_⟩
  intro hz
  have hh := congrArg Complex.re hz
  rw [hre] at hh
  exact (ne_of_gt hp) hh

/-- The nonzero-coefficient and ratio part of the exact-sector projection,
with the actual canonical partition weights. Only the honeycomb-parity input is conditional;
no nonempty-sector, finiteness, or denominator premise is imposed. -/
theorem exactSectorCoefficientRatio_of_paritySignInput
    (hInput : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∀ᶠ β : ℝ in atTop, ∃ hR : 2 ≤ historyRadius β,
    ∀ (n Θ₁ Θ₂ : ℕ+) (ω : Fin 3 → ℝ), (∀ r, 0 < ω r) →
    let w := fun r => (ω r : ℂ)
    let k := exactSectorTargetExponent n Θ₁ Θ₂
    (exactSectorCanonicalPolynomial K hK β hR (fun _ : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) => 0) w).coeff k ≠ 0 ∧
      ∀ S : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → ℂ,
      (exactSectorCanonicalPolynomial K hK β hR S w).coeff k /
        (exactSectorCanonicalPolynomial K hK β hR (fun _ : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) => 0) w).coeff k =
        exactSectorPhysicalSourceSum K hK β hR S /
          exactSectorPhysicalSourceSum K hK β hR (fun _ : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) => 0) := by
  filter_upwards [canonicalCompletion_eventually_finite_positive K hK] with β hβ
  obtain ⟨hR,hfinite⟩ := hβ
  refine ⟨hR,?_⟩
  intro n Θ₁ Θ₂ ω hω
  dsimp only
  obtain ⟨M₀,hM₀⟩ := exactSectorPhysicalMatchings_nonempty n Θ₁ Θ₂
  have hmono : torusSectorMonomial (fun r => (ω r : ℂ))
      (physicalTorusOrientationCounts n Θ₁ Θ₂) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro r _
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hω r).ne')
  have hsign : (torusMatchingSign n Θ₁ Θ₂ M₀ : ℂ) ≠ 0 := by
    rcases torusMatchingSign_unit n Θ₁ Θ₂ M₀ with hs | hs <;> rw [hs] <;> norm_num
  have hpref := mul_ne_zero hsign hmono
  have hden := (exactSectorPhysicalSourceSum_zero_pos_of_finite K hK β hR
    (fun M => (hfinite n Θ₁ Θ₂ M).1)).2
  have factor (S : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → ℂ) :=
    exactSectorCoefficient_factor_of_paritySignInput hInput K hK β hR S
    (ω := fun r => (ω r : ℂ)) (M₀ := M₀) (hM₀ := hM₀)
  rw [factor (fun _ : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) => 0)]
  refine ⟨mul_ne_zero hpref hden,?_⟩
  intro S
  rw [factor S]
  exact mul_div_mul_left _ _ hpref

end
end TiltedIsing.Impl.RG
