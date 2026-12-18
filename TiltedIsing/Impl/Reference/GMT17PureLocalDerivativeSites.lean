-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalSiteScale
public import TiltedIsing.Impl.Reference.GMT17PureLocalSiteLocalQuadratic

/-!
# Derivative sites for the pure-local reference step

The zero-momentum Taylor localization (§5.4.1 [`sec:infrared-scales`], GMT20 Eq. (6.37),
arXiv:1904.07526) is represented by adjoining two black momentum probes per sampled
point and chirality. The three white labels at a given point represent the same
value field; the local vertices use only white label zero. Both colors then use
the same finite index type, as required by the site contraction algebra.

The identities here are finite-algebra helpers.
-/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference.SiteCluster
open TiltedIsing.Impl.Reference.TwoBlock

variable (c0 : ℝ)

/-- The value label and the two derivative labels at a probe site. -/
abbrev DerivativeSite (N : ℕ) := ProbeSite N × Fin 3

/-- Size of the common black and white index set. -/
noncomputable def derivativeDim (N : ℕ) := Fintype.card (DerivativeSite N)

/-- Enumeration of the derivative sites. -/
noncomputable def derivativeEquiv (N : ℕ) : DerivativeSite N ≃ Fin (derivativeDim N) :=
  Fintype.equivFin _

/-- Multipliers of the value and the two black derivative fields. -/
noncomputable def derivativeWeight (L : ℝ) (a : Fin 3) (n : ℤ × ℤ) : ℂ :=
  if a = 0 then 1 else if a = 1 then (adaptedMode L n).1 else (adaptedMode L n).2

/-- Black probe coefficients, with the indicated momentum multiplier. -/
noncomputable def derivativeBlack (L : ℝ) (N : ℕ) :
    Fin (derivativeDim N) → Fin (irDim c0 L) → ℂ :=
  fun p i => (probeBlack c0 L N (probeEquiv N ((derivativeEquiv N).symm p).1) i) *
    derivativeWeight L ((derivativeEquiv N).symm p).2 ((irEquiv c0 L).symm i).1.1

/-- White probe coefficients, with a value field at each label. -/
noncomputable def derivativeWhite (L : ℝ) (N : ℕ) :
    Fin (derivativeDim N) → Fin (irDim c0 L) → ℂ :=
  fun p => probeWhite c0 L N (probeEquiv N ((derivativeEquiv N).symm p).1)

/-- Map derivative-site polynomials to external mode polynomials. -/
noncomputable def derivativeReadout (L : ℝ) (N : ℕ) : Algebra (derivativeDim N) →ₐ[ℂ]
    Alg (irDim c0 L) :=
  phiEmbed.comp (ExteriorAlgebra.map (extSiteMap (derivativeBlack c0 L N) (derivativeWhite c0 L N)))

/-- One generator in the enlarged site algebra. -/
noncomputable def derivativeGenerator (N : ℕ) (plus : Bool) (s : ProbeSite N) (a : Fin 3) :
    Algebra (derivativeDim N) :=
  ExteriorAlgebra.ι ℂ
    (if plus then whiteVector (derivativeEquiv N (s, a)) else blackVector (derivativeEquiv N (s, a)))

/-- The black derivative generator maps to the momentum-weighted field. -/
theorem derivativeReadout_black (L : ℝ) (N : ℕ) (s : ProbeSite N) (a : Fin 3) :
    derivativeReadout c0 L N (derivativeGenerator N false s a) =
      weightedField c0 L N (derivativeWeight L a) s.2 s.1 := by
  simp only [derivativeReadout, derivativeGenerator, Bool.false_eq_true, ite_false,
    AlgHom.comp_apply, ExteriorAlgebra.map_apply_ι, phiEmbed, extSiteMap_black,
    map_sum, map_smul, phiEmbedGen_phiGen_phiIdx]
  rw [← (irEquiv c0 L).sum_comp, Fintype.sum_prod_type]
  unfold weightedField
  rw [← Finset.sum_coe_sort (irModes c0 L)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_eq_single s.2]
  · simp only [derivativeBlack, Equiv.symm_apply_apply, probeBlack, ite_true, probeCoeff,
      Bool.false_eq_true, ite_false, phiMode, dite_eq_left n.2, phi, gen]
  · intro w _ hw
    simp [derivativeBlack, probeBlack, hw]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The white derivative-site generator maps to the white value field. -/
theorem derivativeReadout_white (L : ℝ) (N : ℕ) (s : ProbeSite N) (a : Fin 3) :
    derivativeReadout c0 L N (derivativeGenerator N true s a) =
      positionField c0 L N true s.2 s.1 := by
  rw [positionField_eq_ι]
  simp only [derivativeReadout, derivativeGenerator, ite_true, AlgHom.comp_apply,
    ExteriorAlgebra.map_apply_ι, phiEmbed, extSiteMap_white, map_sum, map_smul,
    phiEmbedGen_phiGen_phiIdx]
  rw [← (irEquiv c0 L).sum_comp, Fintype.sum_prod_type, fieldVec, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, Finset.sum_eq_single s.2]
  · simp [derivativeWhite, probeWhite]
  · intro w _ hw
    simp [derivativeWhite, probeWhite, hw]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The Taylor quadratic on the enlarged site algebra. -/
noncomputable def derivativeSiteQuadratic (N : ℕ) (nu : ℤˣ → ℂ)
    (grad : ℤˣ → ℂ × ℂ) : Algebra (derivativeDim N) :=
  ∑ j : Fin N × Fin N, ∑ w : ℤˣ, derivativeGenerator N true (j, w) 0 *
    (nu w • derivativeGenerator N false (j, w) 0 +
      (grad w).1 • derivativeGenerator N false (j, w) 1 +
      (grad w).2 • derivativeGenerator N false (j, w) 2)

/-- The site quadratic gives exactly the prescribed local quadratic on mode fields. -/
theorem localQuadratic_eq_derivativeSiteQuadratic (L : ℝ) (hL : L ≠ 0) (N : ℕ)
    (hN0 : 0 < N) (hN : ∀ n ∈ irModes c0 L, 2 * |n.1| < N ∧ 2 * |n.2| < N)
    (nu : ℤˣ → ℂ) (grad : ℤˣ → ℂ × ℂ) :
    localQuadratic c0 L nu grad = ((L : ℂ) / N) ^ 2 •
      derivativeReadout c0 L N (derivativeSiteQuadratic N nu grad) := by
  rw [localQuadratic_eq_sampled c0 L hL N hN0 hN, derivativeSiteQuadratic]
  simp only [map_sum, map_mul, map_add, map_smul, derivativeReadout_white,
    derivativeReadout_black, weightedField_quadWeight]
  rfl

/-- The local quartic uses only value labels on the enlarged site algebra. -/
noncomputable def derivativeSiteQuartic (N : ℕ) : Algebra (derivativeDim N) :=
  ∑ j : Fin N × Fin N, (List.ofFn fun ℓ : Fin 4 =>
    derivativeGenerator N (legPlus ℓ) (j, legChir ℓ) 0).prod

/-- Reading the value labels in the enlarged site quartic gives the local mode quartic. -/
theorem localQuartic_eq_derivativeSiteQuartic (L : ℝ) (hL : L ≠ 0) (N : ℕ)
    (hN0 : 0 < N) (hN : ∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N) :
    localQuartic c0 L = ((L : ℂ) / N) ^ 2 •
      derivativeReadout c0 L N (derivativeSiteQuartic N) := by
  rw [localQuartic_eq_sampled c0 L hL N hN0 hN, derivativeSiteQuartic, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  simp [derivativeReadout_white, derivativeReadout_black, positionField_false_eq_weightedField,
    legPlus, legChir, mul_assoc]
  rfl

/-- The subtraction of the prescribed local jets is exact on the enlarged site algebra. -/
theorem readout_siteLocalRemainder (L : ℝ) (hL : L ≠ 0) (N : ℕ)
    (hN0 : 0 < N) (hN : ∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N)
    (r : LocalValues) (Y : Algebra (derivativeDim N)) :
    derivativeReadout c0 L N Y - localQuadratic c0 L r.nu r.grad - r.quartic • localQuartic c0 L =
      derivativeReadout c0 L N
        (Y - ((L : ℂ) / N) ^ 2 • derivativeSiteQuadratic N r.nu r.grad -
          (r.quartic * ((L : ℂ) / N) ^ 2) • derivativeSiteQuartic N) := by
  have hN' n hn := hN n hn
  rw [localQuadratic_eq_derivativeSiteQuadratic c0 L hL N hN0 (fun n hn => by
    obtain ⟨h1, h2⟩ := hN' n hn
    constructor <;> omega), localQuartic_eq_derivativeSiteQuartic c0 L hL N hN0 hN]
  simp only [map_sub, map_smul, smul_smul]

end TiltedIsing.Impl.Reference.GMT20Parameters
