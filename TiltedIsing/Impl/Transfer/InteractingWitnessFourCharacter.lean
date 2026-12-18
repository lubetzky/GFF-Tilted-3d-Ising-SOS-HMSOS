-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCoefficientRgMatching
public import TiltedIsing.Impl.Transfer.InteractingWitnessTailCanonical

/-! # The four-character reconstruction at the RG torus carrier

`eq:four-character-canonical`, the proof of Theorem 5.39 [`thm:canonical-local-limit`], transported to the carrier
`RGTorusPerfectEdgeMatching T` and the unit-twist parametrization `K_y(e) = \omega_r y_r` of
Remark 4.5 [`rem:rg-sources`], for every RG torus whose period lattice is a physical diagonal
lattice (`rgPeriodLattice T.basis = diagonalLattice n Theta_1 Theta_2`; this covers the HMSOS family).

Source route (the proof of Theorem 5.39 [`thm:canonical-local-limit`]). By the toroidal Kasteleyn sign rule the determinant sign of a
matching depends on its mod-2 homology class `h` relative to a reference matching `M_0`
(`HoneycombTorusParitySignInput`, external input; Kenyon, Lectures on dimers, Sec. 4.2,
Lemma 5; KOS06, Sec. 3.1.2, Prop. 3.1). A parity seam character `(-1)^(tau . h)` multiplies the
contribution of `M`; Fourier inversion on `(Z/2)^2` gives four coefficients of modulus at most one.
New here (not stated in the source): the seam character is realized by an orientation twist.
The finite-quotient telescope `|Q| Delta H(t) = t_1 Delta E + t_2 Delta N`
(`matchingHeight_periodDifference_telescope`) shows that the height-period increment across a period
is a rational linear form in the orientation counts, with denominator `|Q|`; hence `(-1)^(tau . h)`
equals `prod_r y_r^(N_r(M) - N_r(M_0))` for the unit twist `y_tau` of `physicalSeamTwist`
(non-real in general, since its entries are `|Q|`-th roots of `+-1`). The coefficients of the
reconstruction are complex because they absorb the phase `prod_r y_r^(N_r(M_0))`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.RG TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers
open TiltedIsing.Impl.Grassmann
open scoped BigOperators Classical

noncomputable section

/-! ### Seam characters as orientation twists -/

theorem seamParity_exp (t : Fin 2) (z : ℤ) :
    ((((-1 : ℤ) ^ (t.val * (torusIntegerParity z).val) : ℤ)) : ℂ) =
      Complex.exp ((Real.pi : ℂ) * Complex.I * (((t.val : ℤ) * z : ℤ) : ℂ)) := by
  have h : Complex.exp ((Real.pi : ℂ) * Complex.I * (((t.val : ℤ) * z : ℤ) : ℂ)) =
      (-1 : ℂ) ^ ((t.val : ℤ) * z) := by
    rw [mul_comm, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [h]
  fin_cases t
  · simp
  · rcases Int.even_or_odd z with hz | hz
    · have : torusIntegerParity z = 0 := by simp [torusIntegerParity, hz]
      rw [this]
      simp [hz.neg_one_zpow]
    · have : torusIntegerParity z = 1 := by simp [torusIntegerParity, Int.not_even_iff_odd.mpr hz]
      rw [this]
      simp [hz.neg_one_zpow]

theorem periodHeight_telescope (n Θ₁ Θ₂ : ℕ+) (M N : TorusTiling n Θ₁ Θ₂) (p : HexCoord) :
    (torusArea n Θ₁ Θ₂ : ℤ) *
      (matchingPeriodHeight n Θ₁ Θ₂
          (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) p -
        matchingPeriodHeight n Θ₁ Θ₂
          (N.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) p) =
      (diagonalPeriods n Θ₁ Θ₂ p).1 *
          (-(lozengeCount n Θ₁ Θ₂ M 0 : ℤ) - -(lozengeCount n Θ₁ Θ₂ N 0 : ℤ)) +
        (diagonalPeriods n Θ₁ Θ₂ p).2 *
          (-(lozengeCount n Θ₁ Θ₂ M 1 : ℤ) - -(lozengeCount n Θ₁ Θ₂ N 1 : ℤ)) := by
  let t : diagonalLattice n Θ₁ Θ₂ := ⟨diagonalPeriods n Θ₁ Θ₂ p, ⟨p, rfl⟩⟩
  have ht := matchingHeight_periodDifference_telescope n Θ₁ Θ₂ M N t
  rw [torusEastCochainTotal_eq_count, torusEastCochainTotal_eq_count,
    torusNorthCochainTotal_eq_count, torusNorthCochainTotal_eq_count, diagonalTorus_card] at ht
  simpa [t, matchingPeriodHeight] using ht

def physicalSeamTwist (n Θ₁ Θ₂ : ℕ+) (τ : TorusParityClass) : Fin 3 → ℂ :=
  let Q : ℝ := (torusArea n Θ₁ Θ₂ : ℝ)
  let α : ℂ := (Real.pi : ℂ) * Complex.I *
      ((τ.1.val * (((n : ℕ) : ℝ) + (Θ₁ : ℕ)) + τ.2.val * (Θ₂ : ℕ) : ℝ) / Q : ℝ)
  let β : ℂ := (Real.pi : ℂ) * Complex.I *
      ((τ.1.val * (Θ₁ : ℕ) + τ.2.val * (((n : ℕ) : ℝ) + (Θ₂ : ℕ)) : ℝ) / Q : ℝ)
  ![1, Complex.exp (α - β), Complex.exp α]

theorem physicalSeamTwist_unit (n Θ₁ Θ₂ : ℕ+) (τ : TorusParityClass) :
    IsUnitTwist (physicalSeamTwist n Θ₁ Θ₂ τ) := by
  unfold IsUnitTwist physicalSeamTwist
  refine ⟨rfl, ?_, ?_⟩
  all_goals
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [Complex.norm_exp]
    simp

theorem seamTwist_prod (n Θ₁ Θ₂ : ℕ+) (τ : TorusParityClass) (M : TorusTiling n Θ₁ Θ₂) :
    ∏ r : Fin 3, physicalSeamTwist n Θ₁ Θ₂ τ r ^ lozengeCount n Θ₁ Θ₂ M r =
      Complex.exp (((lozengeCount n Θ₁ Θ₂ M 1 : ℕ) : ℂ) *
        ((Real.pi : ℂ) * Complex.I *
          ((τ.1.val * (((n : ℕ) : ℝ) + (Θ₁ : ℕ)) + τ.2.val * (Θ₂ : ℕ) : ℝ) /
            (torusArea n Θ₁ Θ₂ : ℝ) : ℝ) -
         (Real.pi : ℂ) * Complex.I *
          ((τ.1.val * (Θ₁ : ℕ) + τ.2.val * (((n : ℕ) : ℝ) + (Θ₂ : ℕ)) : ℝ) /
            (torusArea n Θ₁ Θ₂ : ℝ) : ℝ)) +
       ((lozengeCount n Θ₁ Θ₂ M 2 : ℕ) : ℂ) *
        ((Real.pi : ℂ) * Complex.I *
          ((τ.1.val * (((n : ℕ) : ℝ) + (Θ₁ : ℕ)) + τ.2.val * (Θ₂ : ℕ) : ℝ) /
            (torusArea n Θ₁ Θ₂ : ℝ) : ℝ))) := by
  rw [Fin.prod_univ_three]
  simp only [physicalSeamTwist, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, one_pow, one_mul]
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]

theorem seamTwist_ratio (n Θ₁ Θ₂ : ℕ+) (τ : TorusParityClass) (M₀ M : TorusTiling n Θ₁ Θ₂) :
    ∏ r : Fin 3, physicalSeamTwist n Θ₁ Θ₂ τ r ^ lozengeCount n Θ₁ Θ₂ M r =
      (∏ r : Fin 3, physicalSeamTwist n Θ₁ Θ₂ τ r ^ lozengeCount n Θ₁ Θ₂ M₀ r) *
        ((torusParityCharacter τ (torusHeightParityClass n Θ₁ Θ₂ M₀ M) : ℤ) : ℂ) := by
  have hchar : ((torusParityCharacter τ (torusHeightParityClass n Θ₁ Θ₂ M₀ M) : ℤ) : ℂ) =
      Complex.exp ((Real.pi : ℂ) * Complex.I *
        (((τ.1.val : ℤ) * (matchingPeriodHeight n Θ₁ Θ₂
          (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) (1,0) -
         matchingPeriodHeight n Θ₁ Θ₂
          (M₀.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) (1,0)) : ℤ) : ℂ) +
        (Real.pi : ℂ) * Complex.I *
        (((τ.2.val : ℤ) * (matchingPeriodHeight n Θ₁ Θ₂
          (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) (0,1) -
         matchingPeriodHeight n Θ₁ Θ₂
          (M₀.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) (0,1)) : ℤ) : ℂ)) := by
    rw [Complex.exp_add, ← seamParity_exp, ← seamParity_exp]
    simp only [torusParityCharacter, torusHeightParityClass, pow_add, Int.cast_mul, Int.cast_pow]
  rw [hchar, seamTwist_prod, seamTwist_prod, ← Complex.exp_add]
  congr 1
  have h1 := periodHeight_telescope n Θ₁ Θ₂ M M₀ (1, 0)
  have h2 := periodHeight_telescope n Θ₁ Θ₂ M M₀ (0, 1)
  simp only [diagonalPeriods_apply] at h1 h2
  have hs := lozengeCount_sum n Θ₁ Θ₂ M
  have hs₀ := lozengeCount_sum n Θ₁ Θ₂ M₀
  rw [Fin.sum_univ_three] at hs hs₀
  have hQ : (torusArea n Θ₁ Θ₂ : ℂ) ≠ 0 := by
    have : 0 < torusArea n Θ₁ Θ₂ := by unfold torusArea; positivity
    exact_mod_cast this.ne'
  have h1c := congrArg (fun z : ℤ => (z : ℂ)) h1
  have h2c := congrArg (fun z : ℤ => (z : ℂ)) h2
  have hsc : ((lozengeCount n Θ₁ Θ₂ M 0 : ℕ) : ℂ) + (lozengeCount n Θ₁ Θ₂ M 1 : ℕ) +
      (lozengeCount n Θ₁ Θ₂ M 2 : ℕ) = (torusArea n Θ₁ Θ₂ : ℕ) := by exact_mod_cast hs
  have hsc₀ : ((lozengeCount n Θ₁ Θ₂ M₀ 0 : ℕ) : ℂ) + (lozengeCount n Θ₁ Θ₂ M₀ 1 : ℕ) +
      (lozengeCount n Θ₁ Θ₂ M₀ 2 : ℕ) = (torusArea n Θ₁ Θ₂ : ℕ) := by exact_mod_cast hs₀
  push_cast at h1c h2c ⊢
  field_simp
  linear_combination
    (((τ.1.val : ℕ) : ℂ) * (((n : ℕ) : ℂ) + ((Θ₁ : ℕ) : ℂ)) + ((τ.2.val : ℕ) : ℂ) * ((Θ₂ : ℕ) : ℂ)) *
      (hsc - hsc₀) - ((τ.1.val : ℕ) : ℂ) * h1c - ((τ.2.val : ℕ) : ℂ) * h2c

/-! ### Signs, weights and the reconstruction -/

section Sign
variable {T : RGTorusShape}

private theorem rgEdgeWhite_color' (e : RGTorusEdgeOrbit T) :
    (rgTorusEdgeWhiteEndpoint e).2 = false := by
  simp [rgTorusEdgeWhiteEndpoint, quotientNeighbor, e.1.2]

private theorem rgEdge_mem_support_iff' (e : RGTorusEdgeOrbit T)
    (v : QuotientHexVertex (rgPeriodLattice T.basis)) :
    v ∈ rgTorusEdgeOrbitSupport e ↔ v = e.1.1 ∨ v = rgTorusEdgeWhiteEndpoint e := by
  simp [rgTorusEdgeOrbitSupport]

private theorem rgEdge_mate' (M : RGTorusPerfectEdgeMatching T) (e : RGTorusEdgeOrbit T)
    (he : e ∈ M.1) :
    (rgTorusPerfectMatchingToHoneycomb M).mate e.1.1 = rgTorusEdgeWhiteEndpoint e := by
  have hs := rgTorusPerfectMatchingIncidentEdge_mem M e.1.1
  have h := rgTorusPerfectMatching_incident_edge_unique M hs.1 he hs.2
    ((rgEdge_mem_support_iff' e e.1.1).mpr (Or.inl rfl))
  change quotientNeighbor _ _ (rgTorusPerfectMatchingIncidentEdge M e.1.1).2 = _
  rw [h]
  rfl

theorem rgBerezinMatchingPermutation_conj (M : RGTorusPerfectEdgeMatching T)
    (b : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    rgBerezinCoordinateIndex T (rgBerezinMatchingPermutation M b) =
      torusMatchingPerm (rgTorusPerfectMatchingToHoneycomb M) (rgBerezinCoordinateIndex T b) := by
  have hs := rgBerezinMatchingEdgeChoice_spec M b
  set e := rgBerezinMatchingEdgeChoice M b with he
  have hb : rgBerezinCoordinateIndex T b = e.1.1.1 := by
    have h := congrArg (rgBerezinCoordinateIndex T) hs.2
    simpa [rgBerezinOrbitPair, rgBerezinBlackEndpoint] using h.symm
  rw [rgBerezinMatchingPermutation_apply, rgBerezinMatchingWhiteMap, hb]
  have hq : (e.1.1.1, true) = e.1.1 := Prod.ext rfl e.1.2.symm
  have hm : torusMatchingPerm (rgTorusPerfectMatchingToHoneycomb M) e.1.1.1 =
      (rgTorusEdgeWhiteEndpoint e).1 := by
    change ((rgTorusPerfectMatchingToHoneycomb M).mate (e.1.1.1, true)).1 = _
    rw [hq, rgEdge_mate' M e hs.1]
  rw [hm]
  simp [rgBerezinOrbitPair, rgBerezinWhiteEndpoint]
  rfl

theorem rgBerezinMatchingPermutation_sign_eq (M : RGTorusPerfectEdgeMatching T) :
    (Equiv.Perm.sign (rgBerezinMatchingPermutation M) : ℤ) =
      (Equiv.Perm.sign (torusMatchingPerm (rgTorusPerfectMatchingToHoneycomb M)) : ℤ) := by
  have : rgBerezinMatchingPermutation M =
      (rgBerezinCoordinateIndex T).symm.permCongr
        (torusMatchingPerm (rgTorusPerfectMatchingToHoneycomb M)) := by
    refine Equiv.ext fun b => ?_
    apply (rgBerezinCoordinateIndex T).injective
    rw [rgBerezinMatchingPermutation_conj]
    simp [Equiv.permCongr_apply]
  rw [this, Equiv.Perm.sign_permCongr]
end Sign

theorem sign_torusMatchingPerm_cast {L L' : AddSubgroup HexCoord} (h : L = L')
    (i1 : Fintype (HexCoord ⧸ L)) (d1 : DecidableEq (HexCoord ⧸ L))
    (i2 : Fintype (HexCoord ⧸ L')) (d2 : DecidableEq (HexCoord ⧸ L'))
    (m : HoneycombTorusMatching L) :
    ((@Equiv.Perm.sign _ d2 i2 (torusMatchingPerm (cast (congrArg HoneycombTorusMatching h) m)) :
      ℤˣ) : ℤ) =
      ((@Equiv.Perm.sign _ d1 i1 (torusMatchingPerm m) : ℤˣ) : ℤ) := by
  subst h
  have e1 : i1 = i2 := Subsingleton.elim _ _
  have e2 : d1 = d2 := Subsingleton.elim _ _
  subst e1
  subst e2
  rfl

theorem rgBerezinMatchingSign_eq_physical {T : RGTorusShape} (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (P : RGTorusPerfectEdgeMatching T) :
    rgBerezinMatchingSign P =
      ((torusMatchingSign n Θ₁ Θ₂ (coefficientRgPhysicalMatchingEquiv n Θ₁ Θ₂ hL P) : ℤ) : ℂ) := by
  classical
  have h1 : rgBerezinMatchingSign P =
      (((Equiv.Perm.sign (rgBerezinMatchingPermutation P) : ℤˣ) : ℤ) : ℂ) := rfl
  rw [h1, rgBerezinMatchingPermutation_sign_eq]
  congr 1
  have h2 : coefficientRgPhysicalMatchingEquiv n Θ₁ Θ₂ hL P =
      cast (congrArg HoneycombTorusMatching hL) (rgTorusPerfectMatchingToHoneycomb P) := rfl
  rw [h2]
  unfold torusMatchingSign
  exact (sign_torusMatchingPerm_cast hL _ _ _ _ _).symm

theorem rgBerezinMatchingEdgeWeight_eq_liquid_mul {T : RGTorusShape}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (M : RGTorusPerfectEdgeMatching T) :
    rgBerezinMatchingEdgeWeight w y M =
      ((liquidEdgeWeightProduct w M : ℝ) : ℂ) *
        ∏ r : Fin 3, y r ^ rgTorusPerfectMatchingOrientationCounts M r := by
  unfold rgBerezinMatchingEdgeWeight
  simp only [rgBerezinEdgeCoefficient]
  rw [Finset.prod_mul_distrib]
  congr 1
  · unfold liquidEdgeWeightProduct
    push_cast
    refine Finset.prod_congr rfl fun e _ => ?_
    unfold rgBerezinLiquidEdgeWeight
    split_ifs <;> simp
  · refine (Finset.prod_fiberwise_of_maps_to (s := M.1) (t := (Finset.univ : Finset (Fin 3)))
      (g := fun e => e.2) (fun _ _ => Finset.mem_univ _) (fun e => y e.2)).symm.trans ?_
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [Finset.prod_congr rfl (fun e he => by
      rw [(Finset.mem_filter.mp he).2] : ∀ e ∈ M.1.filter (fun e => e.2 = r), y e.2 = y r),
      Finset.prod_const]
    rfl

theorem norm_twistProduct {y : Fin 3 → ℂ} (hy : IsUnitTwist y) (k : Fin 3 → ℕ) :
    ‖∏ r : Fin 3, y r ^ k r‖ = 1 := by
  obtain ⟨h0, h1, h2⟩ := hy
  simp [Fin.prod_univ_three, norm_pow, h0, h1, h2]

/-- The four-character reconstruction of the positive canonical sum at the RG torus `T`
(`eq:four-character-canonical`, the proof of Theorem 5.39 [`thm:canonical-local-limit`]), in the unit-twist parametrization of
Remark 4.5 [`rem:rg-sources`]: four unit twists `y_j` and complex coefficients `c_j` with
`|c_j| ≤ 1` such that, for every real observable `A` of the matching, the positive sum with the
liquid edge weights equals the combination of the four signed twisted sums. -/
def RgFourCharacterReconstruction (T : RGTorusShape) (w : LiquidHoneycombWeights) : Prop :=
  ∃ (y : Fin 4 → Fin 3 → ℂ) (c : Fin 4 → ℂ),
    (∀ j, IsUnitTwist (y j)) ∧ (∀ j, ‖c j‖ ≤ 1) ∧
    ∀ A : RGTorusPerfectEdgeMatching T → ℝ,
      ∑ P : RGTorusPerfectEdgeMatching T,
        ((liquidEdgeWeightProduct w P : ℝ) : ℂ) * (A P : ℂ) =
      ∑ j : Fin 4, c j * ∑ P : RGTorusPerfectEdgeMatching T,
        (rgBerezinMatchingSign P * rgBerezinMatchingEdgeWeight w (y j) P) * (A P : ℂ)

theorem rgFourCharacterReconstruction_of_diagonal
    (hInput : HoneycombTorusParitySignInput) {T : RGTorusShape} (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) (w : LiquidHoneycombWeights) :
    RgFourCharacterReconstruction T w := by
  classical
  by_cases hne : Nonempty (RGTorusPerfectEdgeMatching T)
  swap
  · have : IsEmpty (RGTorusPerfectEdgeMatching T) := not_nonempty_iff.mp hne
    refine ⟨fun _ => ![1, 1, 1], fun _ => 0, fun j => ?_, fun j => by simp, fun A => ?_⟩
    · unfold IsUnitTwist; simp
    · simp
  obtain ⟨P₀⟩ := hne
  let φ := coefficientRgPhysicalMatchingEquiv n Θ₁ Θ₂ hL
  let M₀ := φ P₀
  let e4 : Fin 4 ≃ TorusParityClass := (finProdFinEquiv (m := 2) (n := 2)).symm
  let Y : TorusParityClass → RGTorusPerfectEdgeMatching T → ℂ := fun τ P =>
    ∏ r : Fin 3, physicalSeamTwist n Θ₁ Θ₂ τ r ^ rgTorusPerfectMatchingOrientationCounts P r
  let coeff : TorusParityClass → ℚ := fun τ =>
    torusParitySectorFourierCoeff M₀ (torusMatchingSign n Θ₁ Θ₂) τ
  have hYnorm : ∀ τ P, ‖Y τ P‖ = 1 := fun τ P =>
    norm_twistProduct (physicalSeamTwist_unit n Θ₁ Θ₂ τ) _
  have hYne : ∀ τ P, Y τ P ≠ 0 := fun τ P h => by
    have := hYnorm τ P
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hYcount : ∀ τ P, Y τ P =
      ∏ r : Fin 3, physicalSeamTwist n Θ₁ Θ₂ τ r ^ lozengeCount n Θ₁ Θ₂ (φ P) r := by
    intro τ P
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [coefficientRgPhysicalMatching_counts n Θ₁ Θ₂ hL P r]
  have hY : ∀ τ P, Y τ P = Y τ P₀ *
      ((torusParityCharacter τ (torusHeightParityClass n Θ₁ Θ₂ M₀ (φ P)) : ℤ) : ℂ) := by
    intro τ P
    rw [hYcount, hYcount]
    exact seamTwist_ratio n Θ₁ Θ₂ τ M₀ (φ P)
  have hrule := torusParitySignRule_of_input n Θ₁ Θ₂ M₀ hInput
  have hunit := torusMatchingSign_unit n Θ₁ Θ₂
  have hkey : ∀ P, ∑ τ, ((coeff τ : ℚ) : ℂ) / Y τ P₀ * (rgBerezinMatchingSign P * Y τ P) = 1 := by
    intro P
    set cls := torusHeightParityClass n Θ₁ Θ₂ M₀ (φ P) with hcls
    have hsgn : ((torusMatchingSign n Θ₁ Θ₂ (φ P) : ℤ) : ℂ) =
        ((torusParitySectorSign M₀ (torusMatchingSign n Θ₁ Θ₂) cls : ℤ) : ℂ) := by
      rw [torusParitySectorSign_factor_of_torusParitySign n Θ₁ Θ₂ M₀ (φ P) _ hrule]
    have hinv := torusParityFourier_inversion
      (torusParitySectorSign M₀ (torusMatchingSign n Θ₁ Θ₂)) cls
    have hinvC : ∑ τ, ((coeff τ : ℚ) : ℂ) * ((torusParityCharacter τ cls : ℤ) : ℂ) =
        ((torusParitySectorSign M₀ (torusMatchingSign n Θ₁ Θ₂) cls : ℤ) : ℂ) := by
      have := congrArg (fun q : ℚ => (q : ℂ)) hinv
      simpa [coeff, torusParitySectorFourierCoeff] using this
    calc ∑ τ, ((coeff τ : ℚ) : ℂ) / Y τ P₀ * (rgBerezinMatchingSign P * Y τ P)
        = rgBerezinMatchingSign P *
            ∑ τ, ((coeff τ : ℚ) : ℂ) * ((torusParityCharacter τ cls : ℤ) : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ => ?_
          rw [hY τ P]
          field_simp [hYne τ P₀]
          rfl
      _ = 1 := by
          rw [hinvC, rgBerezinMatchingSign_eq_physical n Θ₁ Θ₂ hL P, hsgn]
          rcases torusParitySectorSign_unit n Θ₁ Θ₂ M₀ _ hunit cls with h | h <;>
            rw [h] <;> norm_num
  refine ⟨fun j => physicalSeamTwist n Θ₁ Θ₂ (e4 j),
    fun j => ((coeff (e4 j) : ℚ) : ℂ) / Y (e4 j) P₀, ?_, ?_, ?_⟩
  · intro j
    exact physicalSeamTwist_unit n Θ₁ Θ₂ (e4 j)
  · intro j
    rw [norm_div, hYnorm, div_one, Complex.norm_ratCast]
    exact_mod_cast torusParitySectorFourierCoeff_abs_le_one n Θ₁ Θ₂ M₀ _ hunit (e4 j)
  · intro A
    have hrhs : ∀ P : RGTorusPerfectEdgeMatching T,
        ∑ j : Fin 4, ((coeff (e4 j) : ℚ) : ℂ) / Y (e4 j) P₀ *
          ((rgBerezinMatchingSign P *
            rgBerezinMatchingEdgeWeight w (physicalSeamTwist n Θ₁ Θ₂ (e4 j)) P) * (A P : ℂ)) =
        ((liquidEdgeWeightProduct w P : ℝ) : ℂ) * (A P : ℂ) := by
      intro P
      have h := hkey P
      have hterm : ∀ τ, ((coeff τ : ℚ) : ℂ) / Y τ P₀ *
          ((rgBerezinMatchingSign P * rgBerezinMatchingEdgeWeight w
            (physicalSeamTwist n Θ₁ Θ₂ τ) P) * (A P : ℂ)) =
          (((coeff τ : ℚ) : ℂ) / Y τ P₀ * (rgBerezinMatchingSign P * Y τ P)) *
            (((liquidEdgeWeightProduct w P : ℝ) : ℂ) * (A P : ℂ)) := by
        intro τ
        rw [rgBerezinMatchingEdgeWeight_eq_liquid_mul]
        change _ = _ * _
        simp only [Y]
        ring
      refine (Equiv.sum_comp e4 (fun τ => ((coeff τ : ℚ) : ℂ) / Y τ P₀ *
        ((rgBerezinMatchingSign P * rgBerezinMatchingEdgeWeight w
          (physicalSeamTwist n Θ₁ Θ₂ τ) P) * (A P : ℂ)))).trans ?_
      simp only [hterm]
      rw [← Finset.sum_mul, h, one_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl fun P _ => (hrhs P).symm)

end
end TiltedIsing.Impl.Transfer
end

/-!
## `rgFourCharacterReconstruction_of_diagonal`
## (PROVEN UNDER THE HYPOTHESIS `HoneycombTorusParitySignInput`, which is `honeycombTorusParitySignInput_holds`)

Source: `eq:four-character-canonical`, the proof of Theorem 5.39 [`thm:canonical-local-limit`]; unit twists
`K_y(e) = ω_r y_r`, `y_1 = 1`, Remark 4.5 [`rem:rg-sources`].

Lean statement:

```lean
theorem rgFourCharacterReconstruction_of_diagonal
    (hInput : HoneycombTorusParitySignInput) {T : RGTorusShape} (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) (w : LiquidHoneycombWeights) :
    RgFourCharacterReconstruction T w
```

* `RgFourCharacterReconstruction T w`: there are four unit twists `y_j` (`y_j 0 = 1`, `‖y_j 1‖ = ‖y_j 2‖ = 1`)
  and complex `c_j`, `‖c_j‖ ≤ 1`, such that for EVERY real observable `A` of the perfect matchings of `T`,
  `∑_P (∏_{e ∈ P} ω_{r(e)}) A(P) = ∑_j c_j ∑_P (sgn P · ∏_{e ∈ P} ω_{r(e)} y_{j,r(e)}) A(P)`.
  The identity is pointwise in `P` (so it holds for every observable, including the pattern-weighted
  and witness-weighted ones of §5.6 [`sec:interacting-witnesses`]).
* Quantifier order: `T`, its lattice presentation `hL`, and the liquid weights `w` are fixed first; the
  twists and coefficients depend on `T` only (through `n, Θ₁, Θ₂` and a reference matching), not on `w`
  or `A`.
* Premises: `hInput` is the parity-sign input (`External/HoneycombTorusParitySign.lean`), proved as
  `honeycombTorusParitySignInput_holds`;
  `hL` is the diagonal-lattice presentation, satisfied by every torus of the HMSOS family
  (`hmsosRgShapePeriods_lattice`). NOT covered: RG tori whose lattice is not diagonal (the telescope
  `matchingHeight_periodDifference_telescope` is proved in the repository for the diagonal lattice only).
* Not in the source: the realization of the parity seam characters as orientation twists (the telescope
  argument in the module docstring); the coefficients are complex, as the source's `c_τ` absorb the common
  phase of the reference matching (the proof of Theorem 5.39 [`thm:canonical-local-limit`]).
-/
