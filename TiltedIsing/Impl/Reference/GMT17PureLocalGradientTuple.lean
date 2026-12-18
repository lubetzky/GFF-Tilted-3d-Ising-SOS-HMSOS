-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase
import Mathlib.Tactic

/-!
# The first centered difference of the two-point readout on one tuple

For one tuple `τ` of sample points, the signed combination of the four two-point coordinates
`T_n = {φ^-_{n,w}, φ^+_{n,w}}`, `n ∈ {(0,0), (-1,0), (0,-1), (-1,-1)}`, with the signs of the first
centered difference of `finiteLocalValues` (`+, -, +, -`), is bounded by `4π L⁻⁵ Δ₁(τ)` times the
`ℓ¹` norm of the formal cumulant, where `Δ₁(τ) = Σ_{i,i'} cd_L((x_{τ i'} - x_{τ i})₁)` (circle
distances of the first coordinates). This is the gradient (first-moment) part of the rooted tree
bound, GMT17 §6.1 (A. Giuliani, V. Mastropietro, F. L. Toninelli, arXiv:1406.7710).

## Statement

* `legExternal_apply_legIndex` (PROVEN): the leg coefficients on the external generators.
* `norm_gradPhase_le` (PROVEN): `‖Σ_n s(n) e^{i q_n·d}‖ ≤ 4π cd_L(d₁)/L`.
* `norm_gradCombination_ι_mul_ι_le` (PROVEN): on a two-leg word the centered difference is at most
  `8π L⁻⁵ cd_L((x_{j₁} - x_{j₀})₁)`; `norm_gradCombination_map_monomial_le`: every formal monomial
  (degree `≠ 2` gives `0`).
* `norm_gradCombination_tuple_le` (PROVEN, `L > 0`, `N > 0`, the four minimal modes infrared): the
  per-tuple bound `‖Λ κ(τ)‖ ≤ 8π L⁻⁵ Δ₁(τ) Σ_S ‖coord_S formalCumulant‖`.
* `circDist_root_le`, `firstTreeWickGraph_dist_le`, `tupleSpread_le_tree` (PROVEN): for every
  labelled spanning tree, `Δ₁(τ) ≤ 2r(r+1)² Σ_lines cd_L(line₁)`.
* Not yet: the second centered difference (`grad.2`), and the sum over tuples (weighted grid decay,
  general-kernel tree sum).
-/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

namespace GMT20Parameters

variable (P : GMT20Parameters) (c0 : ℝ)

theorem legIndex_val {L : ℝ} (p : Bool) (w : ℤˣ) (n : {n // n ∈ irModes c0 L}) :
    (legIndex c0 p w n).val = 2 * (irEquiv c0 L (n, w)).val + (if p then 1 else 0) := rfl

/-- **The leg coefficients** (PROVEN). -/
theorem legExternal_apply_legIndex {L : ℝ} (N : ℕ) (ℓ : Fin 4) (j : Fin N × Fin N) (p : Bool)
    (w : ℤˣ) (n : {n // n ∈ irModes c0 L}) :
    legExternal c0 L N ℓ j (legIndex c0 p w n) =
      if legPlus ℓ = p ∧ legChir ℓ = w then probeCoeff L N p n.1 j else 0 := by
  classical
  simp only [legExternal, fieldVec, map_sum, map_smul, TwoBlock.phiGen_single, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, phiPart_phiIdx_apply, mul_ite, mul_one, mul_zero]
  have key : ∀ n' : {n // n ∈ irModes c0 L}, ((legIndex c0 p w n).val =
      (TwoBlock.phiIdx (irEquiv c0 L (n', legChir ℓ)) (legPlus ℓ)).val) ↔
        (n' = n ∧ legChir ℓ = w ∧ legPlus ℓ = p) := by
    intro n'
    rw [legIndex_val]
    simp only [TwoBlock.phiIdx]
    constructor
    · intro h
      have hpv : legPlus ℓ = p ∧
          (irEquiv c0 L (n, w)).val = (irEquiv c0 L (n', legChir ℓ)).val := by
        cases p <;> cases hpp : legPlus ℓ <;>
          simp only [hpp, Bool.false_eq_true, ↓reduceIte] at h <;>
          first | exact ⟨rfl, by omega⟩ | exact absurd h (by omega)
      obtain ⟨hp, hv⟩ := hpv
      have he := (irEquiv c0 L).injective (Fin.ext hv)
      simp only [Prod.mk.injEq] at he
      exact ⟨he.1.symm, he.2.symm, hp⟩
    · rintro ⟨rfl, hw, hp⟩
      rw [hw, hp]
  by_cases h : legPlus ℓ = p ∧ legChir ℓ = w
  · rw [ite_eq_left h, Finset.sum_eq_single n]
    · rw [ite_eq_left ((key n).mpr ⟨rfl, h.2, h.1⟩), h.1]
    · intro b _ hb
      exact ite_eq_right fun hk => hb ((key b).mp hk).1
    · simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun b _ => ite_eq_right fun hk => ?_
    obtain ⟨-, hw, hp⟩ := (key b).mp hk
    exact h ⟨hp, hw⟩

/-! ### The signed phase sum -/

theorem norm_exp_sub_exp_neg (a : ℝ) :
    ‖Complex.exp (Complex.I * a) - Complex.exp (-(Complex.I * a))‖ = 2 * |Real.sin a| := by
  have h : Complex.exp (Complex.I * a) - Complex.exp (-(Complex.I * a)) =
      2 * Complex.I * (Real.sin a : ℂ) := by
    rw [show -(Complex.I * a) = ((-a : ℝ) : ℂ) * Complex.I by push_cast; ring,
      mul_comm Complex.I, Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [h, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
  norm_num

theorem norm_exp_add_exp_neg_le (b : ℝ) :
    ‖Complex.exp (Complex.I * b) + Complex.exp (-(Complex.I * b))‖ ≤ 2 := by
  refine (norm_add_le _ _).trans ?_
  rw [show -(Complex.I * b) = ((-b : ℝ) : ℂ) * Complex.I by push_cast; ring,
    mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
  norm_num

/-- **The signed phase sum of the first centered difference** (PROVEN). -/
theorem norm_gradPhase_le {L : ℝ} (hL : 0 < L) (d : ℝ × ℝ) :
    ‖Complex.exp (Complex.I * (momentumPairing (adaptedMode L (0, 0)) d : ℂ)) -
        Complex.exp (Complex.I * (momentumPairing (adaptedMode L (-1, 0)) d : ℂ)) +
        Complex.exp (Complex.I * (momentumPairing (adaptedMode L (0, -1)) d : ℂ)) -
        Complex.exp (Complex.I * (momentumPairing (adaptedMode L (-1, -1)) d : ℂ))‖ ≤
      4 * Real.pi * circDist L d.1 / L := by
  set a := Real.pi * d.1 / L
  set b := Real.pi * d.2 / L
  have hm : ∀ s1 s2 : ℤ, momentumPairing (adaptedMode L (s1, s2)) d =
      (2 * s1 + 1) * a + (2 * s2 + 1) * b := by
    intro s1 s2
    simp only [momentumPairing, adaptedMode, a, b]
    field_simp
  have hfac : Complex.exp (Complex.I * (momentumPairing (adaptedMode L (0, 0)) d : ℂ)) -
        Complex.exp (Complex.I * (momentumPairing (adaptedMode L (-1, 0)) d : ℂ)) +
        Complex.exp (Complex.I * (momentumPairing (adaptedMode L (0, -1)) d : ℂ)) -
        Complex.exp (Complex.I * (momentumPairing (adaptedMode L (-1, -1)) d : ℂ)) =
      (Complex.exp (Complex.I * a) - Complex.exp (-(Complex.I * a))) *
        (Complex.exp (Complex.I * b) + Complex.exp (-(Complex.I * b))) := by
    rw [hm, hm, hm, hm]
    push_cast
    simp only [mul_add, add_mul, sub_mul, ← Complex.exp_add]
    ring_nf
  rw [hfac, norm_mul, norm_exp_sub_exp_neg]
  calc 2 * |Real.sin a| * ‖Complex.exp (Complex.I * b) + Complex.exp (-(Complex.I * b))‖
      ≤ 2 * |Real.sin a| * 2 :=
        mul_le_mul_of_nonneg_left (norm_exp_add_exp_neg_le b) (by positivity)
    _ ≤ 2 * (Real.pi * circDist L d.1 / L) * 2 := by
        gcongr
        exact abs_sin_le_circDist hL d.1
    _ = 4 * Real.pi * circDist L d.1 / L := by ring

end GMT20Parameters

end TiltedIsing.Impl.Reference

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

namespace GMT20Parameters

variable (P : GMT20Parameters) (c0 : ℝ)

/-- The two-point external coordinate `{φ^-_{n,w}, φ^+_{n,w}}`. -/
noncomputable def legPair {L : ℝ} (w : ℤˣ) (n : {n // n ∈ irModes c0 L}) :
    Finset (Fin (2 * irDim c0 L)) :=
  {legIndex c0 false w n, legIndex c0 true w n}

theorem legIndex_false_lt_true {L : ℝ} (w : ℤˣ) (n : {n // n ∈ irModes c0 L}) :
    legIndex c0 false w n < legIndex c0 true w n := by
  rw [Fin.lt_def, legIndex_val, legIndex_val]; simp

/-- The first centered difference of the four two-point coordinates. -/
noncomputable def gradCombination {L : ℝ} (w : ℤˣ)
    (h00 : ((0 : ℤ), (0 : ℤ)) ∈ irModes c0 L) (h10 : ((-1 : ℤ), (0 : ℤ)) ∈ irModes c0 L)
    (h01 : ((0 : ℤ), (-1 : ℤ)) ∈ irModes c0 L) (h11 : ((-1 : ℤ), (-1 : ℤ)) ∈ irModes c0 L) :
    Grassmann.Algebra (irDim c0 L) →ₗ[ℂ] ℂ :=
  (monomialBasis _).coord (legPair c0 w ⟨_, h00⟩) - (monomialBasis _).coord (legPair c0 w ⟨_, h10⟩) +
    (monomialBasis _).coord (legPair c0 w ⟨_, h01⟩) - (monomialBasis _).coord (legPair c0 w ⟨_, h11⟩)

/-- The leg pair product: sign and chirality indicators times `L⁻⁴ e^{i q·(x_{j₁} - x_{j₀})}`. -/
theorem legExternal_pair_mul {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : 0 < N) (ℓ₀ ℓ₁ : Fin 4)
    (j₀ j₁ : Fin N × Fin N) (w : ℤˣ) (n : {n // n ∈ irModes c0 L}) :
    legExternal c0 L N ℓ₀ j₀ (legIndex c0 false w n) * legExternal c0 L N ℓ₁ j₁ (legIndex c0 true w n) =
      (if (legPlus ℓ₀ = false ∧ legChir ℓ₀ = w) ∧ (legPlus ℓ₁ = true ∧ legChir ℓ₁ = w)
        then ((L : ℂ) ^ 4)⁻¹ else 0) *
        Complex.exp (Complex.I * (momentumPairing (adaptedMode L n.1)
          (samplePoint L N j₁ - samplePoint L N j₀) : ℂ)) := by
  rw [legExternal_apply_legIndex, legExternal_apply_legIndex, ← samplePhase_div L hL N hN]
  have hL4 : ((L : ℂ) ^ 4)⁻¹ = ((L : ℂ) ^ 2)⁻¹ * ((L : ℂ) ^ 2)⁻¹ := by
    rw [← mul_inv, ← pow_add]
  by_cases hA : legPlus ℓ₀ = false ∧ legChir ℓ₀ = w
  · by_cases hB : legPlus ℓ₁ = true ∧ legChir ℓ₁ = w
    · rw [ite_eq_left hA, ite_eq_left hB, ite_eq_left ⟨hA, hB⟩, probeCoeff, probeCoeff, hL4]
      simp only [Bool.false_eq_true, ↓reduceIte]
      ring
    · rw [ite_eq_right hB, ite_eq_right (show ¬((legPlus ℓ₀ = false ∧ legChir ℓ₀ = w) ∧
        (legPlus ℓ₁ = true ∧ legChir ℓ₁ = w)) from fun h => hB h.2)]
      ring
  · rw [ite_eq_right hA, ite_eq_right (show ¬((legPlus ℓ₀ = false ∧ legChir ℓ₀ = w) ∧
        (legPlus ℓ₁ = true ∧ legChir ℓ₁ = w)) from fun h => hA h.1)]
    ring

theorem legExternal_pair_mul' {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : 0 < N) (ℓ₀ ℓ₁ : Fin 4)
    (j₀ j₁ : Fin N × Fin N) (w : ℤˣ) (n : {n // n ∈ irModes c0 L}) :
    legExternal c0 L N ℓ₀ j₀ (legIndex c0 true w n) * legExternal c0 L N ℓ₁ j₁ (legIndex c0 false w n) =
      (if (legPlus ℓ₁ = false ∧ legChir ℓ₁ = w) ∧ (legPlus ℓ₀ = true ∧ legChir ℓ₀ = w)
        then ((L : ℂ) ^ 4)⁻¹ else 0) *
        Complex.exp (Complex.I * (momentumPairing (adaptedMode L n.1)
          (samplePoint L N j₀ - samplePoint L N j₁) : ℂ)) := by
  rw [mul_comm]; exact legExternal_pair_mul c0 hL hN ℓ₁ ℓ₀ j₁ j₀ w n

/-- The phase sum with the four minimal modes. -/
noncomputable def gradPhase (L : ℝ) (d : ℝ × ℝ) : ℂ :=
  Complex.exp (Complex.I * (momentumPairing (adaptedMode L (0, 0)) d : ℂ)) -
    Complex.exp (Complex.I * (momentumPairing (adaptedMode L (-1, 0)) d : ℂ)) +
    Complex.exp (Complex.I * (momentumPairing (adaptedMode L (0, -1)) d : ℂ)) -
    Complex.exp (Complex.I * (momentumPairing (adaptedMode L (-1, -1)) d : ℂ))

/-- **The centered difference on a two-leg word** (PROVEN). -/
theorem gradCombination_ι_mul_ι {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : 0 < N) (ℓ₀ ℓ₁ : Fin 4)
    (j₀ j₁ : Fin N × Fin N) (w : ℤˣ) (h00 : ((0 : ℤ), (0 : ℤ)) ∈ irModes c0 L)
    (h10 : ((-1 : ℤ), (0 : ℤ)) ∈ irModes c0 L) (h01 : ((0 : ℤ), (-1 : ℤ)) ∈ irModes c0 L)
    (h11 : ((-1 : ℤ), (-1 : ℤ)) ∈ irModes c0 L) :
    gradCombination c0 w h00 h10 h01 h11
        (ExteriorAlgebra.ι ℂ (legExternal c0 L N ℓ₀ j₀) *
          ExteriorAlgebra.ι ℂ (legExternal c0 L N ℓ₁ j₁)) =
      (if (legPlus ℓ₀ = false ∧ legChir ℓ₀ = w) ∧ (legPlus ℓ₁ = true ∧ legChir ℓ₁ = w)
        then ((L : ℂ) ^ 4)⁻¹ else 0) * gradPhase L (samplePoint L N j₁ - samplePoint L N j₀) -
      (if (legPlus ℓ₁ = false ∧ legChir ℓ₁ = w) ∧ (legPlus ℓ₀ = true ∧ legChir ℓ₀ = w)
        then ((L : ℂ) ^ 4)⁻¹ else 0) * gradPhase L (samplePoint L N j₀ - samplePoint L N j₁) := by
  simp only [gradCombination, LinearMap.sub_apply, LinearMap.add_apply, legPair,
    coord_pair_ι_mul_ι (legIndex_false_lt_true c0 w _), legExternal_pair_mul c0 hL hN,
    legExternal_pair_mul' c0 hL hN, gradPhase]
  ring

/-- **The bound on a two-leg word** (PROVEN). -/
theorem norm_gradCombination_ι_mul_ι_le {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    (ℓ₀ ℓ₁ : Fin 4) (j₀ j₁ : Fin N × Fin N) (w : ℤˣ) (h00 : ((0 : ℤ), (0 : ℤ)) ∈ irModes c0 L)
    (h10 : ((-1 : ℤ), (0 : ℤ)) ∈ irModes c0 L) (h01 : ((0 : ℤ), (-1 : ℤ)) ∈ irModes c0 L)
    (h11 : ((-1 : ℤ), (-1 : ℤ)) ∈ irModes c0 L) :
    ‖gradCombination c0 w h00 h10 h01 h11
        (ExteriorAlgebra.ι ℂ (legExternal c0 L N ℓ₀ j₀) *
          ExteriorAlgebra.ι ℂ (legExternal c0 L N ℓ₁ j₁))‖ ≤
      8 * Real.pi / L ^ 5 * circDist L (samplePoint L N j₁ - samplePoint L N j₀).1 := by
  rw [gradCombination_ι_mul_ι c0 hL.ne' hN]
  have hind : ∀ (q : Prop) [Decidable q], ‖(if q then ((L : ℂ) ^ 4)⁻¹ else 0)‖ ≤ (L ^ 4)⁻¹ := by
    intro q _
    split_ifs
    · rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
    · simp only [norm_zero]; positivity
  have hd : (samplePoint L N j₀ - samplePoint L N j₁).1 = -(samplePoint L N j₁ - samplePoint L N j₀).1 := by
    simp
  have h1 := norm_gradPhase_le hL (samplePoint L N j₁ - samplePoint L N j₀)
  have h2 := norm_gradPhase_le hL (samplePoint L N j₀ - samplePoint L N j₁)
  rw [hd, circDist_neg] at h2
  calc _ ≤ ‖(if (legPlus ℓ₀ = false ∧ legChir ℓ₀ = w) ∧ (legPlus ℓ₁ = true ∧ legChir ℓ₁ = w)
          then ((L : ℂ) ^ 4)⁻¹ else 0)‖ * ‖gradPhase L (samplePoint L N j₁ - samplePoint L N j₀)‖ +
        ‖(if (legPlus ℓ₁ = false ∧ legChir ℓ₁ = w) ∧ (legPlus ℓ₀ = true ∧ legChir ℓ₀ = w)
          then ((L : ℂ) ^ 4)⁻¹ else 0)‖ * ‖gradPhase L (samplePoint L N j₀ - samplePoint L N j₁)‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul]
    _ ≤ (L ^ 4)⁻¹ * (4 * Real.pi * circDist L (samplePoint L N j₁ - samplePoint L N j₀).1 / L) +
        (L ^ 4)⁻¹ * (4 * Real.pi * circDist L (samplePoint L N j₁ - samplePoint L N j₀).1 / L) := by
        gcongr
        · exact hind _
        · exact h1
        · exact hind _
        · exact h2
    _ = _ := by field_simp; ring

/-- The first-coordinate circle diameter sum of a tuple, `Δ₁(τ) = Σ_{i,i'} cd_L((x_{τ i'} - x_{τ i})₁)`. -/
noncomputable def tupleSpread (L : ℝ) {N r : ℕ} (τ : Fin (r + 1) → Fin N × Fin N) : ℝ :=
  ∑ i, ∑ i', circDist L (samplePoint L N (τ i') - samplePoint L N (τ i)).1

theorem tupleExternalMap_apply_single (L : ℝ) (N r : ℕ) (τ : Fin (r + 1) → Fin N × Fin N)
    (x : Fin (2 * (2 * (r + 1)))) :
    tupleExternalMap c0 L N r τ (Pi.single x 1) =
      legExternal c0 L N (quarticLeg (occOf r x)) (τ (quarticOwner r (occOf r x))) := by
  rw [show (Pi.single x (1 : ℂ) : GeneratorSpace (2 * (r + 1))) =
      Pi.basisFun ℂ (Fin (2 * (2 * (r + 1)))) x from (Pi.basisFun_apply ℂ _ _).symm,
    tupleExternalMap, Module.Basis.constr_basis]

theorem legPair_card {L : ℝ} (w : ℤˣ) (n : {n // n ∈ irModes c0 L}) :
    (legPair c0 w n).card = 2 :=
  Finset.card_pair (legIndex_false_lt_true c0 w n).ne

/-- **The centered difference on one formal monomial** (PROVEN). -/
theorem norm_gradCombination_map_monomial_le {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N) (r : ℕ)
    (τ : Fin (r + 1) → Fin N × Fin N) (w : ℤˣ) (h00 : ((0 : ℤ), (0 : ℤ)) ∈ irModes c0 L)
    (h10 : ((-1 : ℤ), (0 : ℤ)) ∈ irModes c0 L) (h01 : ((0 : ℤ), (-1 : ℤ)) ∈ irModes c0 L)
    (h11 : ((-1 : ℤ), (-1 : ℤ)) ∈ irModes c0 L) (S : Finset (Fin (2 * (2 * (r + 1))))) :
    ‖gradCombination c0 w h00 h10 h01 h11
        (ExteriorAlgebra.map (tupleExternalMap c0 L N r τ) (monomialBasis _ S))‖ ≤
      8 * Real.pi / L ^ 5 * tupleSpread L τ := by
  classical
  have hspread : 0 ≤ tupleSpread L τ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => circDist_nonneg _ _
  by_cases hS : S.card = 2
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hS
    have key : ∀ a b : Fin (2 * (2 * (r + 1))), a < b →
        ‖gradCombination c0 w h00 h10 h01 h11 (ExteriorAlgebra.map (tupleExternalMap c0 L N r τ)
          (monomialBasis _ {a, b}))‖ ≤ 8 * Real.pi / L ^ 5 * tupleSpread L τ := by
      intro a b hab
      rw [← single_pair_eq_monomialBasis hab, map_mul, ExteriorAlgebra.map_apply_ι,
        ExteriorAlgebra.map_apply_ι, tupleExternalMap_apply_single, tupleExternalMap_apply_single]
      refine (norm_gradCombination_ι_mul_ι_le c0 hL hN _ _ _ _ w h00 h10 h01 h11).trans ?_
      gcongr
      unfold tupleSpread
      refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ i', circDist L
        (samplePoint L N (τ i') - samplePoint L N (τ i)).1)
        (fun i _ => Finset.sum_nonneg fun _ _ => circDist_nonneg _ _)
        (Finset.mem_univ (quarticOwner r (occOf r a))))
      exact Finset.single_le_sum (f := fun i' => circDist L
        (samplePoint L N (τ i') - samplePoint L N (τ (quarticOwner r (occOf r a)))).1)
        (fun _ _ => circDist_nonneg _ _) (Finset.mem_univ (quarticOwner r (occOf r b)))
    rcases lt_or_gt_of_ne hxy with h | h
    · exact key x y h
    · rw [Finset.pair_comm]; exact key y x h
  · have hz : ∀ U : Finset (Fin (2 * irDim c0 L)), U.card = 2 →
        (monomialBasis _).coord U (ExteriorAlgebra.map (tupleExternalMap c0 L N r τ)
          (monomialBasis _ S)) = 0 := by
      intro U hU
      rw [TwoBlock.monomialBasis_eq_ιMulti_self, ExteriorAlgebra.map_apply_ιMulti]
      exact coord_ιMulti_eq_zero_of_card_ne _ (by rw [hU]; exact fun h => hS h.symm)
    simp only [gradCombination, LinearMap.sub_apply, LinearMap.add_apply,
      hz _ (legPair_card c0 w _), sub_zero, add_zero, norm_zero]
    positivity

/-- **The per-tuple first-moment bound** (PROVEN): the first centered difference of the
two-point coordinates of the tuple cumulant is at most `8π L⁻⁵ Δ₁(τ)` times the `ℓ¹` norm of the
formal cumulant. -/
theorem norm_gradCombination_tuple_le {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N) (r : ℕ)
    (τ : Fin (r + 1) → Fin N × Fin N) (w : ℤˣ) (h00 : ((0 : ℤ), (0 : ℤ)) ∈ irModes c0 L)
    (h10 : ((-1 : ℤ), (0 : ℤ)) ∈ irModes c0 L) (h01 : ((0 : ℤ), (-1 : ℤ)) ∈ irModes c0 L)
    (h11 : ((-1 : ℤ), (-1 : ℤ)) ∈ irModes c0 L) :
    ‖gradCombination c0 w h00 h10 h01 h11 (gaussianCovarianceJointCumulant
        (P.probeCovariance c0 L N) (fun i => probeVertex c0 L N (τ i)))‖ ≤
      8 * Real.pi / L ^ 5 * tupleSpread L τ *
        ∑ S, ‖(monomialBasis _).coord S (formalCumulant r (P.localCovariance c0 L N r τ))‖ := by
  rw [P.probeTupleCumulant_eq_formal c0 L N r τ]
  set z := formalCumulant r (P.localCovariance c0 L N r τ)
  conv_lhs => rw [← (monomialBasis _).sum_repr z]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  rw [map_smul, map_smul, smul_eq_mul, norm_mul, mul_comm, Module.Basis.coord_apply]
  exact mul_le_mul_of_nonneg_right
    (norm_gradCombination_map_monomial_le c0 hL hN r τ w h00 h10 h01 h11 S) (norm_nonneg _)

end GMT20Parameters

end TiltedIsing.Impl.Reference

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

namespace GMT20Parameters

/-- The total first-coordinate circle length of the lines of a labelled tree on the tuple. -/
noncomputable def treeLineLength (L : ℝ) {N r : ℕ} (τ : Fin (r + 1) → Fin N × Fin N)
    (S : {S : Finset (ForestPair (Fin (r + 1))) // S ∈ wickSpanningTrees}) : ℝ :=
  ∑ j : Fin r, circDist L (samplePoint L N (τ j.succ) -
    samplePoint L N (τ (firstTreeLabelledParent S j))).1

theorem treeLineLength_nonneg (L : ℝ) {N r : ℕ} (τ : Fin (r + 1) → Fin N × Fin N)
    (S : {S : Finset (ForestPair (Fin (r + 1))) // S ∈ wickSpanningTrees}) :
    0 ≤ treeLineLength L τ S :=
  Finset.sum_nonneg fun _ _ => circDist_nonneg _ _

/-- **Root paths** (PROVEN): `cd_L((x_v - x_0)₁) ≤ dist(0, v) · Σ_lines cd_L(line₁)`, by induction
on the graph distance along the labelled parents. -/
theorem circDist_root_le (L : ℝ) {N r : ℕ} (τ : Fin (r + 1) → Fin N × Fin N)
    (S : {S : Finset (ForestPair (Fin (r + 1))) // S ∈ wickSpanningTrees}) (v : Fin (r + 1)) :
    circDist L (samplePoint L N (τ v) - samplePoint L N (τ 0)).1 ≤
      (firstTreeWickGraph S.val).dist 0 v * treeLineLength L τ S := by
  induction hk : (firstTreeWickGraph S.val).dist 0 v using Nat.strong_induction_on generalizing v
    with
  | _ k ih =>
    by_cases hv : v = 0
    · subst hv
      have : circDist L (samplePoint L N (τ 0) - samplePoint L N (τ 0)).1 ≤ 0 := by
        simpa using circDist_le_abs L 0
      exact this.trans (by positivity [treeLineLength_nonneg L τ S])
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hv
      have hspec := firstTreeLabelledParent_spec S j
      set p := firstTreeLabelledParent S j
      have hlt : (firstTreeWickGraph S.val).dist 0 p < k := by omega
      have hp := ih _ hlt p rfl
      have hline : circDist L (samplePoint L N (τ j.succ) - samplePoint L N (τ p)).1 ≤
          treeLineLength L τ S :=
        Finset.single_le_sum (f := fun j' : Fin r => circDist L (samplePoint L N (τ j'.succ) -
          samplePoint L N (τ (firstTreeLabelledParent S j'))).1)
          (fun _ _ => circDist_nonneg _ _) (Finset.mem_univ j)
      have hsplit : (samplePoint L N (τ j.succ) - samplePoint L N (τ 0)).1 =
          (samplePoint L N (τ j.succ) - samplePoint L N (τ p)).1 +
            (samplePoint L N (τ p) - samplePoint L N (τ 0)).1 := by
        simp only [Prod.fst_sub]; ring
      rw [hsplit]
      refine (circDist_add_le L _ _).trans ?_
      have hk' : (k : ℝ) = ((firstTreeWickGraph S.val).dist 0 p : ℝ) + 1 := by
        exact_mod_cast (by omega : k = (firstTreeWickGraph S.val).dist 0 p + 1)
      rw [hk']
      nlinarith [treeLineLength_nonneg L τ S]

/-- Graph distances in a spanning tree on `r + 1` vertices are at most `r`. -/
theorem firstTreeWickGraph_dist_le {r : ℕ}
    (S : {S : Finset (ForestPair (Fin (r + 1))) // S ∈ wickSpanningTrees}) (v : Fin (r + 1)) :
    (firstTreeWickGraph S.val).dist 0 v ≤ r := by
  obtain ⟨p, hp, hlen⟩ := (wickSpanningTrees_isTree S.property).connected.exists_path_of_dist 0 v
  have := hp.length_lt
  rw [Fintype.card_fin] at this
  unfold firstTreeWickGraph
  omega

/-- **The spread is controlled by any spanning tree** (PROVEN):
`Δ₁(τ) ≤ 2 r (r+1)² Σ_lines cd_L(line₁)`. -/
theorem tupleSpread_le_tree (L : ℝ) {N r : ℕ} (τ : Fin (r + 1) → Fin N × Fin N)
    (S : {S : Finset (ForestPair (Fin (r + 1))) // S ∈ wickSpanningTrees}) :
    tupleSpread L τ ≤ 2 * r * (r + 1) ^ 2 * treeLineLength L τ S := by
  have hM := treeLineLength_nonneg L τ S
  have hroot : ∀ v, circDist L (samplePoint L N (τ v) - samplePoint L N (τ 0)).1 ≤
      r * treeLineLength L τ S := fun v =>
    (circDist_root_le L τ S v).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast firstTreeWickGraph_dist_le S v) hM)
  have hpair : ∀ i i', circDist L (samplePoint L N (τ i') - samplePoint L N (τ i)).1 ≤
      2 * (r * treeLineLength L τ S) := by
    intro i i'
    have hs : (samplePoint L N (τ i') - samplePoint L N (τ i)).1 =
        (samplePoint L N (τ i') - samplePoint L N (τ 0)).1 +
          -(samplePoint L N (τ i) - samplePoint L N (τ 0)).1 := by
      simp only [Prod.fst_sub]; ring
    rw [hs]
    refine (circDist_add_le L _ _).trans ?_
    rw [circDist_neg]
    linarith [hroot i, hroot i']
  unfold tupleSpread
  calc ∑ i, ∑ i', circDist L (samplePoint L N (τ i') - samplePoint L N (τ i)).1
      ≤ ∑ _i : Fin (r + 1), ∑ _i' : Fin (r + 1), 2 * (r * treeLineLength L τ S) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ => hpair i i'
    _ = 2 * r * (r + 1) ^ 2 * treeLineLength L τ S := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

end GMT20Parameters

end TiltedIsing.Impl.Reference
