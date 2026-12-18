-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicSupport

/-!
# Counting the actual periodic support family

The source-family injection and uniform exponential cost asserted in
the proof of Lemma 3.9 [`lem:periodic-unions`]. Constants precede all torus data.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

/-- The source support tuple itself maps to a budgeted tuple, without
counting its tiling, ball centers or animal presentation (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
def periodicSixUnionSupportToBudget {n Θ₁ Θ₂ : ℕ+} {l R δ : ℝ}
    {s : ℕ} {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 2 ≤ l)
    (hsys : l ≤ flatTorusSystole n Θ₁ Θ₂) (hR : 64 * l ≤ R)
    (hδ : 0 ≤ δ) (hδl : δ * l ^ 2 ≤ 1)
    (V : periodicSixUnionSupportTuples n Θ₁ Θ₂ R δ s root) :
    N.BudgetedTuples ⟨N.triangleOwner root, N.triangleOwner_mem root⟩
      ⌊2000 * (s : ℝ) / l ^ 2⌋₊
      ⌊3000000 * (l / R + δ * l ^ 2) * (s : ℝ)⌋₊ :=
  ⟨V.val, V.property.budgeted N hl hsys hR hδ hδl⟩

/-- This map retains all seven supports, so distinct tuples remain distinct. -/
theorem periodicSixUnionSupportToBudget_injective {n Θ₁ Θ₂ : ℕ+} {l R δ : ℝ}
    {s : ℕ} {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 2 ≤ l)
    (hsys : l ≤ flatTorusSystole n Θ₁ Θ₂) (hR : 64 * l ≤ R)
    (hδ : 0 ≤ δ) (hδl : δ * l ^ 2 ≤ 1) :
    Function.Injective (periodicSixUnionSupportToBudget (s := s) (root := root)
      N hl hsys hR hδ hδl) := by
  intro V W h
  have hh := congrArg Subtype.val h
  exact Subtype.ext hh

/-- The source support count, derived from geometry rather than assumed
budgets. Floors avoid any scale-dependent rounding prefactor. -/
theorem periodicSixUnionSupport_count {n Θ₁ Θ₂ : ℕ+} {l R δ : ℝ}
    (s : ℕ) (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 2 ≤ l)
    (hsys : l ≤ flatTorusSystole n Θ₁ Θ₂) (hR : 64 * l ≤ R)
    (hδ : 0 ≤ δ) (hδl : δ * l ^ 2 ≤ 1) :
    Finite (periodicSixUnionSupportTuples n Θ₁ Θ₂ R δ s root) ∧
      (Nat.card (periodicSixUnionSupportTuples n Θ₁ Θ₂ R δ s root) : ℝ) ≤
        Real.exp (50000000000 * (l⁻¹ ^ 2 + l / R + δ * l ^ 2) * s) := by
  let rootCell : N.centers := ⟨N.triangleOwner root, N.triangleOwner_mem root⟩
  let M := ⌊2000 * (s : ℝ) / l ^ 2⌋₊
  let K := ⌊3000000 * (l / R + δ * l ^ 2) * (s : ℝ)⌋₊
  have hlpos : 0 < l := by linarith
  have hRpos : 0 < R := by nlinarith
  have hfinite := (N.budgetedTuples_count_of_budgets hlpos rootCell M K).1
  letI := hfinite
  have hinj := periodicSixUnionSupportToBudget_injective (s := s) (root := root)
    N hl hsys hR hδ hδl
  refine ⟨Finite.of_injective _ hinj, ?_⟩
  have hnat := (Nat.card_le_card_of_injective _ hinj).trans
    (Nat.card_le_card_of_injective _ (N.budgetedTupleCode_injective rootCell M K))
  have hreal : (Nat.card (periodicSixUnionSupportTuples n Θ₁ Θ₂ R δ s root) : ℝ) ≤
      Nat.card (N.animalSupportCodes rootCell M K) := by exact_mod_cast hnat
  have hM : (M : ℝ) ≤ 2000 * s / l ^ 2 := Nat.floor_le (by positivity)
  have hK : (K : ℝ) ≤ 3000000 * (l / R + δ * l ^ 2) * s := Nat.floor_le (by positivity)
  have hid : 2000 * (s : ℝ) / l ^ 2 = 2000 * (l⁻¹ ^ 2 * s) := by ring
  rw [hid] at hM
  have hnonneg : 0 ≤ (l / R + δ * l ^ 2) * s := by positivity
  have hex : 21003948 * (M : ℝ) + 128 * (K : ℝ) ≤
      50000000000 * (l⁻¹ ^ 2 + l / R + δ * l ^ 2) * s := by
    nlinarith [mul_nonneg (sq_nonneg l⁻¹) (Nat.cast_nonneg s)]
  exact hreal.trans ((N.animalSupportCodes_exp_bound hlpos rootCell M K).trans
    (Real.exp_le_exp.mpr hex))

/-- `lem:periodic-unions#net-encoding`, the proof of Lemma 3.9 [`lem:periodic-unions`]. The fixed
maximal net has the required geometry and encodes the actual rooted source
supports with constants uniform in the torus. No cell, fine-information
or cardinality budget is included among the hypotheses. -/
theorem periodicUnions_netEncoding :
    ∃ C c a : ℝ, 1 ≤ C ∧ 0 < c ∧ 0 < a ∧
      ∃ C_l : ℝ → ℝ, (∀ l, 2 ≤ l → 1 ≤ C_l l ∧ C_l l ≤ C * l ^ 2) ∧
      ∀ (n Θ₁ Θ₂ : ℕ+) (l R δ : ℝ),
      2 ≤ l → l ≤ R / C → R ≤ c * flatTorusSystole n Θ₁ Θ₂ →
      0 ≤ δ → δ * l ^ 2 ≤ 1 →
      ∀ N : FlatTorusNet n Θ₁ Θ₂ l,
      (∀ z ∈ N.centers, ENNReal.ofReal (a * l ^ 2) ≤
        flatTorusArea n Θ₁ Θ₂ (N.cell z)) ∧
      (∀ z x y, x ∈ N.cell z → y ∈ N.cell z → flatTorusDist n Θ₁ Θ₂ x y ≤ C * l) ∧
      (∀ z, ((N.adjacentCenters z).card : ℝ) ≤ C) ∧
      ∀ (s : ℕ) (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)),
      Finite (periodicSixUnionSupportTuples n Θ₁ Θ₂ R δ s root) ∧
      (Nat.card (periodicSixUnionSupportTuples n Θ₁ Θ₂ R δ s root) : ℝ) ≤
        C_l l * Real.exp (C * (l⁻¹ ^ 2 + l / R + δ * l ^ 2) * s) := by
  refine ⟨50000000000, 1, periodicNetAreaConstant, by norm_num, by norm_num,
    periodicNetAreaConstant_pos, fun _ => 1, ?_, ?_⟩
  · intro l hl
    constructor
    · norm_num
    · nlinarith [sq_nonneg (l - 2)]
  · intro n Θ₁ Θ₂ l R δ hl hlR hR hδ hδl N
    have hlpos : 0 < l := by linarith
    have hlarge : 50000000000 * l ≤ R := by
      have h := (le_div_iff₀ (by norm_num : (0 : ℝ) < 50000000000)).mp hlR
      nlinarith
    have hsys : l ≤ flatTorusSystole n Θ₁ Θ₂ := by linarith
    refine ⟨N.cell_area_lower_real hlpos.le hsys, ?_, ?_, ?_⟩
    · intro z x y hx hy
      exact (N.cell_dist_le z x y hx hy).trans (by linarith)
    · intro z
      have hz := N.adjacentCenters_card_le hlpos z
      exact (by exact_mod_cast hz : ((N.adjacentCenters z).card : ℝ) ≤ 49).trans
        (by norm_num)
    · intro s root
      simpa using periodicSixUnionSupport_count s root N hl hsys (by linarith) hδ hδl

end TiltedIsing.Impl.Lozenge

/-!
## `lem:periodic-unions#net-encoding`

```lean
theorem periodicUnions_netEncoding :
    ∃ C c a : ℝ, 1 ≤ C ∧ 0 < c ∧ 0 < a ∧
      ∃ C_l : ℝ → ℝ, (∀ l, 2 ≤ l → 1 ≤ C_l l ∧ C_l l ≤ C * l ^ 2) ∧
      ∀ (n Θ₁ Θ₂ : ℕ+) (l R δ : ℝ),
      2 ≤ l → l ≤ R / C → R ≤ c * flatTorusSystole n Θ₁ Θ₂ →
      0 ≤ δ → δ * l ^ 2 ≤ 1 →
      ∀ N : FlatTorusNet n Θ₁ Θ₂ l,
      (∀ z ∈ N.centers, ENNReal.ofReal (a * l ^ 2) ≤
        flatTorusArea n Θ₁ Θ₂ (N.cell z)) ∧
      (∀ z x y, x ∈ N.cell z → y ∈ N.cell z → flatTorusDist n Θ₁ Θ₂ x y ≤ C * l) ∧
      (∀ z, ((N.adjacentCenters z).card : ℝ) ≤ C) ∧
      ∀ (s : ℕ) (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)),
      Finite (periodicSixUnionSupportTuples n Θ₁ Θ₂ R δ s root) ∧
      (Nat.card (periodicSixUnionSupportTuples n Θ₁ Θ₂ R δ s root) : ℝ) ≤
        C_l l * Real.exp (C * (l⁻¹ ^ 2 + l / R + δ * l ^ 2) * s)
```

- Absolute constants: `∃ C c a` precedes every torus, scale and pattern.
- Torus-independent prefactor: `C_l : ℝ → ℝ` is chosen before all torus data;
  the proof takes `C_l l = 1`, with `1 ≤ C_l l ≤ C*l²` for `l ≥ 2`.
- Fixed maximal separated net: `∀ N : FlatTorusNet n Θ₁ Θ₂ l`; the
  structure includes separation and covering, and its existence
  is proved by `exists_flatTorusNet`. No grid structure is imposed.
- Scale restrictions: `2 ≤ l`, `l ≤ R/C`, `R ≤ c*flatTorusSystole ...`;
  the last is inherited from the periodic-unions setting.
- Remainder regime: `0 ≤ δ` and `δ*l² ≤ 1`, as in six-unions.
- Cell area lower bound: first conclusion, `ofReal (a*l²) ≤ ... (N.cell z)`.
- Cell diameter: second conclusion bounds every pair in a cell by `C*l`.
- Bounded adjacency: third conclusion counts actual adjacent centers.
- Specified elementary root: `root : QuotientHexVertex ...` belongs to the
  source pattern in `IsPeriodicSixUnionSupportTuple`. No translation quotient.
- Source support family: `periodicSixUnionSupportTuples` counts seven exact
  triangle supports of actual connected size-`s` quotient lozenge patterns
  in a periodic tiling; six finite ball closures plus the remainder.
  Tiling witnesses, centers and presentations are existential, not counted.
- Encoding cost: final conclusion `C_l l * exp(C*(l⁻²+l/R+δ*l²)*s)`.
  `IsPeriodicSixUnionSupportTuple.budgeted` derives the budgets;
  `periodicSixUnionSupportToBudget_injective` proves source-family injectivity;
  `budgetedTupleCode_injective` gives exact recovery of all seven supports.
- Uniformity and topology: constants precede `n Θ₁ Θ₂` and every input,
  and there is no contractibility or injective planar-lift hypothesis.

-/
