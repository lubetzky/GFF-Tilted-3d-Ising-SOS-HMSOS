-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicEnumeration

/-!
# Periodic class-union enumeration

Multiplication of the actual support and matching counts in Lemma 3.9 [`lem:periodic-unions`]. All constants precede every torus and geometric datum.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

noncomputable section

instance periodicSupportMatchingFinite {L : AddSubgroup HexCoord}
    (V : Finset (QuotientHexVertex L)) : Finite (PeriodicSupportMatching V) := by
  unfold PeriodicSupportMatching
  infer_instance

instance periodicBudgetedSixMatchingsFinite (n Θ₁ Θ₂ : ℕ+) (o : Fin 6 → Fin 3)
    (S : Fin 6 → Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) (m : ℕ) :
    Finite (PeriodicBudgetedSixMatchings n Θ₁ Θ₂ o S m) := by
  unfold PeriodicBudgetedSixMatchings PeriodicSixSupportMatchings
  infer_instance

/-- The remainder contributes only its area fraction to the exponent
(the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem periodicRemainderBudget_bound {L : AddSubgroup HexCoord}
    (V : Finset (QuotientHexVertex L)) (s : ℕ) {δ : ℝ}
    (hsize : (V.card : ℝ) ≤ 2 * δ * s) :
    (Nat.card (PeriodicSupportMatching V) : ℝ) ≤ Real.exp (6 * δ * s) := by
  have h3 : (3 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  calc
    _ ≤ (3 : ℝ) ^ V.card := by exact_mod_cast periodicRemainderMatching_count V
    _ ≤ (Real.exp 3) ^ V.card := pow_le_pow_left₀ (by norm_num) h3 _
    _ = Real.exp ((V.card : ℝ) * 3) := (Real.exp_nat_mul 3 V.card).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-- Multiplying exact support fibers, orientation choices, matching cycles,
and remainder choices (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem periodicCombinedCodes_count (n Θ₁ Θ₂ : ℕ+) (R δ κ : ℝ) (s : ℕ)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
    [Finite (periodicSixUnionSupportTuples n Θ₁ Θ₂ R δ s root)]
    (hκ : 0 ≤ κ) (hκone : κ ≤ 1) :
    Finite (PeriodicCombinedCodes n Θ₁ Θ₂ R δ κ s root) ∧
    (Nat.card (PeriodicCombinedCodes n Θ₁ Θ₂ R δ κ s root) : ℝ) ≤
      Nat.card (periodicSixUnionSupportTuples n Θ₁ Θ₂ R δ s root) * 729 *
        Real.exp (72 * sixUnionEntropy κ * s +
          24 * (s : ℝ) / flatTorusSystole n Θ₁ Θ₂ + 6 * δ * s) := by
  classical
  letI : Finite (PeriodicBudgetedSupports n Θ₁ Θ₂ R δ s root) := by
    unfold PeriodicBudgetedSupports
    infer_instance
  letI : Fintype (PeriodicBudgetedSupports n Θ₁ Θ₂ R δ s root) := Fintype.ofFinite _
  have hfin : Finite (PeriodicCombinedCodes n Θ₁ Θ₂ R δ κ s root) := by
    unfold PeriodicCombinedCodes
    infer_instance
  refine ⟨hfin, ?_⟩
  have hf (V : PeriodicBudgetedSupports n Θ₁ Θ₂ R δ s root) (o : Fin 6 → Fin 3) :
      (Nat.card (PeriodicBudgetedSixMatchings n Θ₁ Θ₂ o
        (fun i => V.val.val i.castSucc) ⌊κ * s⌋₊ × PeriodicSupportMatching (V.val.val 6)) : ℝ) ≤
        Real.exp (72 * sixUnionEntropy κ * s +
          24 * (s : ℝ) / flatTorusSystole n Θ₁ Θ₂ + 6 * δ * s) := by
    rw [Nat.card_prod, Nat.cast_mul]
    calc
      _ ≤ Real.exp (72 * sixUnionEntropy κ * s +
          24 * (s : ℝ) / flatTorusSystole n Θ₁ Θ₂) * Real.exp (6 * δ * s) :=
        mul_le_mul (periodicSixMatchingBudget_bound n Θ₁ Θ₂ o _ s hκ hκone V.property.1)
          (periodicRemainderBudget_bound _ s V.property.2) (by positivity) (Real.exp_nonneg _)
      _ = _ := (Real.exp_add _ _).symm
  have hs : (Nat.card (PeriodicBudgetedSupports n Θ₁ Θ₂ R δ s root) : ℝ) ≤
      Nat.card (periodicSixUnionSupportTuples n Θ₁ Θ₂ R δ s root) := by
    exact_mod_cast Nat.card_le_card_of_injective
      (fun V : PeriodicBudgetedSupports n Θ₁ Θ₂ R δ s root => V.val) Subtype.val_injective
  calc
    _ = ∑ V : PeriodicBudgetedSupports n Θ₁ Θ₂ R δ s root,
        ∑ o : Fin 6 → Fin 3,
          (Nat.card (PeriodicBudgetedSixMatchings n Θ₁ Θ₂ o
            (fun i => V.val.val i.castSucc) ⌊κ * s⌋₊ × PeriodicSupportMatching (V.val.val 6)) : ℝ) := by
      simp only [PeriodicCombinedCodes, Nat.card_sigma, Nat.cast_sum]
    _ ≤ ∑ _V : PeriodicBudgetedSupports n Θ₁ Θ₂ R δ s root,
        ∑ _o : Fin 6 → Fin 3,
          Real.exp (72 * sixUnionEntropy κ * s +
            24 * (s : ℝ) / flatTorusSystole n Θ₁ Θ₂ + 6 * δ * s) :=
      Finset.sum_le_sum fun V _ => Finset.sum_le_sum fun o _ => hf V o
    _ = Nat.card (PeriodicBudgetedSupports n Θ₁ Θ₂ R δ s root) * 729 *
        Real.exp (72 * sixUnionEntropy κ * s +
          24 * (s : ℝ) / flatTorusSystole n Θ₁ Θ₂ + 6 * δ * s) := by
      simp [Nat.card_eq_fintype_card, mul_assoc]
    _ ≤ _ := by gcongr


/-- `lem:periodic-unions` and its display `eq:periodic-union-count`,
Lemma 3.9 [`lem:periodic-unions`]. The family consists of actual rooted geometric patterns,
with no condition on the topology of the union or its classes. -/
theorem periodicUnions :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∃ C_l : ℝ → ℝ,
      (∀ l, 2 ≤ l → 1 ≤ C_l l ∧ C_l l ≤ C * l ^ 2) ∧
      ∀ (n Θ₁ Θ₂ : ℕ+) (l R δ κ : ℝ) (s : ℕ+)
        (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)),
      2 ≤ l → l ≤ R / C → R ≤ c * flatTorusSystole n Θ₁ Θ₂ →
      δ * l ^ 2 ≤ 1 → 0 ≤ κ → κ ≤ 1 →
      Finite (periodicSixUnionPatterns n Θ₁ Θ₂ R δ κ s root) ∧
      (Nat.card (periodicSixUnionPatterns n Θ₁ Θ₂ R δ κ s root) : ℝ) ≤
        C_l l * Real.exp (C * (l⁻¹ ^ 2 + l / R + δ * l ^ 2 +
          (flatTorusSystole n Θ₁ Θ₂)⁻¹ + sixUnionEntropy κ) * (s : ℝ)) := by
  refine ⟨50000000100, 1, by norm_num, by norm_num, fun _ => 729, ?_, ?_⟩
  · intro l hl
    constructor
    · norm_num
    · nlinarith [sq_nonneg (l - 2)]
  · intro n Θ₁ Θ₂ l R δ κ s root hl hlR hR hδl hκ hκone
    by_cases hδ : 0 ≤ δ
    · have hlpos : 0 < l := by linarith
      have hlarge : 50000000100 * l ≤ R := by
        have h := (le_div_iff₀ (by norm_num : (0 : ℝ) < 50000000100)).mp hlR
        nlinarith
      have hRpos : 0 < R := by nlinarith
      have hsys : l ≤ flatTorusSystole n Θ₁ Θ₂ := by linarith
      obtain ⟨N⟩ := exists_flatTorusNet n Θ₁ Θ₂ hlpos
      obtain ⟨hfinite, hsupport⟩ := periodicSixUnionSupport_count (R := R) (δ := δ) s root N hl hsys
        (by linarith) hδ hδl
      letI := hfinite
      obtain ⟨hcodes, hcount⟩ := periodicCombinedCodes_count n Θ₁ Θ₂ R δ κ s root hκ hκone
      letI := hcodes
      have hinj := periodicSixUnionPatternCode_injective (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)
        (R := R) (δ := δ) (κ := κ) (s := s) (root := root)
      refine ⟨Finite.of_injective _ hinj, ?_⟩
      have hnat := Nat.card_le_card_of_injective _ hinj
      have hc : (Nat.card (periodicSixUnionPatterns n Θ₁ Θ₂ R δ κ s root) : ℝ) ≤
          Nat.card (PeriodicCombinedCodes n Θ₁ Θ₂ R δ κ s root) := by exact_mod_cast hnat
      have hbase : 0 ≤ l⁻¹ ^ 2 + l / R + δ * l ^ 2 := by positivity
      have hent := sixUnionEntropy_nonneg hκ hκone
      have hδbase : δ ≤ l⁻¹ ^ 2 + l / R + δ * l ^ 2 := by
        have hl2 : 1 ≤ l ^ 2 := by nlinarith
        nlinarith [sq_nonneg l⁻¹, show 0 ≤ l / R by positivity]
      have hinv : 0 ≤ (flatTorusSystole n Θ₁ Θ₂)⁻¹ :=
        inv_nonneg.mpr (flatTorusSystole_pos n Θ₁ Θ₂).le
      have hex : 50000000000 * (l⁻¹ ^ 2 + l / R + δ * l ^ 2) * (s : ℝ) +
          (72 * sixUnionEntropy κ * s + 24 * (s : ℝ) / flatTorusSystole n Θ₁ Θ₂ + 6 * δ * s) ≤
          50000000100 * (l⁻¹ ^ 2 + l / R + δ * l ^ 2 +
            (flatTorusSystole n Θ₁ Θ₂)⁻¹ + sixUnionEntropy κ) * (s : ℝ) := by
        simp only [div_eq_mul_inv]
        have hh : 50000000000 * (l⁻¹ ^ 2 + l / R + δ * l ^ 2) +
            72 * sixUnionEntropy κ + 24 * (flatTorusSystole n Θ₁ Θ₂)⁻¹ + 6 * δ ≤
            50000000100 * (l⁻¹ ^ 2 + l / R + δ * l ^ 2 +
              (flatTorusSystole n Θ₁ Θ₂)⁻¹ + sixUnionEntropy κ) := by
          simp only [div_eq_mul_inv] at hδbase hbase ⊢
          nlinarith
        simp only [div_eq_mul_inv] at hh
        nlinarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ (s : ℝ) by positivity)]
      calc
        _ ≤ (Nat.card (PeriodicCombinedCodes n Θ₁ Θ₂ R δ κ s root) : ℝ) := hc
        _ ≤ _ := hcount
        _ ≤ Real.exp (50000000000 * (l⁻¹ ^ 2 + l / R + δ * l ^ 2) * (s : ℝ)) * 729 *
            Real.exp (72 * sixUnionEntropy κ * s +
              24 * (s : ℝ) / flatTorusSystole n Θ₁ Θ₂ + 6 * δ * s) := by gcongr
        _ = 729 * Real.exp (50000000000 * (l⁻¹ ^ 2 + l / R + δ * l ^ 2) * (s : ℝ) +
            (72 * sixUnionEntropy κ * s +
              24 * (s : ℝ) / flatTorusSystole n Θ₁ Θ₂ + 6 * δ * s)) := by
          simp only [Real.exp_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex) (by norm_num)
    · have hempty : IsEmpty (periodicSixUnionPatterns n Θ₁ Θ₂ R δ κ s root) := by
        refine ⟨fun W => ?_⟩
        obtain ⟨p, _⟩ := W.property
        have hspos : 0 < (s : ℝ) := by exact_mod_cast s.pos
        have hn : δ < 0 := lt_of_not_ge hδ
        have hh := (Nat.cast_nonneg p.remainder.card).trans p.remainder_le
        nlinarith
      letI := hempty
      exact ⟨inferInstance, by simp only [Nat.card_of_isEmpty, Nat.cast_zero]; positivity⟩

end

end TiltedIsing.Impl.Lozenge

/-!
## `lem:periodic-unions` / `eq:periodic-union-count`

Lean statement verbatim:

```lean
theorem periodicUnions :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∃ C_l : ℝ → ℝ,
      (∀ l, 2 ≤ l → 1 ≤ C_l l ∧ C_l l ≤ C * l ^ 2) ∧
      ∀ (n Θ₁ Θ₂ : ℕ+) (l R δ κ : ℝ) (s : ℕ+)
        (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)),
      2 ≤ l → l ≤ R / C → R ≤ c * flatTorusSystole n Θ₁ Θ₂ →
      δ * l ^ 2 ≤ 1 → 0 ≤ κ → κ ≤ 1 →
      Finite (periodicSixUnionPatterns n Θ₁ Θ₂ R δ κ s root) ∧
      (Nat.card (periodicSixUnionPatterns n Θ₁ Θ₂ R δ κ s root) : ℝ) ≤
        C_l l * Real.exp (C * (l⁻¹ ^ 2 + l / R + δ * l ^ 2 +
          (flatTorusSystole n Θ₁ Θ₂)⁻¹ + sixUnionEntropy κ) * (s : ℝ))
```

- Absolute constants: `∃ C c`, `1 ≤ C`, `0 < c`, before all geometric data.
- Scale prefactor: `∃ C_l : ℝ → ℝ`, before torus data, with
  `1 ≤ C_l l ≤ C*l²` for `l ≥ 2`; the proof takes `C_l l = 729`.
- Every physical diagonal torus: `∀ n Θ₁ Θ₂ : ℕ+`, using the diagonal lattice, elementary triangles and flat metric.
- Shortest period length: `flatTorusSystole n Θ₁ Θ₂`.
- Scale restrictions: `2 ≤ l`, `l ≤ R/C`, `R ≤ c*flatTorusSystole ...`.
- Remainder and exception restrictions: `δ*l² ≤ 1`, `0 ≤ κ`, `κ ≤ 1`.
  Negative δ gives an empty source family, so no extra premise `0 ≤ δ`.
- Positive pattern size: `s : ℕ+`; presentation `size_eq` is `tiles.card = s`.
- Specified elementary root: `root : QuotientHexVertex ...`, with the
  presentation's `rooted` field placing it in the pattern's support.
- Connected pattern: `PeriodicSixUnionPresentation.connected` is connectedness
  of the actual quotient honeycomb induced on its elementary triangles.
- Pattern in one tiling: presentation `tiling`, `perfect`, `periodic`,
  `agreement`, `subset_tiling` retain one periodic full-plane tiling.
- Six classes and remainder: `classes`, `remainder`, `union_eq`.
- Finite ball unions and tiling closures: `centers : Fin 6 → Finset ...`
  and `closure_eq` identify exact class triangle supports with the existing
  positive-area quotient tiling closure. Since the class patterns are in the
  same perfect tiling, this identifies the class lozenges as well.
- Remainder cardinality: `remainder_le : remainder.card ≤ δ*s`.
- Chosen orientations: `orientations : Fin 6 → Fin 3`.
- Exceptional tiles: `exceptional_le` sums `periodicOrientedTiles` across
  classes, with bound `κ*s`. This counts the actual oriented quotient edges.
- Source family: `periodicSixUnionPatterns` contains actual lozenge sets with
  an existential presentation. Neither presentations nor support codes are
  counted as patterns. `periodicSixUnionPatternCode_injective` and
  `decode_combinedCode` establish exact recovery of every lozenge.
- Finiteness: first conclusion supplies `Finite` before the cardinality bound.
- Enumeration: second conclusion is the source exponential bound, including
  the extra systole inverse term from noncontractible matching cycles.
- Entropy endpoint: the `sixUnionEntropy` takes the value zero at κ=0.
- Noncontractible patterns/classes: there is no planar-lift, injectivity, or
  contractibility restriction on the pattern or any of its classes.
- Overlapping classes and balls: no multiplicity restriction is imposed.
-/
