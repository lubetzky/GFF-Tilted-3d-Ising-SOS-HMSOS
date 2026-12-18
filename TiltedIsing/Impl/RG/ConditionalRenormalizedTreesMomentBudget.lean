-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesInitialLocalization
import Mathlib.Tactic

/-! # Quantitative moments in the initial endpoint budget

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The raw degree sum below is `(n-1)! I_n` in the
source notation. Its degree weight is exactly the summand of E(V₀).
The moment comparison retains the degree and initial-scale factors;
combined with `InitialEndpointLocalization` it pays both Taylor gains.
-/

public section
open Classical
open scoped ENNReal BigOperators
namespace TiltedIsing.Impl.RG

/-- The degree-n spatial sum before the nonroot factorial (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
@[expose] noncomputable def initialEndpoint_degreeSpatialSum
    (W : RenormalizedQuasiparticleInteraction) (s κ : {x : ℝ // 0 < x})
    (n : ℕ) (hn : 0 < n) : ℝ≥0∞ :=
  ⨆ root : ℤ × ℤ, ∑' α : Fin n → Fin 4, ∑' x : Fin n → ℤ × ℤ,
    if x ⟨0, hn⟩ = root then ENNReal.ofReal
      (‖W.kernel n α x‖ * (1 + s.val * conditionalRGTupleDiameter x)^2 *
        Real.exp (2 * κ.val * conditionalRGPositionTreeLength s.val x)) else 0

/-- Degree budgets b_n, with the factorial and engineering weight of
the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. Their sum is the original endpoint norm. -/
@[expose] noncomputable def initialEndpoint_degreeBudget
    (W : RenormalizedQuasiparticleInteraction) (ε : ConditionalRGDegreeParameter)
    (s κ : {x : ℝ // 0 < x}) (n : ℕ) : ℝ≥0∞ :=
  if hn : 2 ≤ n ∧ Even n then
    ENNReal.ofReal (Real.rpow ε.val (-(n : ℝ)) *
      Real.rpow s.val ((n : ℝ)/2-2) / (Nat.factorial (n-1) : ℝ)) *
        initialEndpoint_degreeSpatialSum W s κ n (by omega)
  else 0

/-- The same budgets sum to E(V₀), including every even degree. -/
theorem initialEndpoint_degreeBudget_sum
    (W : RenormalizedQuasiparticleInteraction) (ε : ConditionalRGDegreeParameter)
    (s κ : {x : ℝ // 0 < x}) :
    (∑' n, initialEndpoint_degreeBudget W ε s κ n) =
      conditionalRGInfraredEndpointNorm ε s κ W.kernel := rfl

/-- Anchored relative length is at most n times the full tuple diameter. -/
theorem initialEndpoint_anchoredLength_le_diameter (k : ℕ)
    (x : RGAnchoredPositionTuple k) :
    rgAnchoredTupleLength x ≤ (k+1 : ℝ) * conditionalRGTupleDiameter x.val := by
  have hi (i : Fin (k+1)) :
      momentumNorm (((x.val i).1 : ℝ), ((x.val i).2 : ℝ)) ≤
        conditionalRGTupleDiameter x.val := by
    have h := le_csSup (Set.finite_range (fun ij : Fin (k+1) × Fin (k+1) =>
      momentumNorm (((x.val ij.1).1 : ℝ) - ((x.val ij.2).1 : ℝ),
        ((x.val ij.1).2 : ℝ) - ((x.val ij.2).2 : ℝ)))).bddAbove
      (Set.mem_range_self (0, i))
    have h' := le_csSup (Set.finite_range (fun ij : Fin (k+1) × Fin (k+1) =>
      momentumNorm (((x.val ij.1).1 : ℝ) - ((x.val ij.2).1 : ℝ),
        ((x.val ij.1).2 : ℝ) - ((x.val ij.2).2 : ℝ)))).bddAbove
      (Set.mem_range_self (i, 0))
    simpa [x.property, conditionalRGTupleDiameter] using h'
  exact (Finset.sum_le_sum (fun i _ => hi i)).trans_eq (by simp)

/- Quantitative pointwise comparison before spatial summation. -/
theorem initialEndpoint_spatialMoment_pointwise
    (W : RenormalizedQuasiparticleInteraction) (s κ : {x : ℝ // 0 < x})
    (hs : s.val ≤ 1) (k r : ℕ) (hr : r ≤ 2)
    (α : Fin (k+1) → Fin 4) (x : RGAnchoredPositionTuple k) :
      ENNReal.ofReal (‖W.lattice.coefficient (k+1) α x.val‖ *
        (1 + rgAnchoredTupleLength x)^r) ≤
      ENNReal.ofReal (((k+1 : ℝ)/s.val)^r) * ENNReal.ofReal
        (‖W.kernel (k+1) α x.val‖ * (1+s.val*conditionalRGTupleDiameter x.val)^2 *
          Real.exp (2*κ.val*conditionalRGPositionTreeLength s.val x.val)) := by
  have hs0 := s.property
  have hκ0 := κ.property
  have hl := initialEndpoint_anchoredLength_le_diameter k x
  have hz : 0 ≤ rgAnchoredTupleLength x :=
    Finset.sum_nonneg (fun i _ => momentumNorm_nonneg _)
  have hn : (1 : ℝ) ≤ (k+1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have hd : 0 ≤ conditionalRGTupleDiameter x.val := by nlinarith
  have ht : 0 ≤ conditionalRGPositionTreeLength s.val x.val := by
    apply Real.sInf_nonneg
    rintro _ ⟨T, _, rfl⟩
    exact initialEndpoint_positionTreeCost_nonneg _ _ _
  have he : 1 ≤ Real.exp (2*κ.val*conditionalRGPositionTreeLength s.val x.val) :=
    Real.one_le_exp (by positivity)
  have hbase : 1+rgAnchoredTupleLength x ≤
      ((k+1 : ℝ)/s.val)*(1+s.val*conditionalRGTupleDiameter x.val) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ s.property).mpr
    nlinarith
  have hp : (1+rgAnchoredTupleLength x)^r ≤
      ((k+1 : ℝ)/s.val)^r * (1+s.val*conditionalRGTupleDiameter x.val)^2 := by
    calc
      _ ≤ (((k+1 : ℝ)/s.val)*(1+s.val*conditionalRGTupleDiameter x.val))^r :=
        pow_le_pow_left₀ (by positivity) hbase r
      _ = _ := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by nlinarith) hr) (by positivity)
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [W.kernel_norm]
  calc
    _ ≤ ‖W.lattice.coefficient (k+1) α x.val‖ *
        (((k+1 : ℝ)/s.val)^r * (1+s.val*conditionalRGTupleDiameter x.val)^2) :=
      mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ ≤ (‖W.lattice.coefficient (k+1) α x.val‖ *
        (((k+1 : ℝ)/s.val)^r * (1+s.val*conditionalRGTupleDiameter x.val)^2)) *
          Real.exp (2*κ.val*conditionalRGPositionTreeLength s.val x.val) :=
      le_mul_of_one_le_right (by positivity) he
    _ = _ := by ring

/-- Every localization moment up to order two is paid by the degree's
own endpoint sum, without any degree or spatial-range cutoff. -/
theorem initialEndpoint_spatialMoment_le_degreeSum
    (W : RenormalizedQuasiparticleInteraction) (s κ : {x : ℝ // 0 < x})
    (hs : s.val ≤ 1) (k r : ℕ) (hr : r ≤ 2) :
    ENNReal.ofReal (rgOrderedKernelSpatialMoment W.lattice k r) ≤
      ENNReal.ofReal (((k+1 : ℝ) / s.val)^r) *
        initialEndpoint_degreeSpatialSum W s κ (k+1) (by omega) := by
  have heq : ENNReal.ofReal (rgOrderedKernelSpatialMoment W.lattice k r) =
      ∑' α : Fin (k+1) → Fin 4, ∑' x : RGAnchoredPositionTuple k,
        ENNReal.ofReal (‖W.lattice.coefficient (k+1) α x.val‖ *
          (1+rgAnchoredTupleLength x)^r) := by
    unfold rgOrderedKernelSpatialMoment
    rw [ENNReal.ofReal_tsum_of_nonneg]
    · congr 1
      funext α
      exact ENNReal.ofReal_tsum_of_nonneg (fun x => by
        have hz : 0 ≤ rgAnchoredTupleLength x := Finset.sum_nonneg (fun i _ => momentumNorm_nonneg _)
        positivity) (W.lattice.moment_summable k α r)
    · intro α
      exact tsum_nonneg (fun x => by
        have hz : 0 ≤ rgAnchoredTupleLength x := Finset.sum_nonneg (fun i _ => momentumNorm_nonneg _)
        positivity)
    · exact (hasSum_fintype _).summable
  rw [heq]
  calc
    _ ≤ ∑' α : Fin (k+1) → Fin 4, ∑' x : RGAnchoredPositionTuple k, ENNReal.ofReal (((k+1 : ℝ)/s.val)^r) * ENNReal.ofReal
        (‖W.kernel (k+1) α x.val‖ * (1+s.val*conditionalRGTupleDiameter x.val)^2 *
          Real.exp (2*κ.val*conditionalRGPositionTreeLength s.val x.val)) :=
      ENNReal.tsum_le_tsum (fun α => ENNReal.tsum_le_tsum (fun x =>
        initialEndpoint_spatialMoment_pointwise W s κ hs k r hr α x))
    _ = ENNReal.ofReal (((k+1 : ℝ)/s.val)^r) *
        ∑' α : Fin (k+1) → Fin 4, ∑' x : RGAnchoredPositionTuple k, ENNReal.ofReal
          (‖W.kernel (k+1) α x.val‖ * (1+s.val*conditionalRGTupleDiameter x.val)^2 *
            Real.exp (2*κ.val*conditionalRGPositionTreeLength s.val x.val)) := by
      simp only [ENNReal.tsum_mul_left]
    _ ≤ _ := mul_le_mul' le_rfl (by
      apply (ENNReal.tsum_le_tsum (fun α => ?_)).trans
        (le_iSup (fun root => ∑' α : Fin (k+1) → Fin 4, ∑' x : Fin (k+1) → ℤ × ℤ,
          if x 0 = root then ENNReal.ofReal
            (‖W.kernel (k+1) α x‖ * (1+s.val*conditionalRGTupleDiameter x)^2 *
              Real.exp (2*κ.val*conditionalRGPositionTreeLength s.val x)) else 0) (0,0))
      have h := ENNReal.tsum_comp_le_tsum_of_injective
        (f := fun x : RGAnchoredPositionTuple k => x.val) Subtype.val_injective
        (fun x : Fin (k+1) → ℤ × ℤ => if x 0 = (0,0) then ENNReal.ofReal
          (‖W.kernel (k+1) α x‖ * (1+s.val*conditionalRGTupleDiameter x)^2 *
            Real.exp (2*κ.val*conditionalRGPositionTreeLength s.val x)) else 0)
      have hp (x : RGAnchoredPositionTuple k) : x.val 0 = (0,0) := x.property
      simpa only [hp, if_true] using h)

/-- Quantitative moment/budget form of the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
@[expose] noncomputable def InitialEndpointMomentBudget
    (W : RenormalizedQuasiparticleInteraction) (ε : ConditionalRGDegreeParameter)
    (s κ : {x : ℝ // 0 < x}) (δ : ℝ) : Prop :=
  (∑' n, initialEndpoint_degreeBudget W ε s κ n) ≤ ENNReal.ofReal δ ∧
  ∀ k r : ℕ, r ≤ 2 →
    ENNReal.ofReal (rgOrderedKernelSpatialMoment W.lattice k r) ≤
      ENNReal.ofReal (((k+1 : ℝ)/s.val)^r) *
        initialEndpoint_degreeSpatialSum W s κ (k+1) (by omega)

/-- The original endpoint norm supplies this quantitative budget. -/
theorem initialEndpoint_momentBudget
    (W : RenormalizedQuasiparticleInteraction) (ε : ConditionalRGDegreeParameter)
    (s κ : {x : ℝ // 0 < x}) (δ : ℝ) (hs : s.val ≤ 1)
    (hW : conditionalRGInfraredEndpointNorm ε s κ W.kernel ≤ ENNReal.ofReal δ) :
    InitialEndpointMomentBudget W ε s κ δ := by
  exact ⟨by simpa only [initialEndpoint_degreeBudget_sum] using hW,
    initialEndpoint_spatialMoment_le_degreeSum W s κ hs⟩

end TiltedIsing.Impl.RG

/-!
## Quantitative endpoint bounds

Source: the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. These helpers strengthen the endpoint node;
none is a replacement for the three subsequent source nodes.

### `initialEndpoint_degreeSpatialSum`

```lean
@[expose] noncomputable def initialEndpoint_degreeSpatialSum
    (W : RenormalizedQuasiparticleInteraction) (s κ : {x : ℝ // 0 < x})
    (n : ℕ) (hn : 0 < n) : ℝ≥0∞
```

Quantifiers and hypotheses: the displayed binders, in order.
Conclusion: the displayed result type; definition bodies are immediately above.

### `initialEndpoint_degreeBudget`

```lean
@[expose] noncomputable def initialEndpoint_degreeBudget
    (W : RenormalizedQuasiparticleInteraction) (ε : ConditionalRGDegreeParameter)
    (s κ : {x : ℝ // 0 < x}) (n : ℕ) : ℝ≥0∞
```

Quantifiers and hypotheses: the displayed binders, in order.
Conclusion: the displayed result type; definition bodies are immediately above.

### `initialEndpoint_degreeBudget_sum`

```lean
theorem initialEndpoint_degreeBudget_sum
    (W : RenormalizedQuasiparticleInteraction) (ε : ConditionalRGDegreeParameter)
    (s κ : {x : ℝ // 0 < x}) :
    (∑' n, initialEndpoint_degreeBudget W ε s κ n) =
      conditionalRGInfraredEndpointNorm ε s κ W.kernel
```

Quantifiers and hypotheses: the displayed binders, in order.
Conclusion: the displayed result type; definition bodies are immediately above.

### `initialEndpoint_anchoredLength_le_diameter`

```lean
theorem initialEndpoint_anchoredLength_le_diameter (k : ℕ)
    (x : RGAnchoredPositionTuple k) :
    rgAnchoredTupleLength x ≤ (k+1 : ℝ) * conditionalRGTupleDiameter x.val
```

Quantifiers and hypotheses: the displayed binders, in order.
Conclusion: the displayed result type; definition bodies are immediately above.

### `initialEndpoint_spatialMoment_pointwise`

```lean
theorem initialEndpoint_spatialMoment_pointwise
    (W : RenormalizedQuasiparticleInteraction) (s κ : {x : ℝ // 0 < x})
    (hs : s.val ≤ 1) (k r : ℕ) (hr : r ≤ 2)
    (α : Fin (k+1) → Fin 4) (x : RGAnchoredPositionTuple k) :
      ENNReal.ofReal (‖W.lattice.coefficient (k+1) α x.val‖ *
        (1 + rgAnchoredTupleLength x)^r) ≤
      ENNReal.ofReal (((k+1 : ℝ)/s.val)^r) * ENNReal.ofReal
        (‖W.kernel (k+1) α x.val‖ * (1+s.val*conditionalRGTupleDiameter x.val)^2 *
          Real.exp (2*κ.val*conditionalRGPositionTreeLength s.val x.val))
```

Quantifiers and hypotheses: the displayed binders, in order.
Conclusion: the displayed result type; definition bodies are immediately above.

### `initialEndpoint_spatialMoment_le_degreeSum`

```lean
theorem initialEndpoint_spatialMoment_le_degreeSum
    (W : RenormalizedQuasiparticleInteraction) (s κ : {x : ℝ // 0 < x})
    (hs : s.val ≤ 1) (k r : ℕ) (hr : r ≤ 2) :
    ENNReal.ofReal (rgOrderedKernelSpatialMoment W.lattice k r) ≤
      ENNReal.ofReal (((k+1 : ℝ) / s.val)^r) *
        initialEndpoint_degreeSpatialSum W s κ (k+1) (by omega)
```

Quantifiers and hypotheses: the displayed binders, in order.
Conclusion: the displayed result type; definition bodies are immediately above.

### `InitialEndpointMomentBudget`

```lean
@[expose] noncomputable def InitialEndpointMomentBudget
    (W : RenormalizedQuasiparticleInteraction) (ε : ConditionalRGDegreeParameter)
    (s κ : {x : ℝ // 0 < x}) (δ : ℝ) : Prop
```

Quantifiers and hypotheses: the displayed binders, in order.
Conclusion: the displayed result type; definition bodies are immediately above.

### `initialEndpoint_momentBudget`

```lean
theorem initialEndpoint_momentBudget
    (W : RenormalizedQuasiparticleInteraction) (ε : ConditionalRGDegreeParameter)
    (s κ : {x : ℝ // 0 < x}) (δ : ℝ) (hs : s.val ≤ 1)
    (hW : conditionalRGInfraredEndpointNorm ε s κ W.kernel ≤ ENNReal.ofReal δ) :
    InitialEndpointMomentBudget W ε s κ δ
```

Quantifiers and hypotheses: the displayed binders, in order.
Conclusion: the displayed result type; definition bodies are immediately above.

Clause correspondence:

* `degreeSpatialSum`: unrestricted label/position sums and root supremum;
  the SAME phased W.kernel, squared diameter and minimum-tree exponential.
  This is `(n-1)! I_n` in the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`].
* `degreeBudget`: exactly ε^{-n} s^{n/2-2} I_n for even n ≥ 2;
  no nonzero contribution is assigned to an unsupported degree.
* `degreeBudget_sum`: the budgets sum to E(V₀) by the original definition.
* `anchoredLength_le_diameter`: each of the n anchored displacement norms
  is at most the tuple diameter; hence only the factor n is lost.
* `spatialMoment_pointwise`: for r ≤ 2 and s ≤ 1, the rescaled squared
  diameter moment and nonnegative exponential pay `(1+length)^r` at cost
  `(n/s)^r`. Fermi phases are removed only inside norms.
* `spatialMoment_le_degreeSum`: actual real moments, including the finite
  label sum and the untruncated anchored position sum, obey that bound.
  Summability is discharged by the SAME physical lattice interaction.
* `InitialEndpointMomentBudget`: Σ b_n ≤ δ AND the quantitative moment
  comparisons for every k and r ≤ 2. For n=2 use r=2, for n=4 use r=1,
  and for n≥6 use r=0. The polynomial n^r is paid by C^n, independently
  of degree and spatial range; the initial-scale factor is precisely s^{-r}.
* `momentBudget`: the original endpoint-norm bound supplies the predicate;
  it adds no premise to the endpoint node and selects no new interaction.
* With `InitialEndpointLocalization W` the two remainder bounds now use
  the degree's I_n and hence its own b_n. Together with the existing
  scale-exponent clause this is a quantitative version of the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`].
-/
