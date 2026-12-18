-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceSourcedColorInput
import Mathlib.Tactic

/-! # The sourced selection/colour sum on the sourced chart

Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. The sourced analogue of
`JetKernelFiniteVolumeBBFColorChart.lean` (`quotientChart`,
`quotientChart_norm_le`), `JetKernelFiniteVolumeBBFCanonicalChart.lean`
(`finiteVolumeBBFCanonicalChart_norm_le_of_datum`) and
`JetKernelFiniteVolumeBBFColorSum.lean` (`finiteVolumeBBFColorChartSum_counted`).

The children are `SourcedBBFChild`s (bulk inputs from `FiniteVolumeJetChart`,
sourced inputs from `SourcedJetChart`). The anchor dominator `Ahat` of each
child type, consumed by `sourcedJetBBF_datum_norm_le`, is
`SourcedBBFChild.ahat`: the pinned weighted kernel for a bulk child, the
anchor sum for a sourced child. The root is a fixed sourced child, the output
sources `eOut` any tuple of child sources (`hOut`), fixed for the whole sum.

Contents:
* `sourcedBBFCanonicalChart_norm_le_of_bound`: the counting step, for terms
  in any normed group with the per-datum bound in closed form;
* `sourcedBBFRescaledDatumChart`, `…_norm_le`: the output placed in its degree
  of the half-scale sourced chart (`σ = 2`);
* `JetKernelOneStepColorDatum.sourcedChart`, `…_norm_le`: one selected datum;
* `sourcedBBFColorChartSum`, `sourcedBBFColorChartSum_counted`: the complete
  selection/colour sum at fixed input degrees, bounded by the counted
  branching constant times the product of the child degree masses.

Leg-gauge convention: none (absolute output rows).
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-! ### The counting step -/

/-- The counting step of
`finiteVolumeBBFCanonicalChart_norm_le_of_datum` with the per-datum bound
given in closed form (the sourced datum has no pin, so it is not a
`JetKernelOneStepNormData`). `hpartition` is the disjoint subpartition of the
input masses. -/
theorem sourcedBBFCanonicalChart_norm_le_of_bound {V : Type*} [SeminormedAddCommGroup V]
    {r : ℕ} (f : Fin (r + 1) → ℕ) (E : Finset (Fin (r + 1) → ℕ))
    (hE : E ⊆ Fintype.piFinset (fun i => Finset.range (f i + 1)))
    (mass : Fin (r + 1) → ℝ) (hmass : ∀ i, 0 ≤ mass i)
    (a τ lam : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (B : (e : {e // e ∈ E}) → JetKernelOneStepSelections f e.val → Type*)
    [∀ e S, Fintype (B e S)]
    (sectorMass : (e : {e // e ∈ E}) → (S : JetKernelOneStepSelections f e.val) →
      B e S → Fin (r + 1) → ℝ)
    (hpartition : ∀ e S, (∑ b, ∏ i, sectorMass e S b i) ≤ ∏ i, mass i)
    (term : (e : {e // e ∈ E}) → (S : JetKernelOneStepSelections f e.val) → B e S → V)
    (hterm : ∀ e S b, ‖term e S b‖ ≤
      (4 * lam ^ r / ((r + 1).factorial : ℝ)) *
        (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e.val i)) : ℝ) *
        (∏ i, a ^ (e.val i) * τ ^ (f i - e.val i)) * ∏ i, sectorMass e S b i) :
    ‖∑ i : Σ (e : {e // e ∈ E}) (S : JetKernelOneStepSelections f e.val), B e S,
        term i.1 i.2.1 i.2.2‖ ≤ ∑ e, ∑ S, ∑ b, ‖term e S b‖ ∧
      (∑ e, ∑ S, ∑ b, ‖term e S b‖) ≤
        jetKernelOneStepCountedBranching f a τ lam * ∏ i, mass i := by
  constructor
  · simpa only [Fintype.sum_sigma] using
      (norm_sum_le Finset.univ (fun i : Σ (e : {e // e ∈ E})
        (S : JetKernelOneStepSelections f e.val), B e S => term i.1 i.2.1 i.2.2))
  have hcolor (e : {e // e ∈ E}) (S : JetKernelOneStepSelections f e.val) :
      (∑ b, ‖term e S b‖) ≤
        (4 * lam ^ r / ((r + 1).factorial : ℝ)) *
          (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e.val i)) : ℝ) *
          (∏ i, a ^ (e.val i) * τ ^ (f i - e.val i)) * ∏ i, mass i := by
    apply (Finset.sum_le_sum (fun b _ => hterm e S b)).trans
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hpartition e S) (by positivity)
  have hsel (e : {e // e ∈ E}) :
      (∑ S, ∑ b, ‖term e S b‖) ≤
        (4 * lam ^ r / ((r + 1).factorial : ℝ)) *
          (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e.val i)) : ℝ) *
          (∏ i, ((f i).choose (e.val i) : ℝ) * a ^ (e.val i) * τ ^ (f i - e.val i)) *
          ∏ i, mass i := by
    apply (Finset.sum_le_sum (fun S _ => hcolor e S)).trans_eq
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      jetKernelOneStepSelections_card, Nat.cast_prod, Finset.prod_mul_distrib]
    ring
  calc
    _ ≤ ∑ e : {e // e ∈ E},
        (4 * lam ^ r / ((r + 1).factorial : ℝ)) *
          (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e.val i)) : ℝ) *
          (∏ i, ((f i).choose (e.val i) : ℝ) * a ^ (e.val i) * τ ^ (f i - e.val i)) *
          ∏ i, mass i := Finset.sum_le_sum (fun e _ => hsel e)
    _ = (4 * lam ^ r / ((r + 1).factorial : ℝ)) *
        (∑ e ∈ E,
          (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e i)) : ℝ) *
            ∏ i, ((f i).choose (e i) : ℝ) * a ^ (e i) * τ ^ (f i - e i)) *
          ∏ i, mass i := by
      rw [← Finset.sum_coe_sort E]
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ ≤ _ := by
      unfold jetKernelOneStepCountedBranching
      simp only [Nat.add_sub_cancel]
      apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg (fun i _ => hmass i))
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg hE (fun e _ _ => by positivity)

/-! ### The output of one datum on the half-scale sourced chart -/

/-- Place a nonconstant normalized sourced output in its own degree of the
half-scale sourced chart with output sources `eOut` (`σ = 2`). -/
@[expose] noncomputable def sourcedBBFRescaledDatumChart
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {mOut : ℕ} (eOut : Fin mOut → Q[Γ])
    (κ ρ s cΓ : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    {r q n : ℕ} (hn : 2 ≤ n)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ) : SourcedJetChart Γ := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      exact sourcedJetChartOfDegree Γ eOut 2 κ ρ (s / 2) hρ (by positivity) n
        (sourcedBBFRescaledOutput Γ ρ s cΓ ζ a g K)

/-- The half-scale chart norm of one sourced output is at most its unpinned
datum mass with output weight `s⁻² e^{κ√(s·diam(eOut ++ y))}`. -/
theorem sourcedBBFRescaledDatumChart_norm_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {mOut : ℕ} (eOut : Fin mOut → Q[Γ])
    (κ ρ s cΓ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ)
    (ζ : ℂ) (hζ : ζ ≠ 0) {r q n : ℕ} (hn : 2 ≤ n) (heven : Even n)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ) :
    ‖sourcedBBFRescaledDatumChart Γ eOut κ ρ s cΓ hρ hs ζ hn a g K‖ ≤
    sourcedOneStepDatumNorm a g K
      (fun _ y => (s ^ 2)⁻¹ *
        Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ (Sum.elim eOut y))))
      (4 / ((r + 1).factorial : ℝ) *
        (1 / Real.sqrt (2 * ‖ζ‖)) ^ n * (Real.sqrt cΓ / ρ) ^ (2 * q)) := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      have h := sourcedBBFRescaledOutput_chart_norm_le Γ eOut 2 κ ρ s cΓ hκ hρ hs hcΓ
        ζ hζ heven a g K
      have hw : (fun (_ : Fin (n + 2) → JetLeg) (y : Fin (n + 2) → Q[Γ]) =>
          (s / 2) ^ ((2 : ℝ) - 2) * (s ^ 2)⁻¹ *
            Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ (Sum.elim eOut y)))) =
          (fun _ y => (s ^ 2)⁻¹ *
            Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ (Sum.elim eOut y)))) := by
        funext _ _
        rw [sub_self, Real.rpow_zero, one_mul]
      rw [hw] at h
      exact h

/-! ### One selected datum -/

/-- The half-scale sourced chart of one input-degree, retention and colour
pattern, with the children read in unit BBF coordinates. -/
@[expose] noncomputable def JetKernelOneStepColorDatum.sourcedChart
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (tw : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    {mOut : ℕ} (eOut : Fin mOut → Q[Γ])
    (κ ρ s cΓ : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (c : Fin (r + 1) → SourcedBBFChild Γ) : SourcedJetChart Γ :=
  sourcedBBFRescaledDatumChart Γ eOut κ ρ s cΓ hρ hs ζ d.nonconstant d.family g
    (fun i => (c i).kernel tw κ s (d.degree i) (d.color i) (d.length i))

set_option backward.isDefEq.respectTransparency false in
/-- One selected sourced datum. Data: unit Gram
representation of a translation invariant covariance `g` with line row bound
`hgl` (G1); children `c` of either type; a sourced root child; output sources
`eOut` among the child sources. Conclusion: the half-scale sourced chart norm
is at most `4 lam^r/(r+1)!` times the actual Wick-tree assignment count,
the retained and contracted field costs, and the product of the child colour
masses. -/
theorem JetKernelOneStepColorDatum.sourcedChart_norm_le
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (tw : Fin 2 → AddChar (ℤ × ℤ) ℂ) (htw : ∀ w z, ‖tw w z‖ = 1)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (U V : JetLeg × Q[Γ] → H) (hg : ∀ l m, g l m = ⟪U l, V m⟫_ℂ)
    (hU : ∀ l, ‖U l‖ ≤ 1) (hV : ∀ m, ‖V m‖ ≤ 1)
    (κ ρ s cΓ lam : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ)
    (hlam : 0 ≤ lam)
    (hgl : ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s x) ≤ lam / s ^ 2)
    (ζ : ℂ) (hζ : ζ ≠ 0) (c : Fin (r + 1) → SourcedBBFChild Γ)
    (root : Fin (r + 1)) (hroot : (c root).IsSourced)
    {mOut : ℕ} (eOut : Fin mOut → Q[Γ])
    (hOut : Set.range eOut ⊆ ⋃ i, Set.range (c i).src) :
    ‖d.sourcedChart Γ tw eOut κ ρ s cΓ hρ hs ζ g c‖ ≤
      (4 * lam ^ r / ((r + 1).factorial : ℝ)) *
        (Nat.card (JetKernelOneStepAssignedWickTrees
          (fun i => d.degree i + 2 - d.retained i)) : ℝ) *
        (∏ i, (1 / Real.sqrt (2 * ‖ζ‖)) ^ (d.retained i) *
          (Real.sqrt cΓ / ρ) ^ (d.degree i + 2 - d.retained i)) *
        ∏ i, (c i).colorMass (d.degree i) (d.color i) := by
  set A := 1 / Real.sqrt (2 * ‖ζ‖)
  set T := Real.sqrt cΓ / ρ
  let K := fun i => (c i).kernel tw κ s (d.degree i) (d.color i) (d.length i)
  let pivot : (i : Fin (r + 1)) → Fin (d.family.words i).length :=
    fun i => Fin.cast (d.length i).symm ⟨0, by omega⟩
  let factor := 4 / ((r + 1).factorial : ℝ) * A ^ d.external * T ^ (2 * d.pairs)
  have hchart := sourcedBBFRescaledDatumChart_norm_le (q := d.pairs) Γ eOut κ ρ s cΓ hκ hρ hs hcΓ ζ hζ
    d.nonconstant d.external_even d.family g K
  have hdatum := sourcedJetBBF_datum_norm_le (q := d.pairs) (n := d.external) Γ d.family
    (fun i => (d.length i).symm ▸ d.even i) g ht U V hg hU hV κ s lam hκ hs hlam hgl
    (fun i => (c i).src) eOut hOut K factor (by dsimp [factor, A, T]; positivity) root pivot
    (fun i => (c i).ahat tw κ s (d.degree i) (d.color i) (d.length i) (pivot i))
    (fun i => ((d.degree i + 2).factorial : ℝ) * (c i).colorMass (d.degree i) (d.color i))
    (fun i _ y t => SourcedBBFChild.ahat_dom tw κ s (c i) (d.degree i) (d.color i)
      (d.length i) (pivot i) y t)
    (fun _ _ => Summable.of_finite)
    (fun i _ => le_of_eq (SourcedBBFChild.ahat_tsum tw htw κ s hs (c i) (d.degree i)
      (d.color i) (d.length i) (pivot i)))
    Summable.of_finite
    (le_of_eq (SourcedBBFChild.abs_mass tw κ s hs (c root) hroot (d.degree root)
      (d.color root) (d.length root) (pivot root)))
  simp only [d.capacity] at hdatum
  have hdegree : ∑ i, (d.degree i + 2 - d.retained i) = 2 * d.pairs := by
    have hret (i : Fin (r + 1)) : d.retained i ≤ d.degree i + 2 := by
      rw [← (d.selection i).property, ← Fintype.card_fin (n := d.degree i + 2)]
      exact Finset.card_le_univ _
    have hsum : (∑ i, (d.degree i + 2 - d.retained i)) + ∑ i, d.retained i =
        ∑ i, (d.degree i + 2) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hret i))
    rw [← d.external_eq, d.total_degree] at hsum
    omega
  have hfactor : (∏ i, A ^ d.retained i * T ^ (d.degree i + 2 - d.retained i)) =
      A ^ d.external * T ^ (2 * d.pairs) := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
      ← d.external_eq, hdegree]
  have hfact : (∏ i, ((d.family.words i).length.factorial : ℝ)) =
      ∏ i, ((d.degree i + 2).factorial : ℝ) :=
    Finset.prod_congr rfl (fun i _ => by rw [d.length i])
  have hfpos : (0 : ℝ) < ∏ i, ((d.degree i + 2).factorial : ℝ) :=
    Finset.prod_pos (fun i _ => by positivity)
  refine (hchart.trans hdatum).trans_eq ?_
  rw [hfact, Finset.prod_mul_distrib, hfactor]
  dsimp only [factor]
  field_simp

/-! ### The complete selection/colour sum -/

/-- At a complete degree vector, the sourced selected charts summed over every
retained subset and every balanced input colour sector, with a fixed root,
fixed output sources and fixed children. -/
@[expose] noncomputable def sourcedBBFColorChartSum
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (tw : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    {mOut : ℕ} (eOut : Fin mOut → Q[Γ])
    (κ ρ s cΓ : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ) {r : ℕ}
    (dg : Fin (r + 1) → ℕ) (c : Fin (r + 1) → SourcedBBFChild Γ) : SourcedJetChart Γ :=
  ∑ i : Σ (e : {e // e ∈ Fintype.piFinset (fun i => Finset.range (dg i + 2 + 1))})
      (S : JetKernelOneStepSelections (fun i => dg i + 2) e.val),
      JetKernelOneStepColorFiber dg e.val S,
    (jetKernelOneStepDatumOfFiber (by omega) dg i.1.val i.2.1 i.2.2).sourcedChart
      Γ tw eOut κ ρ s cΓ hρ hs ζ g c

set_option backward.isDefEq.respectTransparency false in
/-- The sourced analogue of
`finiteVolumeBBFColorChartSum_counted`. The sum of the actual sourced
selected-chart norms over every selection and colour sector pays the counted
branching constant times the product of the child degree masses (bulk
children: pinned quotient degree mass; sourced children: absolute sourced
degree mass). No factor from the torus volume or the colour assignments. -/
theorem sourcedBBFColorChartSum_counted
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (tw : Fin 2 → AddChar (ℤ × ℤ) ℂ) (htw : ∀ w z, ‖tw w z‖ = 1)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (U V : JetLeg × Q[Γ] → H) (hg : ∀ l m, g l m = ⟪U l, V m⟫_ℂ)
    (hU : ∀ l, ‖U l‖ ≤ 1) (hV : ∀ m, ‖V m‖ ≤ 1)
    (κ ρ s cΓ lam : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ)
    (hlam : 0 ≤ lam)
    (hgl : ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s x) ≤ lam / s ^ 2)
    (ζ : ℂ) (hζ : ζ ≠ 0) {r : ℕ}
    (dg : Fin (r + 1) → ℕ) (c : Fin (r + 1) → SourcedBBFChild Γ)
    (root : Fin (r + 1)) (hroot : (c root).IsSourced)
    {mOut : ℕ} (eOut : Fin mOut → Q[Γ])
    (hOut : Set.range eOut ⊆ ⋃ i, Set.range (c i).src) :
    let E := Fintype.piFinset (fun i => Finset.range (dg i + 2 + 1))
    let A := 1 / Real.sqrt (2 * ‖ζ‖)
    let T := Real.sqrt cΓ / ρ
    let selected := fun (e : {e // e ∈ E})
      (S : JetKernelOneStepSelections (fun i => dg i + 2) e.val)
      (b : JetKernelOneStepColorFiber dg e.val S) =>
      (jetKernelOneStepDatumOfFiber (by omega) dg e.val S b).sourcedChart
        Γ tw eOut κ ρ s cΓ hρ hs ζ g c
    ‖sourcedBBFColorChartSum Γ tw eOut κ ρ s cΓ hρ hs ζ g dg c‖ ≤
      ∑ e, ∑ S, ∑ b, ‖selected e S b‖ ∧
    (∑ e, ∑ S, ∑ b, ‖selected e S b‖) ≤
      jetKernelOneStepCountedBranching (fun i => dg i + 2) A T lam *
        ∏ i, (c i).degreeMass (dg i) := by
  intro E A T selected
  have hpartition (e : {e // e ∈ E}) (S : JetKernelOneStepSelections (fun i => dg i + 2) e.val) :
      (∑ b : JetKernelOneStepColorFiber dg e.val S,
        ∏ i, (c i).colorMass (dg i) (b.val i)) ≤ ∏ i, (c i).degreeMass (dg i) := by
    let F (b : (i : Fin (r + 1)) → Fin (dg i + 2) → Bool) := ∏ i, (c i).colorMass (dg i) (b i)
    calc
      _ ≤ ∑ b, F b := by
        change (∑ b : JetKernelOneStepColorFiber dg e.val S, F b.val) ≤ ∑ b, F b
        apply Finset.sum_le_sum_of_injOn (fun b : JetKernelOneStepColorFiber dg e.val S => b.val)
          (fun _ _ _ _ h => Subtype.ext h) (fun _ _ => Finset.mem_univ _)
          (fun _ _ => le_rfl)
        intro b _ _
        exact Finset.prod_nonneg (fun i _ => (c i).colorMass_nonneg (dg i) (b i))
      _ ≤ _ := SourcedBBFChild.colorMass_product_le dg c Finset.univ
  exact sourcedBBFCanonicalChart_norm_le_of_bound (fun i => dg i + 2) E (fun _ h => h)
    (fun i => (c i).degreeMass (dg i)) (fun i => (c i).degreeMass_nonneg (dg i))
    A T lam (by dsimp [A]; positivity) (by dsimp [T]; positivity) hlam
    (fun e S => JetKernelOneStepColorFiber dg e.val S)
    (fun e S b i => (c i).colorMass (dg i) (b.val i)) hpartition selected
    (fun e S b => (jetKernelOneStepDatumOfFiber (by omega) dg e.val S b).sourcedChart_norm_le
      Γ tw htw g ht U V hg hU hV κ ρ s cΓ lam hκ hρ hs hcΓ hlam hgl ζ hζ c root hroot
      eOut hOut)

end TiltedIsing.Impl.RG
