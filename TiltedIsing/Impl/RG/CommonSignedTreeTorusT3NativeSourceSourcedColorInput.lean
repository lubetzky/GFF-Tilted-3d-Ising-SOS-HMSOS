-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceSourcedGluing
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFColorSum
import Mathlib.Tactic

/-! # Inputs of the sourced selection/colour sum

Lemma 5.36 [`lem:finite-size-source-kernels`] ("summed in all fermion positions and pointwise in the
sources") and the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. The sourced analogue of
`JetKernelFiniteVolumeBBFRescaledInput.lean`, `JetKernelFiniteVolumeBBFInputMass.lean`
and of the input part of `JetKernelFiniteVolumeBBFChartDatum.lean`.

A child of a sourced selected contraction is of one of two types
(`SourcedBBFChild`):
* `bulk u`, a translation covariant input read from the pinned quotient chart
  `FiniteVolumeJetChart` (no sources);
* `sourced m e v`, an input read from the sourced chart `SourcedJetChart` with
  its `m` source positions `e`.

Each child supplies the anchor dominator `Ahat` consumed by
`sourcedJetBBF_datum_norm_le` (`SourcedBBFChild.ahat`):
* a `bulk` child supplies its PINNED weighted kernel,
  `(s²)⁻¹ e^{κ√(s·diam y)} |K(y)|` on configurations pinned at the pivot; the
  domination holds uniformly in the anchor by translation invariance, and its
  sum is the pinned mass `(n+2)! ·` colour mass;
* a `sourced` child supplies its ANCHOR SUM,
  `Σ_t (s²)⁻¹ e^{κ√(s·diam(e ++ (y+t)))} |K(y+t)|`; it dominates every single
  anchor term, and its sum is the absolute mass `(n+2)! ·` colour mass.
The root of a sourced datum must be a `sourced` child: its hypotheses
`hs0, hN0` are its absolute mass (`sourcedBBFRescaledInput_abs_mass`), which
for a `bulk` child would carry the volume of the torus.

Unit BBF coordinates: as in the pinned chart at `σ = 2`, the chart coordinate
is divided by its spatial weight and multiplied by `s² (n+2)!`. No leg gauge:
absolute rows (as in `CommonSignedTreeTorusT3NativeSourceSourcedOneStep.lean`).
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-! ### Sourced inputs in unit BBF coordinates and their masses -/

/-- Reconstruct a sourced input in unit BBF coordinates: the coordinate of the
sourced chart in one colour sector, divided by its spatial weight (sources
included) and multiplied by `s² (n+2)!`. -/
@[expose] noncomputable def sourcedBBFRescaledInput (Γ : AddSubgroup (ℤ × ℤ)) {m : ℕ}
    (e : Fin m → Q[Γ]) (κ s : ℝ) (v : SourcedJetChart Γ) (n : ℕ)
    (b : Fin (n + 2) → Bool) (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Q[Γ]) : ℂ :=
  if jetKernelOneStepWordColorMask b α then
    ((s ^ 2 * (n + 2).factorial /
      Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ (Sum.elim e x))) : ℝ) : ℂ) *
      v ⟨n, α, x⟩
  else 0

/-- The degree mass of the sourced chart: weighted coordinates, all absolute
positions. -/
@[expose] noncomputable def sourcedJetChartDegreeMass (Γ : AddSubgroup (ℤ × ℤ))
    [Fintype Q[Γ]] (v : SourcedJetChart Γ) (n : ℕ) : ℝ :=
  ∑ a : Fin (n + 2) → JetLeg, ∑ x : Fin (n + 2) → Q[Γ], ‖v ⟨n, a, x⟩‖

/-- The degree mass in one disjoint complete-word colour sector. -/
@[expose] noncomputable def sourcedJetChartColorMass (Γ : AddSubgroup (ℤ × ℤ))
    [Fintype Q[Γ]] (v : SourcedJetChart Γ) (n : ℕ) (b : Fin (n + 2) → Bool) : ℝ :=
  ∑ a : Fin (n + 2) → JetLeg, ∑ x : Fin (n + 2) → Q[Γ],
    if jetKernelOneStepWordColorMask b a then ‖v ⟨n, a, x⟩‖ else 0

theorem sourcedJetChartDegreeMass_nonneg (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (v : SourcedJetChart Γ) (n : ℕ) : 0 ≤ sourcedJetChartDegreeMass Γ v n := by
  unfold sourcedJetChartDegreeMass
  positivity

theorem sourcedJetChartColorMass_nonneg (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (v : SourcedJetChart Γ) (n : ℕ) (b : Fin (n + 2) → Bool) :
    0 ≤ sourcedJetChartColorMass Γ v n b := by
  unfold sourcedJetChartColorMass
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
    by split_ifs <;> positivity))

/-- Each label word lies in exactly one colour sector. -/
theorem sourcedJetChartColorMass_sum (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (v : SourcedJetChart Γ) (n : ℕ) :
    (∑ b, sourcedJetChartColorMass Γ v n b) = sourcedJetChartDegreeMass Γ v n := by
  simp only [sourcedJetChartColorMass, sourcedJetChartDegreeMass,
    jetKernelOneStepWordColorMask_iff]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp

/-- All degrees are absolutely summable and recover the sourced chart norm. -/
theorem sourcedJetChartDegreeMass_tsum (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (v : SourcedJetChart Γ) :
    Summable (sourcedJetChartDegreeMass Γ v) ∧
    (∑' n, sourcedJetChartDegreeMass Γ v n) = ‖v‖ := by
  have hu : Summable (fun i : SourcedJetIndex Γ => ‖v i‖) := by
    simpa using (memℓp_gen_iff (by norm_num : 0 < (1 : ENNReal).toReal)).mp v.property
  have hsum (n : ℕ) :
      (∑' p : (Fin (n + 2) → JetLeg) × (Fin (n + 2) → Q[Γ]), ‖v ⟨n, p⟩‖) =
        sourcedJetChartDegreeMass Γ v n := by
    rw [tsum_fintype, Fintype.sum_prod_type]
    rfl
  have hs := hu.sigma
  simp_rw [hsum] at hs
  refine ⟨hs, ?_⟩
  have hn : ‖v‖ = ∑' i : SourcedJetIndex Γ, ‖v i‖ := by
    simpa only [ENNReal.toReal_one, Real.rpow_one, div_one] using
      lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ENNReal).toReal) v
  rw [hn, hu.tsum_sigma' (fun _ => Summable.of_finite)]
  exact (tsum_congr hsum).symm

/-- The absolute mass of a sourced input, summed jointly over the relative
configuration pinned at any slot and its absolute anchor, is its colour mass
times `(n+2)!`. The slots of the datum word are identified with those of the
input row by `h`. -/
theorem sourcedBBFRescaledInput_abs_mass (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    {m : ℕ} (e : Fin m → Q[Γ]) (κ s : ℝ) (hs : 0 < s) (v : SourcedJetChart Γ)
    (n : ℕ) (b : Fin (n + 2) → Bool) {k : ℕ} (h : k = n + 2) (pivot : Fin k) :
    (∑' p : {y : Fin k → JetLeg × Q[Γ] // (y pivot).2 = 0} × Q[Γ],
      (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ
        (Sum.elim e (fun j => (p.1.val j).2 + p.2)))) *
      ‖sourcedBBFRescaledInput Γ e κ s v n b
        (fun j => (p.1.val (Fin.cast h.symm j)).1)
        (fun j => (p.1.val (Fin.cast h.symm j)).2 + p.2)‖) =
      (n + 2).factorial * sourcedJetChartColorMass Γ v n b := by
  subst h
  let G : (Fin (n + 2) → JetLeg × Q[Γ]) → ℝ := fun z =>
    (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ
      (Sum.elim e (fun j => (z j).2)))) *
      ‖sourcedBBFRescaledInput Γ e κ s v n b (fun j => (z j).1) (fun j => (z j).2)‖
  have hG := ((sourcedUnpinEquiv (L := JetLeg) (X := Q[Γ]) pivot).symm).tsum_eq G
  simp only [Fin.cast_refl, id] at hG ⊢
  refine hG.trans ?_
  rw [← (Equiv.arrowProdEquivProdArrow (Fin (n + 2)) (fun _ => JetLeg) (fun _ => Q[Γ])).symm.tsum_eq,
    tsum_fintype, Fintype.sum_prod_type, sourcedJetChartColorMass, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  change G (fun j => (α j, x j)) = _
  simp only [G, sourcedBBFRescaledInput]
  split_ifs
  · set W := Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ (Sum.elim e x)))
    have hW : 0 < W := Real.exp_pos _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    field_simp
  · simp

/-! ### The two child types -/

/-- A child of a sourced selected contraction: a translation covariant bulk
input from the pinned quotient chart, or a sourced input from the sourced chart
together with its source positions. -/
inductive SourcedBBFChild (Γ : AddSubgroup (ℤ × ℤ)) where
  | bulk (u : FiniteVolumeJetChart Γ)
  | sourced (m : ℕ) (e : Fin m → Q[Γ]) (v : SourcedJetChart Γ)

namespace SourcedBBFChild

variable {Γ : AddSubgroup (ℤ × ℤ)}

/-- The number of sources of a child (none for a bulk child). -/
@[expose] def srcCount : SourcedBBFChild Γ → ℕ
  | bulk _ => 0
  | sourced m _ _ => m

/-- The source positions of a child. -/
@[expose] def src : (c : SourcedBBFChild Γ) → Fin c.srcCount → Q[Γ]
  | bulk _ => Fin.elim0
  | sourced _ e _ => e

/-- A child is sourced. -/
@[expose] def IsSourced : SourcedBBFChild Γ → Prop
  | bulk _ => False
  | sourced _ _ _ => True

/-- The input row of a child in unit BBF coordinates, in one colour sector. -/
@[expose] noncomputable def input [Fintype Q[Γ]] (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ s : ℝ) :
    SourcedBBFChild Γ → (n : ℕ) → (Fin (n + 2) → Bool) →
      (Fin (n + 2) → JetLeg) → (Fin (n + 2) → Q[Γ]) → ℂ
  | bulk u => finiteVolumeBBFRescaledInput Γ τ κ s u
  | sourced _ e v => sourcedBBFRescaledInput Γ e κ s v

/-- The input kernel of a child on the `k = n + 2` slots of its datum word. -/
@[expose] noncomputable def kernel [Fintype Q[Γ]] (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ s : ℝ)
    (c : SourcedBBFChild Γ) (n : ℕ) (b : Fin (n + 2) → Bool) {k : ℕ} (h : k = n + 2)
    (α : Fin k → JetLeg) (x : Fin k → Q[Γ]) : ℂ :=
  c.input τ κ s n b (α ∘ Fin.cast h.symm) (x ∘ Fin.cast h.symm)

/-- The colour mass of a child. -/
@[expose] noncomputable def colorMass [Fintype Q[Γ]] :
    SourcedBBFChild Γ → (n : ℕ) → (Fin (n + 2) → Bool) → ℝ
  | bulk u => finiteVolumeJetChartColorMass Γ u
  | sourced _ _ v => sourcedJetChartColorMass Γ v

/-- The degree mass of a child. -/
@[expose] noncomputable def degreeMass [Fintype Q[Γ]] : SourcedBBFChild Γ → ℕ → ℝ
  | bulk u => finiteVolumeJetChartDegreeMass Γ u
  | sourced _ _ v => sourcedJetChartDegreeMass Γ v

theorem colorMass_nonneg [Fintype Q[Γ]] (c : SourcedBBFChild Γ) (n : ℕ)
    (b : Fin (n + 2) → Bool) : 0 ≤ c.colorMass n b := by
  cases c with
  | bulk u =>
    change 0 ≤ finiteVolumeJetChartColorMass Γ u n b
    unfold finiteVolumeJetChartColorMass
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      by split_ifs <;> positivity))
  | sourced m e v => exact sourcedJetChartColorMass_nonneg Γ v n b

theorem degreeMass_nonneg [Fintype Q[Γ]] (c : SourcedBBFChild Γ) (n : ℕ) :
    0 ≤ c.degreeMass n := by
  cases c with
  | bulk u => exact finiteVolumeJetChartDegreeMass_nonneg Γ u n
  | sourced m e v => exact sourcedJetChartDegreeMass_nonneg Γ v n

theorem colorMass_sum [Fintype Q[Γ]] (c : SourcedBBFChild Γ) (n : ℕ) :
    (∑ b, c.colorMass n b) = c.degreeMass n := by
  cases c with
  | bulk u => exact finiteVolumeJetChartColorMass_sum Γ u n
  | sourced m e v => exact sourcedJetChartColorMass_sum Γ v n

/-- The joint colour masses over any set of colour patterns are bounded by
the product of the degree masses: no colour multiplicity is paid. -/
theorem colorMass_product_le [Fintype Q[Γ]] {r : ℕ} (d : Fin r → ℕ)
    (c : Fin r → SourcedBBFChild Γ) (B : Finset ((i : Fin r) → Fin (d i + 2) → Bool)) :
    (∑ b ∈ B, ∏ i, (c i).colorMass (d i) (b i)) ≤ ∏ i, (c i).degreeMass (d i) := by
  calc
    _ ≤ ∑ b : (i : Fin r) → Fin (d i + 2) → Bool, ∏ i, (c i).colorMass (d i) (b i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun b _ _ => Finset.prod_nonneg (fun i _ => (c i).colorMass_nonneg (d i) (b i)))
    _ = ∏ i, ∑ b : Fin (d i + 2) → Bool, (c i).colorMass (d i) b :=
      (Fintype.prod_sum (fun i b => (c i).colorMass (d i) b)).symm
    _ = _ := Finset.prod_congr rfl (fun i _ => (c i).colorMass_sum (d i))

/-- The anchor dominator supplied by a child to `sourcedJetBBF_datum_norm_le`:
the pinned weighted kernel for a bulk child, the anchor sum for a sourced
child. -/
@[expose] noncomputable def ahat [Fintype Q[Γ]] (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ s : ℝ)
    (c : SourcedBBFChild Γ) (n : ℕ) (b : Fin (n + 2) → Bool) {k : ℕ} (h : k = n + 2)
    (pivot : Fin k) : {y : Fin k → JetLeg × Q[Γ] // (y pivot).2 = 0} → ℝ :=
  match c with
  | bulk u => fun y => (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s
      (fun j => (y.val j).2) *
      ‖(bulk u : SourcedBBFChild Γ).kernel τ κ s n b h (fun j => (y.val j).1)
        (fun j => (y.val j).2)‖
  | sourced m e v => fun y => ∑ t : Q[Γ], (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt
      (s * quotientTupleDiameter Γ (Sum.elim e (fun j => (y.val j).2 + t)))) *
      ‖(sourced m e v : SourcedBBFChild Γ).kernel τ κ s n b h (fun j => (y.val j).1)
        (fun j => (y.val j).2 + t)‖

/-- The diameter of a tuple with no sources is its own diameter. -/
theorem quotientTupleDiameter_elim0 (Γ : AddSubgroup (ℤ × ℤ)) {k : ℕ} (x : Fin k → Q[Γ]) :
    quotientTupleDiameter Γ (Sum.elim (Fin.elim0 : Fin 0 → Q[Γ]) x) =
      finiteVolumeJetDiameter Γ x := by
  rw [quotientTupleDiameter_eq_diam, finiteVolumeJetDiameter_eq_diam, Set.Sum.elim_range]
  simp

/-- Domination, uniformly in the anchor `t`. -/
theorem ahat_dom [Fintype Q[Γ]] (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ s : ℝ)
    (c : SourcedBBFChild Γ) (n : ℕ) (b : Fin (n + 2) → Bool) {k : ℕ} (h : k = n + 2)
    (pivot : Fin k) (y : {y : Fin k → JetLeg × Q[Γ] // (y pivot).2 = 0}) (t : Q[Γ]) :
    (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ
      (Sum.elim c.src (fun j => (y.val j).2 + t)))) *
      ‖c.kernel τ κ s n b h (fun j => (y.val j).1) (fun j => (y.val j).2 + t)‖ ≤
    c.ahat τ κ s n b h pivot y := by
  cases c with
  | bulk u =>
    change (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ
      (Sum.elim (Fin.elim0 : Fin 0 → Q[Γ]) (fun j => (y.val j).2 + t)))) *
      ‖finiteVolumeBBFRescaledInput Γ τ κ s u n b
        ((fun j => (y.val j).1) ∘ Fin.cast h.symm)
        ((fun j => (y.val j).2 + t) ∘ Fin.cast h.symm)‖ ≤
      (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (y.val j).2) *
      ‖finiteVolumeBBFRescaledInput Γ τ κ s u n b
        ((fun j => (y.val j).1) ∘ Fin.cast h.symm)
        ((fun j => (y.val j).2) ∘ Fin.cast h.symm)‖
    rw [quotientTupleDiameter_elim0]
    have hw := finiteVolumeJetBBFPositionWeight_translate Γ κ s (fun j => (y.val j).2) t
    have hk := finiteVolumeBBFRescaledInput_translate Γ τ κ s u n b
      ((fun j => (y.val j).1) ∘ Fin.cast h.symm)
      ((fun j => (y.val j).2) ∘ Fin.cast h.symm) t
    unfold finiteVolumeJetBBFPositionWeight at hw
    rw [hw]
    exact le_of_eq (by rw [← hk]; rfl)
  | sourced m e v =>
    change _ ≤ ∑ t' : Q[Γ], _
    exact Finset.single_le_sum (f := fun t' : Q[Γ] => (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt
      (s * quotientTupleDiameter Γ (Sum.elim e (fun j => (y.val j).2 + t'))))  *
      ‖(sourced m e v : SourcedBBFChild Γ).kernel τ κ s n b h (fun j => (y.val j).1)
        (fun j => (y.val j).2 + t')‖)
      (fun _ _ => by positivity) (Finset.mem_univ t)

/-- The dominator sums to the colour mass times `(n+2)!`, for both types. -/
theorem ahat_tsum [Fintype Q[Γ]] (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (hτ : ∀ w z, ‖τ w z‖ = 1) (κ s : ℝ) (hs : 0 < s)
    (c : SourcedBBFChild Γ) (n : ℕ) (b : Fin (n + 2) → Bool) {k : ℕ} (h : k = n + 2)
    (pivot : Fin k) :
    (∑' y, c.ahat τ κ s n b h pivot y) = (n + 2).factorial * c.colorMass n b := by
  cases c with
  | bulk u =>
    subst h
    have hm := finiteVolumeBBFRescaledInput_pinned_mass Γ τ hτ κ s hs u n b pivot
    refine Eq.trans ?_ hm
    apply tsum_congr
    intro y
    rfl
  | sourced m e v =>
    have hm := sourcedBBFRescaledInput_abs_mass Γ e κ s hs v n b h pivot
    refine Eq.trans ?_ hm
    rw [tsum_fintype, tsum_fintype, Fintype.sum_prod_type]
    rfl

/-- The absolute mass of a sourced child (its root hypotheses). -/
theorem abs_mass [Fintype Q[Γ]] (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ s : ℝ) (hs : 0 < s)
    (c : SourcedBBFChild Γ) (hc : c.IsSourced) (n : ℕ) (b : Fin (n + 2) → Bool) {k : ℕ}
    (h : k = n + 2) (pivot : Fin k) :
    (∑' p : {y : Fin k → JetLeg × Q[Γ] // (y pivot).2 = 0} × Q[Γ],
      (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ
        (Sum.elim c.src (fun j => (p.1.val j).2 + p.2)))) *
      ‖c.kernel τ κ s n b h (fun j => (p.1.val j).1) (fun j => (p.1.val j).2 + p.2)‖) =
      (n + 2).factorial * c.colorMass n b := by
  cases c with
  | bulk u => exact hc.elim
  | sourced m e v => exact sourcedBBFRescaledInput_abs_mass Γ e κ s hs v n b h pivot

end SourcedBBFChild

end TiltedIsing.Impl.RG
