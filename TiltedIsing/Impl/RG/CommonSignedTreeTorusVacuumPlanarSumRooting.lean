-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarIdentification
public import TiltedIsing.Impl.RG.FirstTreesPatternConvolution
import Mathlib.Tactic

/-! # Rooting the two labelled vacuum sources on the full plane -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer
open scoped ENNReal

/-- The complete bare planar carrier before the regular/omitted split. -/
abbrev VacuumFullPlanarCutoffHistory (T : RGTorusShape)
    (e : Fin 2 → CoefficientRgEdge) (k : ℕ) :=
  Σ owner : Fin 2 → Fin (k + 1), Σ u : VacuumPlanarTuple T e owner,
    VacuumBarePlanarHistory u.val.1

private theorem sum_le_prod_one_add {I : Type*} (s : Finset I) (f : I → ℝ≥0∞) :
    (∑ i ∈ s, f i) ≤ ∏ i ∈ s, (1 + f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, add_mul, one_mul]
    have hprod : 1 ≤ ∏ j ∈ s, (1 + f j) :=
      Finset.one_le_prod (fun _ _ => le_self_add)
    have hmul : f i ≤ f i * ∏ j ∈ s, (1 + f j) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hprod (bot_le : 0 ≤ f i)
    exact (add_le_add hmul ih).trans_eq (add_comm _ _)

/-- With the tuple and the two allocated vertices fixed, the image of the
second source is determined by its actual incident edge. This holds for
every planar input size, including inputs that do not embed in the torus. -/
noncomputable def vacuumPlanarTuple_imageEmbedding (T : RGTorusShape) {k : ℕ}
    (e : Fin 2 → CoefficientRgEdge) (owner : Fin 2 → Fin (k + 1))
    (p : Fin (k + 1) → TorusFirstTreesPlanarInput) :
    {u : VacuumPlanarTuple T e owner // u.val.1 = p} ↪
      {a // a ∈ (p (owner 1)).edges} := by
  let f (u : {u : VacuumPlanarTuple T e owner // u.val.1 = p}) :
      {a // a ∈ (p (owner 1)).edges} :=
    ⟨torusFirstStepSourceEdge (vacuumLiftedSourceEdge T e u.val.val.2 1),
      by
        have h := congrArg (fun v => (v (owner 1)).edges) u.property
        exact h ▸ u.val.property.1 1⟩
  refine ⟨f, fun u v h => ?_⟩
  have he := congrArg (fun a => a.val.1.1) h
  change (e 1).1 + (u.val.val.2 0).val = (e 1).1 + (v.val.val.2 0).val at he
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext (u.property.trans v.property.symm)
  funext i
  fin_cases i
  exact Subtype.ext (add_left_cancel he)

private theorem sum_allocation_le (T : RGTorusShape) {k : ℕ}
    (e : Fin 2 → CoefficientRgEdge) (p : Fin (k + 1) → TorusFirstTreesPlanarInput)
    (weight : ℝ≥0∞) :
    let mark (i : Fin (k + 1)) := if blackVertex (e 0).1 ∈ (p i).support then 1 else 0
    (∑' a : Fin 2 → Fin (k + 1),
      ∑' _ : {u : VacuumPlanarTuple T e a // u.val.1 = p}, weight) ≤
      weight * (∑ i, mark i) * (∏ i, (1 + ((p i).edges.card : ℝ≥0∞))) := by
  intro mark
  have hfibre (a : Fin 2 → Fin (k + 1)) :
      (∑' _ : {u : VacuumPlanarTuple T e a // u.val.1 = p}, weight) ≤
        weight * mark (a 0) * ((p (a 1)).edges.card : ℝ≥0∞) := by
    by_cases h : blackVertex (e 0).1 ∈ (p (a 0)).support
    · calc
        _ ≤ ∑' _ : {x // x ∈ (p (a 1)).edges}, weight :=
          ENNReal.tsum_comp_le_tsum_of_injective (vacuumPlanarTuple_imageEmbedding T e a p).injective _
        _ = _ := by simp [mark, h, nsmul_eq_mul, mul_comm]
    · have hEmpty (u : {u : VacuumPlanarTuple T e a // u.val.1 = p}) : False := by
        apply h
        have hinc : torusFirstStepSourceEdge (e 0) ∈ (p (a 0)).edges := by
          rw [← u.property]
          simpa [vacuumLiftedSourceEdge] using u.val.property.1 0
        exact ((p (a 0)).edges_spec hinc).2.2.1
      exact (ENNReal.tsum_eq_zero.mpr (fun u => (hEmpty u).elim)).le.trans bot_le
  calc
    _ ≤ ∑' a : Fin 2 → Fin (k + 1), weight * mark (a 0) * ((p (a 1)).edges.card : ℝ≥0∞) :=
      ENNReal.tsum_le_tsum hfibre
    _ = weight * (∑ i, mark i) * (∑ i, ((p i).edges.card : ℝ≥0∞)) := by
      rw [← (finTwoArrowEquiv (Fin (k + 1))).symm.tsum_eq, ENNReal.tsum_prod']
      change (∑' i : Fin (k+1), ∑' j : Fin (k+1),
        (weight * mark i) * ((p j).edges.card : ℝ≥0∞)) = _
      simp_rw [ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, tsum_fintype, tsum_fintype]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_prod_one_add _ _) bot_le

private theorem sum_tuple_allocations_le (T : RGTorusShape) (e : Fin 2 → CoefficientRgEdge)
    (k : ℕ) (w : (Fin (k+1) → TorusFirstTreesPlanarInput) → ℝ≥0∞) :
    (∑' a : Fin 2 → Fin (k+1), ∑' u : VacuumPlanarTuple T e a, w u.val.1) ≤
      ∑' p : Fin (k+1) → TorusFirstTreesPlanarInput,
        w p * (∑ i, if blackVertex (e 0).1 ∈ (p i).support then 1 else 0) *
          ∏ i, (1 + ((p i).edges.card : ℝ≥0∞)) := by
  have hf (a : Fin 2 → Fin (k+1)) :
      (∑' p : Fin (k+1) → TorusFirstTreesPlanarInput,
        ∑' _ : {u : VacuumPlanarTuple T e a // u.val.1 = p}, w p) =
      ∑' u : VacuumPlanarTuple T e a, w u.val.1 := by
    rw [← ENNReal.tsum_fiberwise (fun u : VacuumPlanarTuple T e a => w u.val.1)
      (fun u => u.val.1)]
    apply tsum_congr
    intro p
    exact tsum_congr fun u => congrArg w (Set.mem_singleton_iff.mp u.property).symm
  simp_rw [← hf]
  rw [ENNReal.tsum_comm]
  exact ENNReal.tsum_le_tsum (fun p => sum_allocation_le T e p (w p))

private theorem single_root_leg (x : HexVertex) (S : Finset HexVertex) :
    (∑ y ∈ S, if y = x then (1 : ℝ≥0∞) else 0) = if x ∈ S then 1 else 0 := by
  rw [Finset.sum_ite_eq']

/-- Roots the first source and pays for all images of the second source by
one edge-count reserve in the input activity. The premise is a bound on
the absolute history mass of a single specified tuple and allocation, with
the original logarithmic factorial. The conclusion sums across orders,
allocations, unrestricted planar tuples, relative images and histories. -/
theorem vacuumFullPlanarCutoff_mass_le_of_tupleBound
    (T : RGTorusShape) (e : Fin 2 → CoefficientRgEdge)
    (row : (Σ k, VacuumFullPlanarCutoffHistory T e k) → ℂ)
    (activity : TorusFirstTreesPlanarInput → ℝ≥0∞) (line : HexVertex → HexVertex → ℝ≥0∞)
    (hline : ∀ x y, line x y = line y x)
    (hrow : ∀ k (owner : Fin 2 → Fin (k + 1)) (u : VacuumPlanarTuple T e owner),
      (∑' h : VacuumBarePlanarHistory u.val.1, ENNReal.ofReal ‖row ⟨k, owner, u, h⟩‖) ≤
        firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support activity line u.val.1 /
          ((k + 1).factorial : ℝ≥0∞)) :
    let reserved (p : TorusFirstTreesPlanarInput) := activity p * (1 + (p.edges.card : ℝ≥0∞))
    (∑' i, ENNReal.ofReal ‖row i‖) ≤
      firstTreePatternSeries TorusFirstTreesPlanarInput.support reserved line (blackVertex (e 0).1) := by
  intro reserved
  let leg (x : HexVertex) : ℝ≥0∞ := if x = blackVertex (e 0).1 then 1 else 0
  let tree k (p : Fin (k + 1) → TorusFirstTreesPlanarInput) :=
    firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support activity line p
  let tree' k (p : Fin (k + 1) → TorusFirstTreesPlanarInput) :=
    firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support reserved line p
  have hreweight (k : ℕ) (p : Fin (k + 1) → TorusFirstTreesPlanarInput) :
      tree' k p = tree k p * ∏ i, (1 + ((p i).edges.card : ℝ≥0∞)) := by
    unfold tree tree' firstTreePatternTupleWeight firstTreePatternUnrootedTerm
    simp only [reserved, Finset.prod_mul_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro _ _
    ac_rfl
  have hmain := firstTreePatternMarkedSeries_eq_convolution
    TorusFirstTreesPlanarInput.support reserved line hline leg
  change _ = ∑' x, firstTreePatternSeries TorusFirstTreesPlanarInput.support reserved line x * leg x at hmain
  rw [tsum_eq_single (blackVertex (e 0).1) (fun x hx => by simp only [leg, ite_eq_right hx, mul_zero]),
    show leg (blackVertex (e 0).1) = 1 by simp only [leg, ite_true], mul_one] at hmain
  rw [← hmain, ENNReal.tsum_sigma']
  apply ENNReal.tsum_le_tsum
  intro k
  change (∑' i : VacuumFullPlanarCutoffHistory T e k, ENNReal.ofReal ‖row ⟨k, i⟩‖) ≤ _
  rw [ENNReal.tsum_sigma']
  have hsigma (a : Fin 2 → Fin (k+1)) :
      (∑' u : (Σ u : VacuumPlanarTuple T e a, VacuumBarePlanarHistory u.val.1),
        ENNReal.ofReal ‖row ⟨k, a, u⟩‖) =
      ∑' u : VacuumPlanarTuple T e a, ∑' h : VacuumBarePlanarHistory u.val.1,
        ENNReal.ofReal ‖row ⟨k, a, u, h⟩‖ := ENNReal.tsum_sigma' _
  simp_rw [hsigma]
  calc
    _ ≤ ∑' a : Fin 2 → Fin (k+1), ∑' u : VacuumPlanarTuple T e a,
        tree k u.val.1 / ((k+1).factorial : ℝ≥0∞) :=
      ENNReal.tsum_le_tsum (fun a => ENNReal.tsum_le_tsum (hrow k a))
    _ ≤ ∑' p : Fin (k+1) → TorusFirstTreesPlanarInput,
        (tree k p / ((k+1).factorial : ℝ≥0∞) *
          ∑ i, if blackVertex (e 0).1 ∈ (p i).support then 1 else 0) *
          ∏ i, (1 + ((p i).edges.card : ℝ≥0∞)) :=
      sum_tuple_allocations_le T e k (fun p => tree k p / ((k+1).factorial : ℝ≥0∞))
    _ = _ := by
      conv_rhs => rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
      apply tsum_congr
      intro p
      change _ = tree' k p * (∑ i, ∑ x ∈ (p i).support, leg x) * _
      rw [hreweight]
      simp only [leg, single_root_leg, div_eq_mul_inv]
      ac_rfl

end TiltedIsing.Impl.RG.Packet3

