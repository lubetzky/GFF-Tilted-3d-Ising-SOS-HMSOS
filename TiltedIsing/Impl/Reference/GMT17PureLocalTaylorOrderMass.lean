-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorAbsoluteOrders
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorMixedActivity
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorContractionBound
import Mathlib.Tactic

/-! # Rooted absolute order mass for the Taylor shell

The absolute input-order sum is taken on each support before the
rooted tree summation. This supplies the positive activity needed
for the endpoint-order majorant of GMT20 §6.4.1 and Appendix B.
-/

public section

open scoped ENNReal InnerProductSpace

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

variable {d : ℕ}

/-- The positive rooted estimate applies to the sum over all incoming orders
at fixed arity. The coefficients of `M` dominate the order mass on each input
support, so the same root and line constants can be used for every arity. -/
theorem tsum_pinned_siteMixedLogCoefficient_spatial_le (C : Matrix (Fin d) (Fin d) ℂ)
    (u v : Fin d → CorrectGramSpace) (hgram : ∀ s s', C s s' = ⟪u s, v s'⟫_ℂ) {γ : ℝ}
    (hu : ∀ s, ‖u s‖ ≤ γ) (hv : ∀ s, ‖v s‖ ≤ γ) (r : ℕ)
    (W : Fin (r+1) → ℕ → Algebra d) (M : Fin (r+1) → Algebra d)
    (hMeven : ∀ i U, (monomialBasis d).repr (M i) U ≠ 0 → Even U.card)
    (hM : ∀ i S, (∑' n, ENNReal.ofReal ‖(monomialBasis d).repr (W i n) S‖) ≤
      ENNReal.ofReal ‖(monomialBasis d).repr (M i) S‖)
    (sw : Finset (Fin (2*d)) → ℝ≥0∞) (ω : Fin (2*d) → Fin (2*d) → ℝ≥0∞)
    (hmono : ∀ V S : Finset (Fin (2*d)), V.Nonempty → V ⊆ S → sw V ≤ sw S)
    (hglue : ∀ (τ : Fin (r+1) → Finset (Fin (2*d)))
      (T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees})
      (x y : Fin r → Fin (2*d)), (∀ j, x j ∈ τ (firstTreeLabelledParent T j)) →
        (∀ j, y j ∈ τ j.succ) →
          sw (Finset.univ.biUnion τ) ≤ (∏ i, sw (τ i)) * ∏ j, ω (x j) (y j))
    {lam : ℝ} (hlam : 1 ≤ lam) {G δ : ℝ≥0∞} {a : ℝ} (ha : 0 < a)
    (hrow : ∀ g, (∑' g', 2 * genKernel C g g' * ω g g') ≤ G)
    (b : Finset (Fin (2*d)) → ℝ≥0∞) (A : Fin (r+1) → ℝ≥0∞)
    (hδ : ∀ g, (∑' S : {S : Finset (Fin (2*d)) // g ∈ S},
      b S.1 * rootedTreeExpWeight (ENNReal.ofReal a) S.1) ≤ δ)
    (hb : ∀ i S, ENNReal.ofReal (‖(monomialBasis d).repr (M i) S‖ *
        (lam + max 1 γ) ^ S.card) * sw S ≤ A i * b S)
    (g : Fin (2*d)) :
    (∑' n : Fin (r+1) → ℕ, ∑ V : Finset (Fin (2*d)),
      ENNReal.ofReal (‖(monomialBasis d).coord V (siteMixedLogCoefficient C
        (fun i => W i (n i)))‖ * (if g ∈ V then lam ^ V.card else 0)) * sw V) ≤
      (∏ i, A i) * (δ * (4 * (G * δ / ENNReal.ofReal a)) ^ r) := by
  classical
  let weight (V : Finset (Fin (2*d))) : ℝ := if g ∈ V then lam ^ V.card else 0
  have hweight V : 0 ≤ weight V := by
    dsimp [weight]
    split_ifs
    · exact pow_nonneg (zero_le_one.trans hlam) _
    · exact le_rfl
  let coefficient (τ : Fin (r+1) → Finset (Fin (2*d))) (V : Finset (Fin (2*d))) :=
    (monomialBasis d).coord V (gaussianCovarianceJointCumulant C
      (fun i => diagSub d (monomialBasis d (τ i))))
  let mass (τ : Fin (r+1) → Finset (Fin (2*d))) : ℝ :=
    ‖∏ i, (monomialBasis d).repr (M i) (τ i)‖
  let fac : ℝ := ((r+1).factorial : ℝ)⁻¹
  have hfac : 0 ≤ fac := by dsimp [fac]; positivity
  have hcoeff τ V : ‖(monomialBasis d).coord V (siteMixedLogCoefficient C
      (fun i => monomialBasis d (τ i)))‖ = fac * ‖coefficient τ V‖ := by
    simp [siteMixedLogCoefficient, coefficient, fac, norm_inv]
  have hmass (τ : Fin (r+1) → Finset (Fin (2*d))) :
      (∏ i, ∑' n, ENNReal.ofReal ‖(monomialBasis d).repr (W i n) (τ i)‖) ≤
        ENNReal.ofReal (mass τ) := by
    dsimp only [mass]
    rw [norm_prod, ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
    exact Finset.prod_le_prod fun i _ => hM i _
  have hcoord (V : Finset (Fin (2*d))) :
      (∑' n : Fin (r+1) → ℕ, ENNReal.ofReal ‖(monomialBasis d).coord V
        (siteMixedLogCoefficient C (fun i => W i (n i)))‖) ≤
      ∑ τ, ENNReal.ofReal (mass τ) * ENNReal.ofReal (fac * ‖coefficient τ V‖) := by
    refine (tsum_norm_siteMixedLogCoefficient_le_supportMass C W
      ((monomialBasis d).coord V)).trans ?_
    exact Finset.sum_le_sum fun τ _ => by rw [hcoeff]; exact mul_le_mul' (hmass τ) le_rfl
  change (∑' n : Fin (r+1) → ℕ, ∑ V : Finset (Fin (2*d)),
      ENNReal.ofReal (‖(monomialBasis d).coord V (siteMixedLogCoefficient C
        (fun i => W i (n i)))‖ * weight V) * sw V) ≤ _
  simp_rw [ENNReal.ofReal_mul (norm_nonneg _), mul_assoc]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  simp_rw [ENNReal.tsum_mul_right]
  refine (Finset.sum_le_sum fun V _ => mul_le_mul' (hcoord V) le_rfl).trans ?_
  calc
    _ = ENNReal.ofReal fac * ∑ τ : Fin (r+1) → Finset (Fin (2*d)),
        ∑ V : Finset (Fin (2*d)),
          ENNReal.ofReal (mass τ * ‖coefficient τ V‖ * weight V) * sw V := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Finset (Fin (2*d)))))]
      refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun V _ => ?_
      have hm : 0 ≤ mass τ := norm_nonneg _
      rw [ENNReal.ofReal_mul hfac, ENNReal.ofReal_mul (mul_nonneg hm (norm_nonneg _)),
        ENNReal.ofReal_mul hm]
      ac_rfl
    _ ≤ _ := by
      rw [show ENNReal.ofReal fac = ((r+1).factorial : ℝ≥0∞)⁻¹ by
        dsimp only [fac]
        rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]]
      exact pinned_siteMixedLogTupleMass_spatial_le C u v hgram hu hv r M hMeven
        sw ω hmono hglue hlam ha hrow b A hδ hb g

/-- The connected part of the order expansion groups all arities at least
two by positive endpoint degree. -/
@[expose] noncomputable def siteLogTotalOrderTail (C : Matrix (Fin d) (Fin d) ℂ)
    (W : ℕ → Algebra d) (m : ℕ) : Algebra d :=
  ∑ u ∈ (positiveIncomingOrdersOfDegree m).filter (fun u => u.1 ≠ 0),
    siteMixedLogCoefficient C (fun i => W (u.2 i))

private theorem pinnedWeightedActivity_sum_le {ι : Type*} (A : Finset ι)
    (Y : ι → Algebra d) (lam : ℝ) (hlam : 0 ≤ lam)
    (sw : Finset (Fin (2*d)) → ℝ≥0∞) (g : Fin (2*d)) :
    pinnedWeightedActivity lam sw (∑ u ∈ A, Y u) g ≤
      ∑ u ∈ A, pinnedWeightedActivity lam sw (Y u) g := by
  classical
  let w (V : Finset (Fin (2*d))) : ℝ := if g ∈ V then lam^V.card else 0
  let c (V : Finset (Fin (2*d))) := (monomialBasis d).coord V
  let m (V : Finset (Fin (2*d))) (Y : Algebra d) :=
    ENNReal.ofReal (‖c V Y‖ * w V) * sw V
  change ∑ V, m V (∑ u ∈ A, Y u) ≤ ∑ u ∈ A, ∑ V, m V (Y u)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun V _ => ?_
  have hw : 0 ≤ w V := by dsimp only [w]; split_ifs <;> positivity
  dsimp only [m]
  rw [map_sum, ← Finset.sum_mul]
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hw)) le_rfl).trans_eq ?_
  rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]

private theorem tsum_positiveIncomingOrders_degree_mass (G : PositiveIncomingOrders → ℝ≥0∞) :
    (∑' m, ∑ u ∈ positiveIncomingOrdersOfDegree m, G u) = ∑' u, G u := by
  classical
  have hfiber (m : ℕ) : (∑' u : PositiveIncomingOrders.degree ⁻¹' ({m} : Set ℕ), G u.1) =
      ∑ u ∈ positiveIncomingOrdersOfDegree m, G u := by
    have hmem (u : PositiveIncomingOrders) :
        u ∈ positiveIncomingOrdersOfDegree m ↔ u ∈ PositiveIncomingOrders.degree ⁻¹' {m} :=
      (mem_positiveIncomingOrdersOfDegree m u).trans Set.mem_singleton_iff.symm
    let : Fintype (PositiveIncomingOrders.degree ⁻¹' ({m} : Set ℕ)) := Fintype.ofFinset _ hmem
    rw [tsum_fintype]
    exact (Finset.sum_subtype _ hmem G).symm
  simpa only [hfiber] using ENNReal.tsum_fiberwise G PositiveIncomingOrders.degree

private theorem tsum_positiveIncomingOrders_tail_mass (F : PositiveIncomingOrders → ℝ≥0∞) :
    (∑' u : PositiveIncomingOrders, if u.1 = 0 then 0 else F u) =
      ∑' r : ℕ, ∑' n : Fin (r+2) → ℕ, F ⟨r+1,n⟩ := by
  rw [ENNReal.tsum_sigma']
  let H (r : ℕ) : ℝ≥0∞ := ∑' u : Fin (r+1) → ℕ, if r = 0 then 0 else F ⟨r,u⟩
  change (∑' r, H r) = _
  have h0 : H 0 = 0 := by simp only [H, ite_true, tsum_zero]
  rw [tsum_eq_zero_add' (f := H) ENNReal.summable, h0, zero_add]
  simp only [H, Nat.succ_ne_zero, ite_false]

/-- Grouping by total order can only decrease the summed positive
rooted activity. The linear term is excluded from the nonlinear sum. -/
theorem tsum_pinned_siteLogTotalOrderTail_le (C : Matrix (Fin d) (Fin d) ℂ)
    (W : ℕ → Algebra d) (lam : ℝ) (hlam : 0 ≤ lam)
    (sw : Finset (Fin (2*d)) → ℝ≥0∞) (g : Fin (2*d)) :
    (∑' m, pinnedWeightedActivity lam sw (siteLogTotalOrderTail C W m) g) ≤
    ∑' r : ℕ, ∑' n : Fin (r+2) → ℕ,
      pinnedWeightedActivity lam sw (siteMixedLogCoefficient C (fun i => W (n i))) g := by
  classical
  let F (u : PositiveIncomingOrders) := pinnedWeightedActivity lam sw
    (siteMixedLogCoefficient C (fun i => W (u.2 i))) g
  let G (u : PositiveIncomingOrders) := if u.1 = 0 then 0 else F u
  have hsum (m : ℕ) : pinnedWeightedActivity lam sw (siteLogTotalOrderTail C W m) g ≤
      ∑ u ∈ positiveIncomingOrdersOfDegree m, G u := by
    have h := pinnedWeightedActivity_sum_le
      ((positiveIncomingOrdersOfDegree m).filter (fun u => u.1 ≠ 0))
      (fun u => siteMixedLogCoefficient C (fun i => W (u.2 i))) lam hlam sw g
    change _ ≤ ∑ u ∈ (positiveIncomingOrdersOfDegree m).filter (fun u => u.1 ≠ 0), F u at h
    have he : (∑ u ∈ positiveIncomingOrdersOfDegree m, G u) =
        ∑ u ∈ (positiveIncomingOrdersOfDegree m).filter (fun u => u.1 ≠ 0), F u := by
      simp only [Finset.sum_filter, G, ne_eq, ite_not]
    rw [he]
    exact h
  refine (ENNReal.tsum_le_tsum hsum).trans_eq ?_
  rw [tsum_positiveIncomingOrders_degree_mass G]
  exact tsum_positiveIncomingOrders_tail_mass F

/-- The summed rooted nonlinear activity of the grouped orders is
controlled by the geometric connected-tree majorant of the incoming
absolute support mass. The factor at least linear in the line mass
makes this estimate quadratic in the rooted input activity. -/
theorem tsum_pinned_siteLogTotalOrderTail_spatial_le (C : Matrix (Fin d) (Fin d) ℂ)
    (u v : Fin d → CorrectGramSpace) (hgram : ∀ s s', C s s' = ⟪u s, v s'⟫_ℂ) {γ : ℝ}
    (hu : ∀ s, ‖u s‖ ≤ γ) (hv : ∀ s, ‖v s‖ ≤ γ)
    (W : ℕ → Algebra d) (M : Algebra d)
    (hMeven : ∀ U, (monomialBasis d).repr M U ≠ 0 → Even U.card)
    (hM : ∀ S, (∑' n, ENNReal.ofReal ‖(monomialBasis d).repr (W n) S‖) ≤
      ENNReal.ofReal ‖(monomialBasis d).repr M S‖)
    (sw : Finset (Fin (2*d)) → ℝ≥0∞) (ω : Fin (2*d) → Fin (2*d) → ℝ≥0∞)
    (hmono : ∀ V S : Finset (Fin (2*d)), V.Nonempty → V ⊆ S → sw V ≤ sw S)
    (hglue : ∀ (r : ℕ) (τ : Fin (r+1) → Finset (Fin (2*d)))
      (T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees})
      (x y : Fin r → Fin (2*d)), (∀ j, x j ∈ τ (firstTreeLabelledParent T j)) →
        (∀ j, y j ∈ τ j.succ) →
          sw (Finset.univ.biUnion τ) ≤ (∏ i, sw (τ i)) * ∏ j, ω (x j) (y j))
    {lam : ℝ} (hlam : 1 ≤ lam) {G δ : ℝ≥0∞} {a : ℝ} (ha : 0 < a)
    (hrow : ∀ g, (∑' g', 2 * genKernel C g g' * ω g g') ≤ G)
    (b : Finset (Fin (2*d)) → ℝ≥0∞)
    (hδ : ∀ g, (∑' S : {S : Finset (Fin (2*d)) // g ∈ S},
      b S.1 * rootedTreeExpWeight (ENNReal.ofReal a) S.1) ≤ δ)
    (hb : ∀ S, ENNReal.ofReal (‖(monomialBasis d).repr M S‖ *
        (lam + max 1 γ) ^ S.card) * sw S ≤ b S)
    (g : Fin (2*d)) :
    let q := 4 * (G * δ / ENNReal.ofReal a)
    (∑' m, pinnedWeightedActivity lam sw (siteLogTotalOrderTail C W m) g) ≤
      δ * (q * (1-q)⁻¹) := by
  dsimp only
  have horder := tsum_pinned_siteLogTotalOrderTail_le C W lam (zero_le_one.trans hlam) sw g
  refine horder.trans ((ENNReal.tsum_le_tsum
    (g := fun r : ℕ => δ * (4 * (G * δ / ENNReal.ofReal a))^(r+1))
    fun r => ?_).trans_eq ?_)
  · have h := tsum_pinned_siteMixedLogCoefficient_spatial_le C u v hgram hu hv (r+1)
      (fun _ => W) (fun _ => M) (fun _ => hMeven) (fun _ => hM)
      sw ω hmono (hglue (r+1)) hlam ha hrow b (fun _ => 1) hδ
      (fun _ S => by simpa only [one_mul] using hb S) g
    simpa only [pinnedWeightedActivity, Finset.prod_const_one, one_mul] using h
  · rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one]

end TiltedIsing.Impl.Reference.SiteCluster
