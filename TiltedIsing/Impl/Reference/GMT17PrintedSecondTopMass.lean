-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedTopRootedMass
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondTreeMoment
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopRemainder
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopBareMass
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-! # An all-degree moment bound for the native top successor

The exponential degree reserve is arbitrary. Its cost is paid at the
bare endpoints and shrinks the radius in the bare coordinate. The
external factorial pays for the ordering of the retained slots.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG
open scoped ENNReal

/-- Absolute mass of a top-shell datum, with an exponential reserve in
the retained degree and the spatial moment on all incoming vertices.
Both the outgoing slot factorial and the insertion factorial are kept. -/
noncomputable def topReservedMass (a b : ℝ) (p s d : ℕ)
    (i : RootedTopWord d × PlaneWickDatum (s + 1) d) : ℝ≥0∞ :=
  let S := planeTopDatumSupport i.2 i.1.val
  ENNReal.ofReal (b ^ (2 * (d + 1)) * planeTopSupportMoment (Finset.univ.biUnion S) ^ p) *
    ENNReal.ofReal ‖planeTopWeightedWickDatum a Subtype.val (fun _ => 1) s i‖

private noncomputable def momentTuple (a R : ℝ) (p : ℕ) (M : Position → ℝ) {s : ℕ}
    (V : Fin (s + 1) → PlaneTopBareVertex) : ℝ≥0∞ :=
  firstTreePatternTupleWeight planeTopBareVertexSupport (planeTopBareVertexMass a R p)
    (fun x y => ENNReal.ofReal (M (x.1 - y.1) + M (y.1 - x.1))) V *
    ∑ i, planeTopOriginMark (planeTopBareVertexSupport (V i))

private theorem momentTuple_reserve (a R H : ℝ) (hH : 0 ≤ H) (hR : 0 ≤ R)
    (p : ℕ) (M : Position → ℝ) {s : ℕ} (V : Fin (s + 1) → PlaneTopBareVertex) :
    ENNReal.ofReal (H ^ Fintype.card (PlaneSlot (fun i => (V i).1))) *
      momentTuple a R p M V = momentTuple a (H * R) p M V := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, ← Finset.prod_pow_eq_pow_sum]
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => pow_nonneg hH _)]
  have hm (i : Fin (s + 1)) :
      ENNReal.ofReal (H ^ (2 * ((V i).1 + 1))) * planeTopBareVertexMass a R p (V i) =
        planeTopBareVertexMass a (H * R) p (V i) := by
    unfold planeTopBareVertexMass
    rw [← ENNReal.ofReal_mul (pow_nonneg hH _), mul_pow]
    congr 1
    ring
  unfold momentTuple firstTreePatternTupleWeight firstTreePatternUnrootedTerm
  rw [← mul_assoc]
  refine congrArg (fun x => x * ∑ i, planeTopOriginMark (planeTopBareVertexSupport (V i))) ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T _
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  simp only [hm]

private theorem topWick_norm_with_factorials (a : ℝ) {s d : ℕ}
    (w : RootedTopWord d) (D : PlaneWickDatum (s + 1) d) :
    ENNReal.ofReal ‖planeTopWeightedWickDatum a Subtype.val (fun _ => 1) s (w, D)‖ ≤
      ((s + 1).factorial : ℝ≥0∞)⁻¹ * ((2 * (d + 1)).factorial : ℝ≥0∞)⁻¹ *
        ENNReal.ofReal ‖planeConnectedPfaffian (planeCovariance 0 0) D w.val‖ *
        ∏ i, ENNReal.ofReal
          ‖planeBare a (D.degree i) (fun j => planeDatumLeg D w.val ⟨i, j⟩)‖ := by
  rw [planeTopWeightedWickDatum, planeRatio_bare, planePrepared_bare]
  unfold planeWickTerm
  split_ifs
  · simp
  · have hsign : ‖planeExternalSign D‖ = 1 := by unfold planeExternalSign; simp
    simp only [norm_mul, norm_inv, norm_prod, Complex.norm_natCast, norm_fermiPhase_eq_one,
      norm_one, inv_one, Finset.prod_const_one, hsign, mul_one, one_mul]
    simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ ((s + 1).factorial : ℝ)⁻¹),
      ENNReal.ofReal_mul (by positivity : 0 ≤ ((2 * (d + 1)).factorial : ℝ)⁻¹),
      ENNReal.ofReal_inv_of_pos (by positivity : 0 < ((s + 1).factorial : ℝ)),
      ENNReal.ofReal_inv_of_pos (by positivity : 0 < ((2 * (d + 1)).factorial : ℝ)),
      ENNReal.ofReal_natCast,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _),
      ENNReal.ofReal_mul (norm_nonneg _), mul_assoc]
    rfl

private theorem topReservedMass_sum_embeddings_le (a b R : ℝ) (hb : 1 ≤ b) (hR : 0 ≤ R)
    (p s d : ℕ) (M : Position → ℝ) (V : Fin (s + 1) → PlaneTopBareVertex) :
    let n := 2 * (d + 1)
    (∑' _e : Fin n ↪ PlaneSlot (fun i => (V i).1),
      ENNReal.ofReal (b ^ n) * ((n.factorial : ℝ≥0∞)⁻¹ *
        (momentTuple a R p M V / ((s + 1).factorial : ℝ≥0∞)))) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ n) *
        (momentTuple a ((4 * b) * R) p M V / ((s + 1).factorial : ℝ≥0∞)) := by
  intro n
  let N := Fintype.card (PlaneSlot (fun i => (V i).1))
  by_cases h : Nonempty (Fin n ↪ PlaneSlot (fun i => (V i).1))
  · let e := h.some
    have hn : n ≤ N := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective e e.injective
    have he : Fintype.card (Fin n ↪ PlaneSlot (fun i => (V i).1)) ≤ n.factorial * 2 ^ N := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have he' : (Fintype.card (Fin n ↪ PlaneSlot (fun i => (V i).1)) : ℝ≥0∞) ≤
        (n.factorial : ℝ≥0∞) * (2 : ℝ≥0∞) ^ N := by exact_mod_cast he
    refine (mul_le_mul' he' le_rfl).trans ?_
    have hfn : (n.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hft : (n.factorial : ℝ≥0∞) ≠ ⊤ := by simp
    calc
      _ = (2 : ℝ≥0∞) ^ N * ENNReal.ofReal (b ^ n) *
          (momentTuple a R p M V / ((s + 1).factorial : ℝ≥0∞)) := by
        push_cast
        rw [show ((n.factorial : ℝ≥0∞) * (2 : ℝ≥0∞) ^ N) *
            (ENNReal.ofReal (b ^ n) * ((n.factorial : ℝ≥0∞)⁻¹ *
              (momentTuple a R p M V / ((s + 1).factorial : ℝ≥0∞)))) =
            ((n.factorial : ℝ≥0∞) * (n.factorial : ℝ≥0∞)⁻¹) *
              ((2 : ℝ≥0∞) ^ N * ENNReal.ofReal (b ^ n) *
                (momentTuple a R p M V / ((s + 1).factorial : ℝ≥0∞))) by ac_rfl,
          ENNReal.mul_inv_cancel hfn hft, one_mul]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ N * ((2 * b) ^ N * (1 / 2 : ℝ) ^ n)) *
          (momentTuple a R p M V / ((s + 1).factorial : ℝ≥0∞)) := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ N),
          ENNReal.ofReal_pow (by norm_num : 0 ≤ (2 : ℝ)), ENNReal.ofReal_ofNat]
        refine mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)) le_rfl
        calc
          b ^ n = (2 * b) ^ n * (1 / 2 : ℝ) ^ n := by rw [← mul_pow]; congr 1; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by linarith) hn) (by positivity)
      _ = _ := by
        rw [← mul_assoc, ← mul_pow,
          show (2 : ℝ) * (2 * b) = 4 * b by ring,
          ENNReal.ofReal_mul (by positivity : 0 ≤ (4 * b) ^ N)]
        simp only [div_eq_mul_inv]
        rw [mul_comm (ENNReal.ofReal ((4 * b) ^ N)), mul_assoc, ← mul_assoc
          (ENNReal.ofReal ((4 * b) ^ N)), momentTuple_reserve a R (4 * b) (by positivity) hR]
  · let := not_nonempty_iff.mp h
    simp

private theorem topReservedMass_order_le_of_tree_bound
    {a b R : ℝ} (hb : 1 ≤ b) (hR : 1 ≤ R)
    (p s d : ℕ) (M : Position → ℝ)
    (ht : ∀ (D : PlaneWickDatum (s + 1) d) (w : Fin (2 * (d + 1)) → Leg),
      Function.Injective (fun a : PlaneSlot D.degree => (a.1, planeDatumLeg D w a)) →
      let S := planeTopDatumSupport D w
      ENNReal.ofReal ‖planeConnectedPfaffian (planeCovariance 0 0) D w‖ *
          ENNReal.ofReal (planeTopSupportMoment (Finset.univ.biUnion S) ^ p) ≤
        ENNReal.ofReal (R ^ Fintype.card (PlaneSlot D.degree)) *
          (∏ i, ENNReal.ofReal (planeTopSupportMoment (S i) ^ p)) *
          ∑ T : {T : Finset (ForestPair (Fin (s + 1))) // T ∈ wickSpanningTrees},
            ∏ k : Fin s, firstTreeSupportEdge
              (fun x y => ENNReal.ofReal (M (x.1 - y.1) + M (y.1 - x.1)))
              (S (firstTreeLabelledParent T k)) (S k.succ)) :
    (∑' i : RootedTopWord d × PlaneWickDatum (s + 1) d, topReservedMass a b p s d i) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (2 * (d + 1))) *
        ∑ γ : Fin 4, planeTopRootedSupportOrder a ((4 * b) * R) p M (0, γ) s := by
  let E := planeTopRestoredDatum_byWords (s + 1) d
  let f (i : RootedTopWord d × PlaneWickDatum (s + 1) d) :=
    E.symm (planeTopRestoreDatum Subtype.val i)
  let n := 2 * (d + 1)
  let mass (V : Fin (s + 1) → PlaneTopBareVertex) :=
    ENNReal.ofReal (b ^ n) * ((n.factorial : ℝ≥0∞)⁻¹ *
      (momentTuple a R p M V / ((s + 1).factorial : ℝ≥0∞)))
  have hbound (i : RootedTopWord d × PlaneWickDatum (s + 1) d) :
      topReservedMass a b p s d i ≤ mass (f i).1 := by
    obtain ⟨w, D⟩ := i
    let S := planeTopDatumSupport D w.val
    let U := Finset.univ.biUnion S
    let c (i : Fin (s + 1)) :=
      ‖planeBare a (D.degree i) (fun j => planeDatumLeg D w.val ⟨i, j⟩)‖
    let V := (f (w, D)).1
    by_cases hW : ∃ i, planeBare a (D.degree i) (fun j => planeDatumLeg D w.val ⟨i, j⟩) = 0
    · obtain ⟨i, hi⟩ := hW
      have hz : ∏ j, ENNReal.ofReal (c j) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [c, hi]
      have hzero : ENNReal.ofReal ‖planeTopWeightedWickDatum a Subtype.val (fun _ => 1) s (w, D)‖ = 0 := by
        apply le_antisymm _ bot_le
        have hF := topWick_norm_with_factorials a w D
        change _ ≤ _ * ∏ j, ENNReal.ofReal (c j) at hF
        simpa only [hz, mul_zero, bot_eq_zero] using hF
      simp [topReservedMass, hzero]
    · push_neg at hW
      have hinj : Function.Injective (fun t : PlaneSlot D.degree => (t.1, planeDatumLeg D w.val t)) := by
        rintro ⟨i, x⟩ ⟨j, y⟩ hxy
        have hij : i = j := congrArg Prod.fst hxy
        subst j
        have hu : planeBareUnit (D.degree i) (fun j => planeDatumLeg D w.val ⟨i, j⟩) ≠ 0 :=
          right_ne_zero_of_mul (planeBare_eq_coordinate_pow_mul a _ _ ▸ hW i)
        have he := planeBareUnit_injective_positions hu (congrArg (fun z => z.2.1) hxy)
        subst y
        rfl
      have hP := ht D w.val hinj
      have hprod (i : Fin (s + 1)) :
          ENNReal.ofReal (R ^ (2 * (D.degree i + 1))) *
              ENNReal.ofReal (planeTopSupportMoment (S i) ^ p) * ENNReal.ofReal (c i) ≤
            planeTopBareVertexMass a R p (V i) := by
        rw [← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by unfold planeTopSupportMoment; positivity)]
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_left₀ (by unfold planeTopSupportMoment; positivity)
          (planeTopSupportMoment_image_le (V i).2) _
      have hRprod : ENNReal.ofReal (R ^ Fintype.card (PlaneSlot D.degree)) =
          ∏ i, ENNReal.ofReal (R ^ (2 * (D.degree i + 1))) := by
        rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => pow_nonneg (zero_le_one.trans hR) _),
          Finset.prod_pow_eq_pow_sum, Fintype.card_sigma]
        simp only [Fintype.card_fin]
      rw [hRprod] at hP
      let Tmass := ∑ T : {T : Finset (ForestPair (Fin (s + 1))) // T ∈ wickSpanningTrees},
        ∏ k : Fin s, firstTreeSupportEdge
          (fun x y => ENNReal.ofReal (M (x.1 - y.1) + M (y.1 - x.1)))
          (S (firstTreeLabelledParent T k)) (S k.succ)
      let F := ((s + 1).factorial : ℝ≥0∞)⁻¹ * (n.factorial : ℝ≥0∞)⁻¹
      let W := ENNReal.ofReal (b ^ n)
      let P := ENNReal.ofReal ‖planeConnectedPfaffian (planeCovariance 0 0) D w.val‖
      let Q := ENNReal.ofReal (planeTopSupportMoment U ^ p)
      have hMark : 1 ≤ ∑ i, planeTopOriginMark (S i) := bareTuple_origin_le D w.val w.property
      change P * Q ≤ (_ * _) * Tmass at hP
      change ENNReal.ofReal (b ^ n * planeTopSupportMoment U ^ p) * _ ≤ _
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ b ^ n)]
      calc
        _ ≤ (W * Q) * (F * P * ∏ i, ENNReal.ofReal (c i)) :=
          mul_le_mul' le_rfl (topWick_norm_with_factorials a w D)
        _ = W * F * ((P * Q) * ∏ i, ENNReal.ofReal (c i)) := by ac_rfl
        _ ≤ W * F * ((((∏ i, ENNReal.ofReal (R ^ (2 * (D.degree i + 1)))) *
            (∏ i, ENNReal.ofReal (planeTopSupportMoment (S i) ^ p))) *
              Tmass) * (∏ i, ENNReal.ofReal (c i))) :=
          mul_le_mul' le_rfl (mul_le_mul' hP le_rfl)
        _ = W * F * ((∏ i, ENNReal.ofReal (R ^ (2 * (D.degree i + 1))) *
            ENNReal.ofReal (planeTopSupportMoment (S i) ^ p) * ENNReal.ofReal (c i)) *
              Tmass) := by
          simp only [Finset.prod_mul_distrib]
          ac_rfl
        _ ≤ W * F * ((∏ i, planeTopBareVertexMass a R p (V i)) * Tmass) :=
          mul_le_mul' le_rfl (mul_le_mul' (Finset.prod_le_prod fun i _ => hprod i) le_rfl)
        _ ≤ W * F * ((∏ i, planeTopBareVertexMass a R p (V i)) * Tmass) *
            ∑ i, planeTopOriginMark (S i) := le_mul_of_one_le_right' hMark
        _ = mass V := by
          simp only [mass, momentTuple, firstTreePatternTupleWeight, firstTreePatternUnrootedTerm,
            ← Finset.mul_sum, div_eq_mul_inv, F, W, Tmass,
            show ∀ i, planeTopBareVertexSupport (V i) = S i from fun _ => rfl]
          ac_rfl
  calc
    _ ≤ ∑' i, mass (f i).1 := ENNReal.tsum_le_tsum hbound
    _ ≤ ∑' V, ∑' _e : Fin n ↪ PlaneSlot (fun i => (V i).1), mass V := by
      rw [← ENNReal.tsum_sigma]
      exact ENNReal.tsum_comp_le_tsum_of_injective
        (E.symm.injective.comp (planeTopRestoreDatum_injective Subtype.val Subtype.val_injective))
        (fun V => mass V.1)
    _ ≤ ∑' V, ENNReal.ofReal ((1 / 2 : ℝ) ^ n) *
        (momentTuple a ((4 * b) * R) p M V / ((s + 1).factorial : ℝ≥0∞)) :=
      ENNReal.tsum_le_tsum fun V => topReservedMass_sum_embeddings_le a b R hb (by linarith) p s d M V
    _ = _ := by
      simp only [ENNReal.tsum_mul_left, momentTuple, div_eq_mul_inv, ENNReal.tsum_mul_right]
      apply congrArg (ENNReal.ofReal ((1 / 2 : ℝ) ^ n) * ·)
      exact planeTopBareVertex_tree_originMass_eq a ((4 * b) * R) p M s

/-- One activity interval pays for all insertion counts and all output
degrees of the top fast expansion. The bound holds for every fixed
degree reserve and moment on the union, including fully contracted
sites. The factors `(1/2)^s` and `(1/2)^(2*(d+1))` make both sums finite. -/
theorem topReservedMass_order_le (b : ℝ) (hb : 1 ≤ b) (p : ℕ) :
    ∃ r B : ℝ, 0 < r ∧ 0 ≤ B ∧ ∀ (a : ℝ), |bareCoordinate a| ≤ r →
      ∀ s d : ℕ,
        (∑' i, topReservedMass a b p s d i) ≤
          ENNReal.ofReal (B * |bareCoordinate a| *
            (1 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ (2 * (d + 1))) := by
  obtain ⟨R, hR, M, hM, hM₀, ht⟩ :=
    planeConnectedPfaffian_powerMoment_tree_bound 0 p (ρ := 0) le_rfl zero_lt_one
  have hR' : 1 ≤ (4 * b) * R := by
    exact one_le_mul_of_one_le_of_one_le (by linarith) hR
  obtain ⟨r, B, hr, hB, horder⟩ :=
    planeTopRootedSupportOrder_geometric ((4 * b) * R) hR' p M hM hM₀
  refine ⟨r, 4 * B, hr, by positivity, fun a ha s d => ?_⟩
  refine (topReservedMass_order_le_of_tree_bound hb hR p s d M
    (fun D w h => ht 0 (by simp) D w h)).trans ?_
  refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun c _ => horder a ha (0, c) s)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change ENNReal.ofReal _ * ((4 : ℝ≥0∞) * ENNReal.ofReal _) = ENNReal.ofReal _
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
