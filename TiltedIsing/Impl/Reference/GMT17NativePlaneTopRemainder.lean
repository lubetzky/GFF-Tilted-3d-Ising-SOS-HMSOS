-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopDatumMass
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopRootedTreeSum
import Mathlib.Tactic

/-! # One-radius majorants for the two rooted top-shell probes

This applies the bare support-tree estimate to the actual top-shell
Wick data in (6.52). The external embedding is retained until its
finite multiplicity is charged to the field reserve.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Classical TiltedIsing.Impl.RG
open scoped ENNReal

private noncomputable def bareTuple (a R : ℝ) (M : Position → ℝ) {s : ℕ}
    (V : Fin (s + 1) → PlaneTopBareVertex) : ℝ≥0∞ :=
  firstTreePatternTupleWeight planeTopBareVertexSupport (planeTopBareVertexMass a R 1)
    (fun x y => ENNReal.ofReal (M (x.1 - y.1) + M (y.1 - x.1))) V *
    ∑ i, planeTopOriginMark (planeTopBareVertexSupport (V i))

private theorem bareTuple_reserve (a R : ℝ) (hR : 0 ≤ R) (M : Position → ℝ) {s : ℕ}
    (V : Fin (s + 1) → PlaneTopBareVertex) :
    (16 : ℝ≥0∞) ^ Fintype.card (PlaneSlot (fun i => (V i).1)) * bareTuple a R M V =
      bareTuple a (16 * R) M V := by
  let N := Fintype.card (PlaneSlot (fun i => (V i).1))
  have hN : Fintype.card (PlaneSlot (fun i => (V i).1)) = ∑ i, 2 * ((V i).1 + 1) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
  have hprod : (16 : ℝ≥0∞) ^ N * (∏ i, planeTopBareVertexMass a R 1 (V i)) =
      ∏ i, planeTopBareVertexMass a (16 * R) 1 (V i) := by
    rw [show N = ∑ i, 2 * ((V i).1 + 1) from hN,
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    unfold planeTopBareVertexMass
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), mul_pow]
    congr 1
    ring
  unfold bareTuple firstTreePatternTupleWeight firstTreePatternUnrootedTerm
  rw [← mul_assoc]
  refine congrArg (fun b => b * ∑ i, planeTopOriginMark (planeTopBareVertexSupport (V i))) ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T _
  rw [← mul_assoc, hprod]

private theorem external_count_le_reserve {s m : ℕ} (hm : m ≤ 1) (degree : Fin s → ℕ) :
    Fintype.card (Fin (2 * (m + 1)) ↪ PlaneSlot degree) ≤
      16 ^ Fintype.card (PlaneSlot degree) := by
  let N := Fintype.card (PlaneSlot degree)
  refine (planeTop_external_count_le degree (m := m)).trans ?_
  have hp : 2 * (m + 1) ≤ 4 := by omega
  calc
    N ^ (2 * (m + 1)) ≤ (2 ^ N) ^ (2 * (m + 1)) :=
      Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := N)).le _
    _ ≤ (2 ^ N) ^ 4 := Nat.pow_le_pow_right (by positivity) hp
    _ = 16 ^ N := by rw [← pow_mul, mul_comm N 4, pow_mul]; rfl

private theorem bareTuple_sum_external_le (a R : ℝ) (hR : 0 ≤ R) (M : Position → ℝ)
    {s m : ℕ} (hm : m ≤ 1) (V : Fin (s + 1) → PlaneTopBareVertex) :
    (∑' _e : Fin (2 * (m + 1)) ↪ PlaneSlot (fun i => (V i).1), bareTuple a R M V) ≤
      bareTuple a (16 * R) M V := by
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← bareTuple_reserve a R hR]
  refine mul_le_mul' ?_ le_rfl
  exact_mod_cast external_count_le_reserve hm (fun i => (V i).1)

private theorem bareTuple_origin_le {s m : ℕ} (D : PlaneWickDatum (s + 1) m)
    (w : Fin (2 * (m + 1)) → Leg) (hw : (w 0).1 = 0) :
    1 ≤ ∑ i, planeTopOriginMark (planeTopDatumSupport D w i) := by
  let j := (D.external 0).1
  let c := (w 0).2
  have hroot : (0, c) ∈ planeTopDatumSupport D w j := by
    refine Finset.mem_image.mpr ⟨(D.external 0).2, Finset.mem_univ _, ?_⟩
    rw [show (⟨j, (D.external 0).2⟩ : PlaneSlot D.degree) = D.external 0 from rfl,
      planeDatumLeg_external]
    exact Prod.ext hw rfl
  have hc : 1 ≤ planeTopOriginMark (planeTopDatumSupport D w j) := by
    unfold planeTopOriginMark
    have h := Finset.single_le_sum
      (f := fun γ : Fin 4 => if (0, γ) ∈ planeTopDatumSupport D w j then (1 : ℝ≥0∞) else 0)
      (fun _ _ => zero_le) (Finset.mem_univ c)
    rwa [ite_eq_left hroot] at h
  exact hc.trans (Finset.single_le_sum
    (f := fun i => planeTopOriginMark (planeTopDatumSupport D w i))
    (fun _ _ => zero_le) (Finset.mem_univ j))

private theorem wick_norm_le_bareTuple {ι : Type} {s m : ℕ} (a R : ℝ) (hR₀ : 0 ≤ R)
    (M : Position → ℝ) (leg : ι → Fin (2 * (m + 1)) → Leg)
    (wt : ι → ℂ) (x : ι) (D : PlaneWickDatum (s + 1) m) (hx : (leg x 0).1 = 0)
    (hd :
      ENNReal.ofReal ‖planeTopWeightedWickDatum a leg wt s (x, D)‖ ≤
        (((s + 1).factorial : ℝ≥0∞)⁻¹ * ∏ i, ENNReal.ofReal
          (R ^ (2 * (D.degree i + 1)) * planeTopSupportMoment (planeTopDatumSupport D (leg x) i) *
            ‖planeBare a (D.degree i) (fun j => planeDatumLeg D (leg x) ⟨i, j⟩)‖)) *
        ∑ T : {T : Finset (ForestPair (Fin (s + 1))) // T ∈ wickSpanningTrees},
          ∏ j : Fin s, firstTreeSupportEdge
            (fun x y : Leg => ENNReal.ofReal (M (x.1 - y.1) + M (y.1 - x.1)))
            (planeTopDatumSupport D (leg x) (firstTreeLabelledParent T j))
            (planeTopDatumSupport D (leg x) j.succ)) :
    let V := ((planeTopRestoredDatum_byWords (s + 1) m).symm (planeTopRestoreDatum leg (x, D))).1
    ENNReal.ofReal ‖planeTopWeightedWickDatum a leg wt s (x, D)‖ ≤
      bareTuple a R M V / ((s + 1).factorial : ℝ≥0∞) := by
  intro V
  have hS (i : Fin (s + 1)) : planeTopBareVertexSupport (V i) = planeTopDatumSupport D (leg x) i :=
    rfl
  have hM (i : Fin (s + 1)) :
      planeTopSupportMoment (planeTopDatumSupport D (leg x) i) ≤ planeBareWordMoment (V i).2 :=
    (hS i ▸ planeTopSupportMoment_image_le (V i).2)
  have hp (i : Fin (s + 1)) :
      ENNReal.ofReal (R ^ (2 * (D.degree i + 1)) *
        planeTopSupportMoment (planeTopDatumSupport D (leg x) i) *
        ‖planeBare a (D.degree i) (fun j => planeDatumLeg D (leg x) ⟨i, j⟩)‖) ≤
          planeTopBareVertexMass a R 1 (V i) := by
    apply ENNReal.ofReal_le_ofReal
    change _ ≤ R ^ (2 * (D.degree i + 1)) * planeBareWordMoment (V i).2 ^ 1 * _
    rw [pow_one]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM i)
      (pow_nonneg hR₀ _)) (norm_nonneg _)
  have hmark : 1 ≤ ∑ i, planeTopOriginMark (planeTopBareVertexSupport (V i)) := by
    simpa only [hS] using bareTuple_origin_le D (leg x) hx
  let trees := ∑ T : {T : Finset (ForestPair (Fin (s + 1))) // T ∈ wickSpanningTrees},
    ∏ j : Fin s, firstTreeSupportEdge
      (fun x y : Leg => ENNReal.ofReal (M (x.1 - y.1) + M (y.1 - x.1)))
      (planeTopDatumSupport D (leg x) (firstTreeLabelledParent T j))
      (planeTopDatumSupport D (leg x) j.succ)
  refine hd.trans ?_
  calc
    _ ≤ (((s + 1).factorial : ℝ≥0∞)⁻¹ * ∏ i, planeTopBareVertexMass a R 1 (V i)) * trees :=
      mul_le_mul' (mul_le_mul' le_rfl (Finset.prod_le_prod fun i _ => hp i)) le_rfl
    _ ≤ (((s + 1).factorial : ℝ≥0∞)⁻¹ * ∏ i, planeTopBareVertexMass a R 1 (V i)) *
        trees * ∑ i, planeTopOriginMark (planeTopBareVertexSupport (V i)) := by
      exact le_mul_of_one_le_right' hmark
    _ = _ := by
      simp only [bareTuple, firstTreePatternTupleWeight, firstTreePatternUnrootedTerm,
        ← Finset.mul_sum, hS, div_eq_mul_inv, trees]
      ac_rfl

private theorem bareProbe_sum_le {ι : Type} {s m : ℕ} (a R : ℝ) (hR₀ : 0 ≤ R)
    (M : Position → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hm : m ≤ 1) (leg : ι → Fin (2 * (m + 1)) → Leg) (wt : ι → ℂ)
    (hinj : Function.Injective leg)
    (horder : ∀ γ : Fin 4, planeTopRootedSupportOrder a (16 * R) 1 M (0, γ) s ≤
      ENNReal.ofReal (B * |bareCoordinate a| * (1 / 2 : ℝ) ^ s))
    (hd : ∀ x (D : PlaneWickDatum (s + 1) m),
      let V := ((planeTopRestoredDatum_byWords (s + 1) m).symm (planeTopRestoreDatum leg (x, D))).1
      ENNReal.ofReal ‖planeTopWeightedWickDatum a leg wt s (x, D)‖ ≤
        bareTuple a R M V / ((s + 1).factorial : ℝ≥0∞))
    (U : Finset (ι × PlaneWickDatum (s + 1) m)) :
    (∑ i ∈ U, ‖planeTopWeightedWickDatum a leg wt s i‖) ≤
      (4 * B) * |bareCoordinate a| * (1 / 2 : ℝ) ^ s := by
  let E := planeTopRestoredDatum_byWords (s + 1) m
  let f (i : ι × PlaneWickDatum (s + 1) m) := E.symm (planeTopRestoreDatum leg i)
  let mass (V : Fin (s + 1) → PlaneTopBareVertex) :=
    bareTuple a R M V / ((s + 1).factorial : ℝ≥0∞)
  have hm0 : 0 ≤ (4 * B) * |bareCoordinate a| * (1 / 2 : ℝ) ^ s := by positivity
  apply (ENNReal.ofReal_le_ofReal_iff hm0).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  calc
    _ ≤ ∑ i ∈ U, mass (f i).1 := by
      apply Finset.sum_le_sum
      rintro ⟨x, D⟩ _
      exact hd x D
    _ ≤ ∑' i, mass (f i).1 := ENNReal.sum_le_tsum _
    _ ≤ ∑' V, ∑' _e : Fin (2 * (m + 1)) ↪ PlaneSlot (fun i => (V i).1), mass V := by
      rw [← ENNReal.tsum_sigma]
      exact ENNReal.tsum_comp_le_tsum_of_injective
        (E.symm.injective.comp (planeTopRestoreDatum_injective leg hinj))
        (fun V => mass V.1)
    _ ≤ ∑' V, bareTuple a (16 * R) M V / ((s + 1).factorial : ℝ≥0∞) := by
      apply ENNReal.tsum_le_tsum
      intro V
      simp only [mass, div_eq_mul_inv, ENNReal.tsum_mul_right]
      exact mul_le_mul' (bareTuple_sum_external_le a R hR₀ M hm V) le_rfl
    _ = ∑ γ : Fin 4, planeTopRootedSupportOrder a (16 * R) 1 M (0, γ) s := by
      simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
      exact planeTopBareVertex_tree_originMass_eq a (16 * R) 1 M s
    _ ≤ ENNReal.ofReal ((4 * B) * |bareCoordinate a| * (1 / 2 : ℝ) ^ s) := by
      refine (Finset.sum_le_sum fun γ _ => horder γ).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change (4 : ℝ≥0∞) * _ = _
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      congr 1
      ring

/-- Both actual rooted probes have a geometric bound for finite
partial sums of the absolute mass of each insertion order. -/
theorem planeTopWeightedWickDatum_geometric :
    ∃ r B : ℝ, 0 < r ∧ 0 ≤ B ∧ ∀ a : ℝ, |bareCoordinate a| ≤ r →
      ∀ s : ℕ,
        (∀ U : Finset (Position × PlaneWickDatum (s + 1) 0),
          (∑ i ∈ U, ‖planeTopWeightedWickDatum a planeTopKineticProbe
            planeTopKineticWeight s i‖) ≤ B * |bareCoordinate a| * (1 / 2 : ℝ) ^ s) ∧
        (∀ U : Finset (PlaneTopQuarticProbe × PlaneWickDatum (s + 1) 1),
          (∑ i ∈ U, ‖planeTopWeightedWickDatum a planeTopQuarticProbe
            planeTopQuarticWeight s i‖) ≤ B * |bareCoordinate a| * (1 / 2 : ℝ) ^ s) := by
  obtain ⟨R, hR, M, hM, hM₀, hdatum⟩ := planeTopWeightedWickDatum_tree_bound_of_moment
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have h16R : 1 ≤ 16 * R := by linarith
  obtain ⟨r, B, hr, hB, horder⟩ := planeTopRootedSupportOrder_geometric (16 * R) h16R 1 M hM hM₀
  refine ⟨r, 4 * B, hr, by positivity, fun a ha s => ?_⟩
  have hbound {ι : Type} {m : ℕ} (hm : m ≤ 1) (leg : ι → Fin (2 * (m + 1)) → Leg)
      (wt : ι → ℂ) (hinj : Function.Injective leg) (hroot : ∀ x, (leg x 0).1 = 0)
      (hwt : ∀ x (D : PlaneWickDatum (s + 1) m),
        ‖wt x‖ ≤ planeTopSupportMoment (Finset.univ.biUnion (planeTopDatumSupport D (leg x))))
      (U : Finset (ι × PlaneWickDatum (s + 1) m)) :
      (∑ i ∈ U, ‖planeTopWeightedWickDatum a leg wt s i‖) ≤
        (4 * B) * |bareCoordinate a| * (1 / 2 : ℝ) ^ s := by
    apply bareProbe_sum_le (s := s) (m := m) a R hR₀ M B hB hm leg wt hinj
      (fun γ => horder a ha (0, γ) s) _ U
    intro x D
    exact wick_norm_le_bareTuple (s := s) (m := m) a R hR₀ M leg wt x D (hroot x)
      (hdatum (s := s) (m := m) a leg wt x D (hwt x D))
  constructor
  · exact hbound (ι := Position) (m := 0) (Nat.zero_le 1) planeTopKineticProbe planeTopKineticWeight
      planeTopKineticProbe_injective (fun _ => rfl) (planeTopKineticWeight_norm_le_support (s := s + 1))
  · exact hbound (ι := PlaneTopQuarticProbe) (m := 1) le_rfl planeTopQuarticProbe planeTopQuarticWeight
      planeTopQuarticProbe_injective (fun _ => rfl) (planeTopQuarticWeight_norm_le_support (s := s + 1))

/-- The rooted kinetic and quartic remainders are both summable at
one comparison radius in the bare coordinate. -/
theorem planeTopReadouts_has_summable_majorants :
    ∃ ρ : ℝ, 0 < ρ ∧
      Summable (fun i : PlaneTopReadoutDatum Position 0 =>
        ρ ^ (planeWickBarePower i.2.2 - 1) *
          ‖planeTopReadoutDatumCoeff planeTopKineticProbe planeTopKineticWeight i‖) ∧
      Summable (fun i : PlaneTopReadoutDatum PlaneTopQuarticProbe 1 =>
        ρ ^ (planeWickBarePower i.2.2 - 2) *
          ‖planeTopReadoutDatumCoeff planeTopQuarticProbe planeTopQuarticWeight i‖) := by
  obtain ⟨r, B, hr, hB, hmass⟩ := planeTopWeightedWickDatum_geometric
  let ρ := min r 1
  let a := plaquetteParameter ρ
  have hρ : 0 < ρ := lt_min hr zero_lt_one
  have hρ₁ : ρ ≤ 1 := min_le_right _ _
  have he : bareCoordinate a = ρ := bareCoordinate_plaquetteParameter
    (hρ₁.trans_lt (by norm_num))
  have ha : |bareCoordinate a| ≤ r := by rw [he, abs_of_pos hρ]; exact min_le_left ..
  have hv : 0 < bareCoordinate a := he.symm ▸ hρ
  have hq₀ : 0 ≤ (1 / 2 : ℝ) := by norm_num
  have hq₁ : (1 / 2 : ℝ) < 1 := by norm_num
  refine ⟨bareCoordinate a, hv, ?_, ?_⟩
  · exact planeTopReadout_majorant_of_orderMass planeTopKineticProbe planeTopKineticWeight 1
      (m := 0) (a := a) (B := B * |bareCoordinate a|) hv hq₀ hq₁
      planeTopKineticProbe_zero_of_lt
      (fun s U => (hmass a ha s).1 U)
  · exact planeTopReadout_majorant_of_orderMass planeTopQuarticProbe planeTopQuarticWeight 2
      (m := 1) (a := a) (B := B * |bareCoordinate a|) hv hq₀ hq₁
      planeTopQuarticProbe_zero_of_lt
      (fun s U => (hmass a ha s).2 U)

end TiltedIsing.Impl.Reference.GMT17Native
