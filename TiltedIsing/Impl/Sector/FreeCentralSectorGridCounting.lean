-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorDeletedQuadrature

/-! # Counting shifted reciprocal-grid points near the free zeros -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge
open scoped Classical

noncomputable section

/-- The real period map before taking the boundary character. -/
def freeSectorPeriodCoordinates (T : RGTorusShape) : (ℝ × ℝ) →+ (ℝ × ℝ) where
  toFun k := ((T.basis.a : ℝ) * k.1 - (T.basis.c : ℝ) * k.2,
    (T.basis.b : ℝ) * k.1 - (T.basis.d : ℝ) * k.2)
  map_zero' := by simp
  map_add' x y := by apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

theorem freeSectorPeriodCoordinates_character (T : RGTorusShape) (k : ℝ × ℝ) :
    freeSectorMomentumPoint (freeSectorPeriodCoordinates T k) =
      freeSectorMomentumCharacter T k := rfl

theorem freeSectorReciprocalShift_periodCoordinates (T : RGTorusShape) (k : ℝ × ℝ) :
    freeSectorReciprocalShift T (freeSectorPeriodCoordinates T k) = k := by
  let B := T.basis
  apply Prod.ext
  · change B.i₁₁ * ((B.a : ℝ) * k.1 - (B.c : ℝ) * k.2) +
        B.i₂₁ * ((B.b : ℝ) * k.1 - (B.d : ℝ) * k.2) = k.1
    linear_combination k.1 * B.left₁₁ - k.2 * B.left₂₁
  · change -(B.i₁₂ * ((B.a : ℝ) * k.1 - (B.c : ℝ) * k.2) +
        B.i₂₂ * ((B.b : ℝ) * k.1 - (B.d : ℝ) * k.2)) = k.2
    linear_combination -(k.1 * B.left₁₂) + k.2 * B.left₂₂

/-- In the max norm the real period map has norm at most (2\max(1,H)N). -/
theorem freeSectorPeriodCoordinates_norm_le (T : RGTorusShape) (H : ℝ)
    (hshape : rgTorusShapeNorm T ≤ H) (k : ℝ × ℝ) :
    ‖freeSectorPeriodCoordinates T k‖ ≤ 2 * max 1 H * (T.scale : ℝ) * ‖k‖ := by
  let n : ℝ := T.scale
  let B := T.basis
  let G := max 1 H
  have hn : 0 < n := by
    change 0 < (T.scale : ℝ)
    exact_mod_cast T.scale.pos
  have hG : 0 ≤ G := zero_le_one.trans (le_max_left _ _)
  have hF : rgMatrixFrobenius ((B.a : ℝ) / n) ((B.b : ℝ) / n)
      ((B.c : ℝ) / n) ((B.d : ℝ) / n) ≤ G := by
    have h := hshape.trans (le_max_right 1 H)
    unfold rgTorusShapeNorm at h
    exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans h
  obtain ⟨ha, hb, hc, hd⟩ := abs_le_rgMatrixFrobenius ((B.a : ℝ) / n) ((B.b : ℝ) / n)
    ((B.c : ℝ) / n) ((B.d : ℝ) / n)
  have hbound (a : ℝ) (h : |a / n| ≤ G) : |a| ≤ G * n := by
    rw [abs_div, abs_of_pos hn] at h
    exact (div_le_iff₀ hn).mp h
  have hpair (a b : ℝ) (ha : |a| ≤ G * n) (hb : |b| ≤ G * n) :
      |a * k.1 - b * k.2| ≤ 2 * G * n * ‖k‖ := by
    have h₁ : |k.1| ≤ ‖k‖ := norm_fst_le k
    have h₂ : |k.2| ≤ ‖k‖ := norm_snd_le k
    calc
      _ ≤ |a * k.1| + |b * k.2| := abs_sub _ _
      _ ≤ G * n * ‖k‖ + G * n * ‖k‖ := by
        simp only [abs_mul]
        exact add_le_add (mul_le_mul ha h₁ (abs_nonneg _) (mul_nonneg hG hn.le))
          (mul_le_mul hb h₂ (abs_nonneg _) (mul_nonneg hG hn.le))
      _ = _ := by ring
  exact norm_prod_le_iff.mpr
    ⟨hpair _ _ (hbound _ (ha.trans hF)) (hbound _ (hc.trans hF)),
      hpair _ _ (hbound _ (hb.trans hF)) (hbound _ (hd.trans hF))⟩

/-- A lifted ball of radius `r / T.scale` contains at most the number of
integer pairs in the corresponding box in period coordinates. -/
theorem freeSector_grid_card_le_integerBox (H r : ℝ) (T : RGTorusShape)
    (hshape : rgTorusShapeNorm T ≤ H) (θ : Circle × Circle) (p : ℝ × ℝ)
    (S : Finset (Circle × Circle)) (hS : S ⊆ freeSectorCharacterGrid T θ)
    (h : ∀ z ∈ S, ∃ k : ℝ × ℝ, freeSectorMomentumPoint k = z ∧ ‖k - p‖ ≤ r / (T.scale : ℝ))
    (L : ℕ) (hL : (2 * max 1 H * r + Real.pi) / (2 * Real.pi) ≤ (L : ℝ)) :
    S.card ≤ (2 * L + 1) ^ 2 := by
  let D := 2 * max 1 H * r + Real.pi
  let I := Finset.Icc (-(L : ℤ)) (L : ℤ)
  have hcard : (I ×ˢ I).card = (2 * L + 1) ^ 2 := by
    have hi : I.card = 2 * L + 1 := by
      rw [show I = Finset.Icc (-(L : ℤ)) (L : ℤ) from rfl, Int.card_Icc]
      omega
    rw [Finset.card_product, hi, sq]
  rw [← hcard]
  let P := freeSectorPeriodCoordinates T
  let u := freeSectorPrincipalAngles (θ / freeSectorMomentumCharacter T p)
  have hlift (z : ↥S) :
      ∃ k : ℝ × ℝ, freeSectorMomentumPoint k = z.1 ∧ ‖k - p‖ ≤ r / (T.scale : ℝ) ∧
        ∃ q : ℤ × ℤ, P (k - p) = u + ((q.1 : ℝ) * (2 * Real.pi), (q.2 : ℝ) * (2 * Real.pi)) := by
    obtain ⟨k, hk, hkdist⟩ := h z.1 z.2
    have hgrid := mem_freeSectorCharacterGrid.mp (hS z.2)
    rw [← hk, freeSectorPeriodCharacter_momentumPoint,
      ← freeSectorPeriodCoordinates_character] at hgrid
    have hdiff : freeSectorMomentumPoint (P (k - p)) =
        θ / freeSectorMomentumCharacter T p := by
      rw [map_sub]
      have hexp (x y : ℝ × ℝ) :
          freeSectorMomentumPoint (x - y) = freeSectorMomentumPoint x / freeSectorMomentumPoint y :=
        Prod.ext (Circle.exp_sub _ _) (Circle.exp_sub _ _)
      rw [hexp, hgrid]
      rfl
    rw [← freeSectorMomentumPoint_principalAngles (θ / freeSectorMomentumCharacter T p)] at hdiff
    change freeSectorMomentumPoint (P (k - p)) = freeSectorMomentumPoint u at hdiff
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (congrArg Prod.fst hdiff)
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp (congrArg Prod.snd hdiff)
    exact ⟨k, hk, hkdist, (m, n), Prod.ext hm hn⟩
  choose k hk hkdist q hq using hlift
  have hn : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hG : 0 ≤ max 1 H := zero_le_one.trans (le_max_left _ _)
  have hbox (z : ↥S) : q z ∈ I ×ˢ I := by
    have hb := freeSectorPeriodCoordinates_norm_le T H hshape (k z - p)
    have hN : ‖P (k z - p)‖ ≤ 2 * max 1 H * r := by
      refine hb.trans ((mul_le_mul_of_nonneg_left (hkdist z) (by positivity)).trans_eq ?_)
      field_simp
    have hu : ‖u‖ ≤ Real.pi :=
      norm_prod_le_iff.mpr ⟨Complex.abs_arg_le_pi _, Complex.abs_arg_le_pi _⟩
    have hdiff : ‖P (k z - p) - u‖ ≤ D := (norm_sub_le _ _).trans (add_le_add hN hu)
    have hp : P (k z - p) - u =
        (((q z).1 : ℝ) * (2 * Real.pi), ((q z).2 : ℝ) * (2 * Real.pi)) := by
      rw [hq, add_sub_cancel_left]
    rw [hp] at hdiff
    obtain ⟨h₁, h₂⟩ := norm_prod_le_iff.mp hdiff
    have hI (j : ℤ) (h : ‖(j : ℝ) * (2 * Real.pi)‖ ≤ D) : j ∈ I := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h
      have hj := ((le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr h).trans hL
      obtain ⟨hlo, hhi⟩ := abs_le.mp hj
      apply Finset.mem_Icc.mpr
      exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
    exact Finset.mem_product.mpr ⟨hI _ h₁, hI _ h₂⟩
  rw [← Fintype.card_coe S, ← Fintype.card_coe (I ×ˢ I)]
  apply Fintype.card_le_of_injective (fun z : ↥S => (⟨q z, hbox z⟩ : ↥(I ×ˢ I)))
  intro z w hqw
  have heq : q z = q w := congrArg Subtype.val hqw
  have hP : P (k z - p) = P (k w - p) := by rw [hq, hq, heq]
  have hkw : k z - p = k w - p := by
    simpa only [P, freeSectorReciprocalShift_periodCoordinates] using
      congrArg (freeSectorReciprocalShift T) hP
  exact Subtype.ext ((hk z).symm.trans ((congrArg freeSectorMomentumPoint (sub_left_inj.mp hkw)).trans (hk w)))

/-- Statement — the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]. A fixed shape bound and an
inverse-scale radius give a uniform bound before the torus, twist and
reference point are chosen. -/
theorem freeSector_grid_card_le_of_lifts (H r : ℝ) :
    ∃ C : ℕ, ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
      ∀ (θ : Circle × Circle) (p : ℝ × ℝ) (S : Finset (Circle × Circle)),
        S ⊆ freeSectorCharacterGrid T θ →
        (∀ z ∈ S, ∃ k : ℝ × ℝ, freeSectorMomentumPoint k = z ∧ ‖k - p‖ ≤ r / (T.scale : ℝ)) →
          S.card ≤ C := by
  obtain ⟨L, hL⟩ := exists_nat_gt ((2 * max 1 H * r + Real.pi) / (2 * Real.pi))
  exact ⟨(2 * L + 1) ^ 2, fun T hshape θ p S hS h =>
    freeSector_grid_card_le_integerBox H r T hshape θ p S hS h L hL.le⟩

/-- The union of the two inverse-scale regions has uniformly bounded size. -/
theorem freeSectorNearGrid_card_le (H : ℝ) :
    ∃ C : ℕ, ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
      ∀ (ρ : OpenDensitySimplex) (θ : Circle × Circle), (freeSectorNearGrid T ρ θ H).card ≤ C := by
  let r := 4 * max 1 H * Real.pi
  obtain ⟨C, hC⟩ := freeSector_grid_card_le_of_lifts H r
  refine ⟨C + C, ?_⟩
  intro T hshape ρ θ
  let G := freeSectorCharacterGrid T θ
  let S (p : ℝ × ℝ) := G.filter fun z =>
    ∃ k : ℝ × ℝ, freeSectorMomentumPoint k = z ∧ ‖k - p‖ ≤ r / (T.scale : ℝ)
  let p := freeFermiMomentum ρ
  have hU : freeSectorNearGrid T ρ θ H ⊆ S p ∪ S (-p) := by
    intro z hz
    obtain ⟨hG, b, k, hk, hr⟩ := Finset.mem_filter.mp hz
    cases b
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hG, k, hk, hr⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hG, k, hk, hr⟩)
  refine (Finset.card_le_card hU).trans ((Finset.card_union_le _ _).trans ?_)
  have hsize (x : ℝ × ℝ) : (S x).card ≤ C :=
    hC T hshape θ x (S x) (Finset.filter_subset _ _) (fun z hz => (Finset.mem_filter.mp hz).2)
  exact Nat.add_le_add (hsize p) (hsize (-p))

end

end TiltedIsing.Impl.RG

end
