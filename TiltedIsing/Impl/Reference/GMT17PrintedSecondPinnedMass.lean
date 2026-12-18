-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondTopKernelMass
import TiltedIsing.Impl.Reference.GMT17PrintedTopNativeTranslation
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopBareMass
import Mathlib.Tactic

/-! # Moving the spatial pin for the generated top kernel

Translation and alternation move a pin on any native occurrence to
the rooted array at zero. Counting possible pin slots costs an
exponential field reserve, chosen before the bare activity radius.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl TiltedIsing.Impl.RG
open scoped ENNReal

/-- An ordered plane word charged its output moment and degree reserve. -/
noncomputable def planeWordMomentActivity (K : PlaneKernel) (b : ℝ) (p : ℕ)
    (V : PlaneTopBareVertex) : ℝ≥0∞ :=
  ENNReal.ofReal (b ^ (2 * (V.1 + 1)) *
    planeTopSupportMoment (planeTopBareVertexSupport V) ^ p) * ‖K V.1 V.2‖ₑ

private theorem wordSupportMoment_perm {d : ℕ} (w : Fin (2 * (d + 1)) → Leg)
    (σ : Equiv.Perm (Fin (2 * (d + 1)))) :
    planeTopSupportMoment (Finset.univ.image (w ∘ σ)) = planeTopSupportMoment (Finset.univ.image w) := by
  congr 1
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  exact ⟨fun ⟨x, hx⟩ => ⟨σ x, hx⟩, fun ⟨x, hx⟩ => ⟨σ.symm x, by simpa only [σ.apply_symm_apply]⟩⟩

private theorem wordSupportMoment_translate {d : ℕ} (w : Fin (2 * (d + 1)) → Leg)
    (t : Position) :
    planeTopSupportMoment (Finset.univ.image fun i => ((w i).1 + t, (w i).2)) =
      planeTopSupportMoment (Finset.univ.image w) := by
  let e (x : ℝ × ℝ) := x + realPosition t
  have he : Isometry e := isometry_add_right _
  unfold planeTopSupportMoment
  congr 1
  conv_rhs => rw [← he.diam_image]
  congr 1
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_image]
  apply congrArg (fun f : Fin (2 * (d + 1)) → ℝ × ℝ => f '' Set.univ)
  funext i
  ext <;> simp [e, realPosition, Int.cast_add]

private theorem planeWordMomentActivity_perm (K : PlaneKernel) (hK : PlaneAlternating K)
    (b : ℝ) (p d : ℕ) (w : Fin (2 * (d + 1)) → Leg) (σ : Equiv.Perm (Fin (2 * (d + 1)))) :
    planeWordMomentActivity K b p ⟨d, w ∘ σ⟩ = planeWordMomentActivity K b p ⟨d, w⟩ := by
  have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ₑ = 1 := by
    rw [← ofReal_norm]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  simp only [planeWordMomentActivity, planeTopBareVertexSupport, wordSupportMoment_perm,
    hK d w σ, enorm_mul, hsign, one_mul]

private theorem planeWordMomentActivity_translate (K : PlaneKernel) (hK : PlaneTranslationInvariant K)
    (b : ℝ) (p d : ℕ) (w : Fin (2 * (d + 1)) → Leg) (t : Position) :
    planeWordMomentActivity K b p ⟨d, fun i => ((w i).1 + t, (w i).2)⟩ =
      planeWordMomentActivity K b p ⟨d, w⟩ := by
  simp only [planeWordMomentActivity, planeTopBareVertexSupport, wordSupportMoment_translate, hK d w t]

private theorem planeWordMomentActivity_pinned_le (K : PlaneKernel)
    (hA : PlaneAlternating K) (hT : PlaneTranslationInvariant K) (b : ℝ) (p d : ℕ)
    (g : Leg) (j : Fin (2 * (d + 1))) :
    (∑' w : PlanePinnedWord (2 * (d + 1)) j g, planeWordMomentActivity K b p ⟨d, w.val⟩) ≤
      ∑' w : RootedTopWord d, planeWordMomentActivity K b p ⟨d, w.val⟩ := by
  let σ := Equiv.swap (0 : Fin (2 * (d + 1))) j
  let f (w : PlanePinnedWord (2 * (d + 1)) j g) : RootedTopWord d :=
    ⟨fun i => ((w.val (σ i)).1 + -g.1, (w.val (σ i)).2), by
      simp [σ, Equiv.swap_apply_left, w.property]⟩
  have hinj : Function.Injective f := by
    intro u v h
    apply Subtype.ext
    funext i
    have hi := congrFun (congrArg Subtype.val h) (σ.symm i)
    change ((u.val (σ (σ.symm i))).1 + -g.1, (u.val (σ (σ.symm i))).2) =
      ((v.val (σ (σ.symm i))).1 + -g.1, (v.val (σ (σ.symm i))).2) at hi
    simp only [σ.apply_symm_apply, Prod.mk.injEq, add_left_inj] at hi
    exact Prod.ext hi.1 hi.2
  have hf (w : PlanePinnedWord (2 * (d + 1)) j g) :
      planeWordMomentActivity K b p ⟨d, (f w).val⟩ =
        planeWordMomentActivity K b p ⟨d, w.val⟩ :=
    (planeWordMomentActivity_translate K hT b p d (w.val ∘ σ) (-g.1)).trans
      (planeWordMomentActivity_perm K hA b p d w.val σ)
  simp_rw [← hf]
  exact ENNReal.tsum_comp_le_tsum_of_injective hinj
    (fun w : RootedTopWord d => planeWordMomentActivity K b p ⟨d, w.val⟩)

private theorem planeWordMomentActivity_support_le (K : PlaneKernel)
    (hA : PlaneAlternating K) (hT : PlaneTranslationInvariant K) (b : ℝ) (hb : 1 ≤ b)
    (p d : ℕ) (g : Leg) :
    (∑' w : Fin (2 * (d + 1)) → Leg,
      if g ∈ planeTopBareVertexSupport ⟨d, w⟩ then planeWordMomentActivity K b p ⟨d, w⟩ else 0) ≤
      ∑' w : RootedTopWord d, planeWordMomentActivity K (2 * b) p ⟨d, w.val⟩ := by
  let n := 2 * (d + 1)
  let F (w : Fin n → Leg) := planeWordMomentActivity K b p ⟨d, w⟩
  calc
    _ ≤ ∑' w : Fin n → Leg, ∑ j : Fin n, if w j = g then F w else 0 := by
      apply ENNReal.tsum_le_tsum
      intro w
      split_ifs with hw
      · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hw
        have h := Finset.single_le_sum (f := fun j => if w j = g then F w else 0)
          (fun _ _ => zero_le) (Finset.mem_univ j)
        rwa [ite_eq_left hj] at h
      · exact zero_le
    _ = ∑ j : Fin n, ∑' w : PlanePinnedWord n j g, F w.val := by
      rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      apply Finset.sum_congr rfl
      intro j _
      calc
        _ = ∑' w, ({w : Fin n → Leg | w j = g} : Set (Fin n → Leg)).indicator F w :=
          tsum_congr fun w => by simp [Set.indicator]
        _ = _ := (tsum_subtype {w | w j = g} F).symm
    _ ≤ ∑ _j : Fin n, ∑' w : RootedTopWord d, F w.val :=
      Finset.sum_le_sum fun j _ => planeWordMomentActivity_pinned_le K hA hT b p d g j
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro w
      dsimp only [F, planeWordMomentActivity]
      rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply mul_le_mul' _ le_rfl
      apply ENNReal.ofReal_le_ofReal
      rw [mul_pow]
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by unfold planeTopSupportMoment; positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (Nat.lt_two_pow_self (n := n)).le

/-- Pinned support activity for a general prepared plane kernel.
The moment is on the support of the actual ordered fields. -/
noncomputable def planeMomentSupportActivity (K : PlaneKernel) (b : ℝ) (p : ℕ) :
    Finset Leg → ℝ≥0∞ :=
  firstTreeSupportActivity planeTopBareVertexSupport (planeWordMomentActivity K b p)

/-- The prepared-vertex support budget follows from the rooted moment
norm for any alternating translation-invariant plane kernel. -/
theorem planeMomentSupportActivity_pinned_le_of_rooted (K : PlaneKernel)
    (hA : PlaneAlternating K) (hT : PlaneTranslationInvariant K)
    (b : ℝ) (hb : 1 ≤ b) (p : ℕ) (g : Leg) :
    (∑' S : {S : Finset Leg // g ∈ S}, planeMomentSupportActivity K b p S.val) ≤
      ∑' d : ℕ, ∑' w : RootedTopWord d, planeWordMomentActivity K (2 * b) p ⟨d, w.val⟩ := by
  have he := firstTreeSupportActivity_rooted_sum planeTopBareVertexSupport
    (planeWordMomentActivity K b p) (fun _ => 1) g
  unfold planeMomentSupportActivity
  simp only [mul_one] at he
  rw [he, ENNReal.tsum_sigma']
  exact ENNReal.tsum_le_tsum fun d => planeWordMomentActivity_support_le K hA hT b hb p d g

/-- The actual native top fast successor has pinned support mass
`O(|v|)`, at any specified field reserve and displacement moment.
The estimate is uniform in the position and color of the pin. -/
theorem topFastKernel_pinned_support_mass_le (b : ℝ) (hb : 1 ≤ b) (p : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ (a : ℝ), |bareCoordinate a| ≤ r →
      ∀ g : Leg, (∑' S : {S : Finset Leg // g ∈ S},
        planeMomentSupportActivity (planeFastContribution 0 (planeBare a)) b p S.val) ≤
        ENNReal.ofReal (C * |bareCoordinate a|) := by
  obtain ⟨r, C, hr, hC, H⟩ := topFastKernel_weighted_mass_le (2 * b) (by linarith) p
  refine ⟨r, C, hr, hC, fun a ha g => ?_⟩
  refine (planeMomentSupportActivity_pinned_le_of_rooted _
    (planeFastContribution_top_alternating a) (planeFastContribution_top_translationInvariant a)
    b hb p g).trans ?_
  exact H a ha

end TiltedIsing.Impl.Reference.GMT17Printed
