-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeTopWindowGeometry
import Mathlib.Tactic

/-! # Common charged support for clipped connected coefficients

The window is a finite set of plane labels. At large periods every
term retained by the diameter clipping and containing the origin
lies in its injective image in the torus carrier.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG SiteCluster GMT20Parameters
open scoped ENNReal

/-- The lifted legs in the box of integer radius `D`, with two
auxiliary determinant charges at each leg. -/
@[expose] def liftedChargedWindow (D : ℕ) : Finset (Leg × Bool) :=
  ((Finset.Icc (-(D : ℤ)) D ×ˢ Finset.Icc (-(D : ℤ)) D) ×ˢ Finset.univ) ×ˢ Finset.univ

theorem mem_liftedChargedWindow (D : ℕ) (a : Leg × Bool) :
    a ∈ liftedChargedWindow D ↔ |a.1.1.1| ≤ (D : ℤ) ∧ |a.1.1.2| ≤ (D : ℤ) := by
  simp only [liftedChargedWindow, Finset.mem_product, Finset.mem_univ, and_true,
    Finset.mem_Icc, abs_le]

/-- Reduce a charged lifted leg to its torus generator. The `true`
charge is the retained slot of `chargedExternalLeg`. -/
@[expose] noncomputable def reduceChargedLeg (n : ℕ) (a : Leg × Bool) :
    Fin (2 * (2 * pairCount n)) :=
  if a.2 then chargedExternalLeg n a.1
  else ⟨2 * pairCount n + (nativeFastSiteEquiv n (reduceSite n a.1.1, a.1.2)).val, by omega⟩

theorem genSite_reduceChargedLeg (n : ℕ) (a : Leg × Bool) :
    genSite (reduceChargedLeg n a) = nativeFastSiteEquiv n (reduceSite n a.1.1, a.1.2) := by
  obtain ⟨a, b⟩ := a
  cases b <;>
    simp [reduceChargedLeg, genSite, chargedExternalLeg, (nativeFastSiteEquiv n _).isLt]

theorem genBlack_reduceChargedLeg (n : ℕ) (a : Leg × Bool) :
    genBlack (reduceChargedLeg n a) = a.2 := by
  obtain ⟨a, b⟩ := a
  cases b <;>
    simp [reduceChargedLeg, genBlack, chargedExternalLeg, (nativeFastSiteEquiv n _).isLt]

private theorem genSite_genBlack_injective (n : ℕ) :
    Function.Injective (fun g : Fin (2 * (2 * pairCount n)) => (genSite g, genBlack g)) := by
  intro g h he
  have hs := congrArg (fun x => x.1.val) he
  have hc := congrArg Prod.snd he
  simp only [genSite] at hs
  by_cases hg : g.val < 2 * pairCount n
  · have hh : h.val < 2 * pairCount n := by simpa [genBlack, hg] using hc.symm
    exact Fin.ext (by simpa [hg, hh] using hs)
  · have hh : ¬ h.val < 2 * pairCount n := by simpa [genBlack, hg] using hc.symm
    simp only [dite_eq_right hg, dite_eq_right hh] at hs
    exact Fin.ext (by omega)

theorem reduceChargedLeg_injOn_window (n D : ℕ) (hD : D < n + 2) :
    Set.InjOn (reduceChargedLeg n) ↑(liftedChargedWindow D) := by
  intro a ha b hb he
  have hs := congrArg genSite he
  simp only [genSite_reduceChargedLeg, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at hs
  have hc := congrArg genBlack he
  simp only [genBlack_reduceChargedLeg] at hc
  exact Prod.ext (Prod.ext (reduceSite_injOn_box n D hD
    ((mem_liftedChargedWindow D a).mp ha) ((mem_liftedChargedWindow D b).mp hb) hs.1) hs.2) hc

/-- The unique centered lattice label of a finite charged generator. -/
@[expose] noncomputable def centeredChargedLeg (n : ℕ) (g : Fin (2 * (2 * pairCount n))) :
    Leg × Bool :=
  let a := (nativeFastSiteEquiv n).symm (genSite g)
  ((centeredSiteLift a.1, a.2), genBlack g)

theorem reduceChargedLeg_centered (n : ℕ) (g : Fin (2 * (2 * pairCount n))) :
    reduceChargedLeg n (centeredChargedLeg n g) = g := by
  apply genSite_genBlack_injective n
  simp only [genSite_reduceChargedLeg, genBlack_reduceChargedLeg, centeredChargedLeg,
    reduceSite_centeredSiteLift, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Clipping the union of input supports to radius `d` around an
external leg at the origin forces each input label into the image
of the fixed plane box of radius `D ≥ d`. -/
theorem subset_window_image_of_anchored_clip (n D : ℕ) (d : ℝ) (hd : d ≤ D)
    (a : Fin 4) (S : Finset (Fin (2 * (2 * pairCount n))))
    (ha : chargedExternalLeg n (0, a) ∈ S)
    (hclip : nativeSupportMoment n S < ENNReal.ofReal (1 + d)) :
    S ⊆ (liftedChargedWindow D).image (reduceChargedLeg n) := by
  classical
  intro g hg
  refine Finset.mem_image.mpr ⟨centeredChargedLeg n g, ?_, reduceChargedLeg_centered n g⟩
  have hnorm := centeredSiteLift_norm_le_of_anchored_diam n a S ha g hg
  have hdiam : Metric.diam (↑(S.image (nativeGeneratorPosition n)) :
      Set (AddCircle (side n : ℝ) × AddCircle (side n : ℝ))) < d := by
    unfold nativeSupportMoment at hclip
    have hpos : 0 < 1 + d := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hclip)
    have h := (ENNReal.ofReal_lt_ofReal_iff hpos).mp hclip
    linarith
  have h := (hnorm.trans hdiam.le).trans hd
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at h
  rw [mem_liftedChargedWindow]
  simp only [realPosition] at h
  simpa only [centeredChargedLeg, ← Int.cast_abs, ← Int.cast_natCast (R := ℝ), Int.cast_le] using h

private theorem diam_image_eq_of_dist {α X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (S : Finset α) (f : α → X) (g : α → Y)
    (h : ∀ a ∈ S, ∀ b ∈ S, dist (f a) (f b) = dist (g a) (g b)) :
    Metric.diam (f '' (S : Set α)) = Metric.diam (g '' (S : Set α)) := by
  have hf := (S.finite_toSet.image f).isBounded
  have hg := (S.finite_toSet.image g).isBounded
  apply le_antisymm <;> apply Metric.diam_le_of_forall_dist_le Metric.diam_nonneg
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [h a ha b hb]
    exact Metric.dist_le_diam_of_mem hg ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [← h a ha b hb]
    exact Metric.dist_le_diam_of_mem hf ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩

/-- On the common window the support weight of every lifted set equals
its plane support weight, so the clipping predicate is independent of
the period even when the diameter is exactly the clipping radius. -/
theorem nativeSupportMoment_image_eq_plane (n D : ℕ) (hD : 2 * D ≤ n + 2)
    (S : Finset (Leg × Bool)) (hS : S ⊆ liftedChargedWindow D) :
    nativeSupportMoment n (S.image (reduceChargedLeg n)) =
      ENNReal.ofReal (1 + Metric.diam ((fun a : Leg × Bool => realPosition a.1.1) '' (S : Set _))) := by
  classical
  unfold nativeSupportMoment
  rw [Finset.image_image, Finset.coe_image]
  congr 2
  apply diam_image_eq_of_dist
  intro a ha b hb
  have hpos (c : Leg × Bool) :
      nativeGeneratorPosition n (reduceChargedLeg n c) =
        taylorTorusPoint (side n : ℝ) (realPosition c.1.1) := by
    simp only [nativeGeneratorPosition, genSite_reduceChargedLeg, Equiv.symm_apply_apply]
    exact taylorTorusPoint_native_reduce n c.1.1
  simp only [Function.comp_apply, hpos]
  rw [dist_nativeTorusPoint_eq_box n D hD _ _ ((mem_liftedChargedWindow D a).mp (hS ha))
    ((mem_liftedChargedWindow D b).mp (hS hb)), dist_eq_norm, norm_sub_rev]

end TiltedIsing.Impl.Reference.GMT17Native
