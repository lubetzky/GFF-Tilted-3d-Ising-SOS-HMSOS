-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeTopWindowContourLift
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowConfinement
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowConfinement
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorEndpointResponse
import Mathlib.Tactic

/-! # Fixed contour index of the rooted clipped finite shell -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock TiltedIsing.Impl.Grassmann SiteCluster GMT20Parameters
open scoped ENNReal

/-- The finite index of contour starts and lengths in a fixed box.
Lengths below three have zero activity in the higher sector. -/
abbrev TopBoxContour (N : ℕ) :=
  ↥(topReadoutBox N) ⊕ (Bool × ↥(topReadoutBox N) × Fin (2 * N + 2))

/-- Insert the common contour index in the period-dependent one. -/
def TopBoxContour.reduce {n N : ℕ} (h : 2 * N + 2 ≤ side n + 1) :
    TopBoxContour N → TopFiniteContour n
  | .inl x => .inl (reduceSite n x.val)
  | .inr (b, x, k) => .inr (b, reduceSite n x.val, k.castLE h)

private theorem topBoxContour_reduce_injective {n N : ℕ} (hN : N < n + 2)
    (h : 2 * N + 2 ≤ side n + 1) :
    Function.Injective (TopBoxContour.reduce h) := by
  have hx : Function.Injective (fun x : ↥(topReadoutBox N) => reduceSite n x.val) :=
    fun x y he => Subtype.ext (reduceSite_injOn_box n N hN
      ((mem_topReadoutBox N _).mp x.property) ((mem_topReadoutBox N _).mp y.property) he)
  rintro (x | ⟨b, x, k⟩) (y | ⟨c, y, l⟩) he
  · exact congrArg Sum.inl (hx (Sum.inl.inj he))
  · cases he
  · cases he
  · have hp : (b, reduceSite n x.val, k.castLE h) = (c, reduceSite n y.val, l.castLE h) :=
      Sum.inr.inj he
    obtain ⟨hbc, hrest⟩ := Prod.mk.inj hp
    obtain ⟨hxy, hkl⟩ := Prod.mk.inj hrest
    exact congrArg Sum.inr (Prod.ext hbc (Prod.ext (hx hxy)
      (Fin.ext (congrArg (fun u : Fin (side n + 1) => u.val) hkl))))

private theorem mixed_contour_coord_ne_zero_input {n s : ℕ} (v : ℝ)
    (σ : Fin (s + 1) → TopFiniteContour n)
    (S : Finset (Fin (2 * (2 * pairCount n))))
    (hS : (monomialBasis (2 * pairCount n)).coord S
      (siteMixedLogCoefficient (nativeChargedCovariance n (finiteCovariance n 0 0))
        (fun i => topFiniteContourWord v (σ i))) ≠ 0) (i : Fin (s + 1)) :
    topFiniteContourWord v (σ i) ≠ 0 := by
  intro hz
  apply hS
  rw [← siteMixedLogMap_apply, MultilinearMap.map_coord_zero _ i hz, map_zero]

private theorem topFiniteContour_exists_box_of_centered {n N : ℕ} (hN : N + 1 < n + 2)
    (h : 2 * N + 2 ≤ side n + 1) (v : ℝ) (t : TopFiniteContour n)
    (ht : topFiniteContourWord v t ≠ 0)
    (hbox : ∀ i : Fin (topFiniteContourDegree t),
      |(centeredSiteLift (reduceSite n (topFiniteContourSite t i))).1| ≤ (N : ℤ) ∧
        |(centeredSiteLift (reduceSite n (topFiniteContourSite t i))).2| ≤ (N : ℤ)) :
    ∃ u : TopBoxContour N, u.reduce h = t := by
  rcases t with x | ⟨b, x, k⟩
  · have hb : centeredSiteLift x ∈ topReadoutBox N := by
      apply (mem_topReadoutBox N _).mpr
      have hh := hbox (0 : Fin 4)
      change |(centeredSiteLift (reduceSite n (liftSite x + 0))).1| ≤ (N : ℤ) ∧
        |(centeredSiteLift (reduceSite n (liftSite x + 0))).2| ≤ (N : ℤ) at hh
      simpa only [add_zero, reduceSite_lift] using hh
    exact ⟨.inl ⟨centeredSiteLift x, hb⟩, congrArg Sum.inl (reduceSite_centeredSiteLift n x)⟩
  · have hk : 3 ≤ k.val := by
      by_contra hh
      exact ht (by simp [topFiniteContourWord, topFiniteContourActivity, hh])
    have hb (j : Fin (2 * k.val)) :
        |(centeredSiteLift (reduceSite n (liftSite x + contourOffset b k.val j))).1| ≤ (N : ℤ) ∧
        |(centeredSiteLift (reduceSite n (liftSite x + contourOffset b k.val j))).2| ≤ (N : ℤ) :=
      hbox j
    have hx : centeredSiteLift x ∈ topReadoutBox N := by
      have hz := hb ⟨0, by omega⟩
      apply (mem_topReadoutBox N _).mpr
      simpa [contourOffset, reduceSite_lift] using hz
    have hlen := contourLength_le_of_centeredSites_mem_box hN b (liftSite x) hb
    let j : Fin (2 * N + 2) := ⟨k.val, by omega⟩
    refine ⟨.inr (b, ⟨centeredSiteLift x, hx⟩, j), ?_⟩
    change Sum.inr (b, reduceSite n (centeredSiteLift x), j.castLE h) = Sum.inr (b, x, k)
    rw [reduceSite_centeredSiteLift]
    exact congrArg (fun q => Sum.inr (b, x, q)) (Fin.ext rfl)

/-- The geometrical clipping predicate on a complete contour tuple. -/
def topContourClip {n s : ℕ} (d : ℝ) (τ : Fin (s + 1) → TopFiniteContour n) : Prop :=
  ENNReal.ofReal (1 + Metric.diam (↑(Finset.univ.biUnion (fun i => topFiniteContourSupport (τ i))) :
    Set (AddCircle (side n : ℝ) × AddCircle (side n : ℝ)))) < ENNReal.ofReal (1 + d)

/-- The signed charged coordinate of one clipped contour tuple. -/
noncomputable def topFiniteContourClippedCoordinate {n s : ℕ}
    (v d : ℝ) (S : Finset (Fin (2 * (2 * pairCount n))))
    (τ : Fin (s + 1) → TopFiniteContour n) : ℂ := by
  classical
  exact if topContourClip d τ then (monomialBasis (2 * pairCount n)).coord S
    (siteMixedLogCoefficient (nativeChargedCovariance n (finiteCovariance n 0 0))
      (fun i => topFiniteContourWord v (τ i))) else 0

private theorem topClippedLogCoordinate_eq_fullContour_sum {n : ℕ} (v d : ℝ) (s : ℕ)
    (S : Finset (Fin (2 * (2 * pairCount n)))) :
    (monomialBasis (2 * pairCount n)).coord S (topClippedLogCoefficient n v s d) =
      ∑ τ : Fin (s + 1) → TopFiniteContour n, topFiniteContourClippedCoordinate v d S τ := by
  classical
  rw [topClippedLogCoefficient_eq_contour_sum, map_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [apply_ite ((monomialBasis (2 * pairCount n)).coord S), map_zero,
    topFiniteContourClippedCoordinate, topContourClip]
  split_ifs with h
  · exact (ite_eq_left h).symm
  · exact (ite_eq_right h).symm

private theorem topClippedLogCoordinate_box_image_of_ne_zero {n N s : ℕ} {d : ℝ}
    (hN : N + 1 < n + 2) (h : 2 * N + 2 ≤ side n + 1) (hd : d ≤ N)
    (v : ℝ) (S : Finset (Fin (2 * (2 * pairCount n)))) (a : Fin 4)
    (hroot : chargedExternalLeg n (0, a) ∈ S) (τ : Fin (s + 1) → TopFiniteContour n)
    (hn : topFiniteContourClippedCoordinate v d S τ ≠ 0) :
    ∃ σ : Fin (s + 1) → TopBoxContour N, (fun i => (σ i).reduce h) = τ := by
  classical
  unfold topFiniteContourClippedCoordinate at hn
  split at hn
  next hclip =>
    have hpin := topContourCumulant_root_mem_support v τ S a hroot hn
    have hbox := centeredContourSite_mem_box_of_clipped τ hpin hd hclip
    have hex (i : Fin (s + 1)) : ∃ u : TopBoxContour N, u.reduce h = τ i :=
      topFiniteContour_exists_box_of_centered hN h v (τ i)
        (mixed_contour_coord_ne_zero_input v τ S hn i) (hbox i)
    choose σ hσ using hex
    exact ⟨σ, funext hσ⟩
  next => exact False.elim (hn rfl)

/-- At a charged retained support containing the origin, the clipped
coefficient uses a common finite contour index for all large periods. -/
theorem topClippedLogCoordinate_eq_boxContour_sum {n N : ℕ} {d : ℝ}
    (hN : N + 1 < n + 2) (h : 2 * N + 2 ≤ side n + 1) (hd : d ≤ N)
    (v : ℝ) (s : ℕ) (S : Finset (Fin (2 * (2 * pairCount n)))) (a : Fin 4)
    (hroot : chargedExternalLeg n (0, a) ∈ S) :
    (monomialBasis (2 * pairCount n)).coord S (topClippedLogCoefficient n v s d) =
      ∑ σ : Fin (s + 1) → TopBoxContour N,
        topFiniteContourClippedCoordinate v d S (fun i => (σ i).reduce h) := by
  classical
  rw [topClippedLogCoordinate_eq_fullContour_sum]
  let f (σ : Fin (s + 1) → TopBoxContour N) := fun i => (σ i).reduce h
  have hf : Function.Injective f := fun _ _ he =>
    funext fun i => topBoxContour_reduce_injective (by omega : N < n + 2) h (congrFun he i)
  rw [← Finset.sum_image (f := topFiniteContourClippedCoordinate v d S) (g := f) hf.injOn]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro τ _ hout
  by_contra hn
  obtain ⟨σ, hσ⟩ := topClippedLogCoordinate_box_image_of_ne_zero hN h hd v S a hroot τ hn
  exact hout (Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, hσ⟩)

end TiltedIsing.Impl.Reference.GMT17Native
