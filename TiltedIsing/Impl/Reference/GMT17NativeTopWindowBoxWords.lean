-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeTopWindowContourIndex
import all TiltedIsing.Impl.Reference.GMT17NativeBareChargedActivity
import all TiltedIsing.Impl.Reference.GMT17NativeTopWindowSupport
import TiltedIsing.Impl.Reference.GMT17NativeFixedPlacementLimit
import TiltedIsing.Impl.Reference.GMT17NativeTwistedLifts
import Mathlib.Tactic

/-! # Period-independent representatives of the confined contour words -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock TiltedIsing.Impl.Grassmann SiteCluster GMT20Parameters
open Filter
open scoped ENNReal

def TopBoxContour.degree {N : ℕ} : TopBoxContour N → ℕ
  | .inl _ => 4
  | .inr (_, _, k) => 2 * k.val

def TopBoxContour.sites {N : ℕ} (t : TopBoxContour N) : Fin t.degree → Position :=
  match t with
  | .inl x => fun i => x.val + plaquetteOffset i
  | .inr (b, x, k) => fun i => x.val + contourOffset b k.val i

noncomputable def TopBoxContour.activity {N : ℕ} (v : ℝ) : TopBoxContour N → ℂ
  | .inl _ => 2 * plaquetteActivity v
  | .inr (b, _, k) =>
    if 3 ≤ k.val then (-1 : ℂ) ^ k.val * plaquetteActivity v ^ (k.val - 1) *
      bondPrefactor b ^ k.val else 0

private theorem topBoxContour_sites_reduce {n N : ℕ} {h : 2 * N + 2 ≤ side n + 1}
    (t : TopBoxContour N) (i : Fin t.degree) :
    reduceSite n (topFiniteContourSite (t.reduce h) (i.cast (by cases t <;> rfl))) =
      reduceSite n (t.sites i) := by
  cases t with
  | inl x =>
    change reduceSite n (liftSite (reduceSite n x.val) + plaquetteOffset i) =
      reduceSite n (x.val + plaquetteOffset i)
    have h' := liftSite_reduce_add_period n x.val
    conv_rhs => rw [← h']
    rw [add_right_comm, reduceSite_add_period]
  | inr t =>
    obtain ⟨b, x, k⟩ := t
    change reduceSite n (liftSite (reduceSite n x.val) + contourOffset b k.val i) =
      reduceSite n (x.val + contourOffset b k.val i)
    have h' := liftSite_reduce_add_period n x.val
    conv_rhs => rw [← h']
    rw [add_right_comm, reduceSite_add_period]

/-- A proper contour in a common box has its fixed plane activity once
the period exceeds the allowed length. The exterior word is unchanged
by replacing the anchor by its fixed lift. -/
theorem topFiniteContourWord_reduce_eq_of_large_period {n N : ℕ}
    (h : 2 * N + 2 ≤ side n + 1) (hL : 2 * N + 1 < side n)
    (t : TopBoxContour N) (v : ℝ) :
    topFiniteContourWord v (t.reduce h) = t.activity v • ExteriorAlgebra.ιMulti ℂ t.degree
      (fun i => chargedBareLeg n (t.sites i)) := by
  cases t with
  | inl x =>
    have he : nativeChargedInput n (plaquetteVertex n (liftSite (reduceSite n x.val))) =
        nativeChargedInput n (plaquetteVertex n x.val) := by
      conv_rhs => rw [← liftSite_reduce_add_period n x.val, plaquetteVertex_add_period]
    rw [plaquetteVertex, plaquetteVertex, nativeChargedInput_map_word,
      nativeChargedInput_map_word] at he
    exact congrArg (fun W => (2 * plaquetteActivity v) • W) he
  | inr t =>
    obtain ⟨b, x, k⟩ := t
    have hk : k.val < side n := k.isLt.trans_le (by omega)
    have hc : countContour b k.val (reduceSite n x.val) := Or.inl hk
    by_cases h₃ : 3 ≤ k.val
    · have he : nativeChargedInput n (contourVertex n v b k.val (liftSite (reduceSite n x.val))) =
          nativeChargedInput n (contourVertex n v b k.val x.val) := by
        conv_rhs => rw [← liftSite_reduce_add_period n x.val, contourVertex_add_period]
      rw [contourVertex, contourVertex, map_smul, map_smul, nativeChargedInput_map_word,
        nativeChargedInput_map_word, contourActivity_eq, ite_eq_right hk.ne] at he
      simpa only [topFiniteContourWord, TopBoxContour.reduce, topFiniteContourActivity,
        h₃, hc, and_self, ite_true, contourActivity_eq, ite_eq_right hk.ne, TopBoxContour.activity,
        topFiniteContourDegree, topFiniteContourSite, TopBoxContour.degree, TopBoxContour.sites,
        Fin.val_castLE] using! he
    · simp [topFiniteContourWord, TopBoxContour.reduce, topFiniteContourActivity, h₃, TopBoxContour.activity]

/-- The torus image of the fixed contour sites is exactly the original
geometrical mask carrier. -/
theorem topFiniteContourSupport_reduce_eq {n N : ℕ} (h : 2 * N + 2 ≤ side n + 1)
    (t : TopBoxContour N) :
    topFiniteContourSupport (t.reduce h) =
      Finset.univ.image (fun i : Fin t.degree =>
        taylorTorusPoint (side n : ℝ) (realPosition (t.sites i))) := by
  classical
  let e := finCongr (show t.degree = topFiniteContourDegree (t.reduce h) by cases t <;> rfl)
  have H (i : Fin t.degree) :
      taylorTorusPoint (side n : ℝ) (realPosition (topFiniteContourSite (t.reduce h) (e i))) =
        taylorTorusPoint (side n : ℝ) (realPosition (t.sites i)) := by
    rw [← taylorTorusPoint_native_reduce n (topFiniteContourSite (t.reduce h) (e i)),
      ← taylorTorusPoint_native_reduce n (t.sites i)]
    exact congrArg (fun x : Site n => taylorTorusPoint (side n : ℝ) (realPosition (liftSite x)))
      (topBoxContour_sites_reduce t i)
  ext y
  simp only [topFiniteContourSupport, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ => ⟨e.symm i, by rw [← H, e.apply_symm_apply]; exact hi⟩,
    fun ⟨i, hi⟩ => ⟨e i, (H i).trans hi⟩⟩

end TiltedIsing.Impl.Reference.GMT17Native
