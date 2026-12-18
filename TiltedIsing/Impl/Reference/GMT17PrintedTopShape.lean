-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedTreeIndex
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowShapeActivity
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopSignedWords
import Mathlib.Tactic

/-! # Recovering a placed bare endpoint from its unlabeled sites -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- The native shape with nonzero activity at the same degree as this
bare endpoint of (2.43)–(2.44), p. 18, or (2.52), p. 20. -/
def BareEndpoint.orientation : BareEndpoint → Bool
  | .plaquette => false
  | .contour b _ => b

/-- The shape used by the native restored determinant expansion is
the phased bare contour of (6.5), pp. 46–47, without its common origin. -/
theorem BareEndpoint.sites_eq_native (e : BareEndpoint) :
    e.sites = planeTopBareShapeOffset e.degree e.orientation := by
  cases e <;> rfl

/-- The two bare endpoint carriers use the same signed activities
from (2.48), (2.50)–(2.52), pp. 19–20. -/
theorem BareEndpoint.activity_eq_native (e : BareEndpoint) (a : ℝ) :
    e.activity a = planeTopBareShapeActivity (bareCoordinate a) e.degree e.orientation := by
  have ha : plaquetteActivity (bareCoordinate a) = ((Real.exp a - 1 : ℝ) : ℂ) := by
    simp only [plaquetteActivity, bareCoordinate, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_ofNat, neg_mul, neg_neg]
    ring
  cases e <;> simp only [BareEndpoint.activity, BareEndpoint.degree, BareEndpoint.orientation,
    planeTopBareShapeActivity, Bool.false_eq_true, ite_false, ha] <;> push_cast <;> rfl

private theorem BareEndpoint.sites_zero (e : BareEndpoint) : e.sites 0 = 0 := by
  rw [e.sites_eq_native, planeTopBareShapeOffset_zero]

private theorem BareEndpoint.sites_nonneg (e : BareEndpoint) (i : Fin (2 * (e.degree + 1))) :
    0 ≤ (e.sites i).1 ∧ 0 ≤ (e.sites i).2 := by
  rcases e with _ | ⟨b, k⟩
  · change Fin 4 at i
    fin_cases i <;> decide
  · cases b <;> simp [BareEndpoint.sites, contourOffset, transverseDirection, bondDirection, e₁, e₂] <;> omega

private theorem contour_ranges_differ (k : ℕ) :
    Set.range (contourOffset false (k + 3)) ≠ Set.range (contourOffset true (k + 3)) := by
  intro h
  let i : Fin (2 * (k + 3)) := ⟨4, by omega⟩
  have hi : contourOffset false (k + 3) i ∈ Set.range (contourOffset true (k + 3)) :=
    h ▸ Set.mem_range_self i
  obtain ⟨j, hj⟩ := hi
  have hp := congrArg Prod.fst hj
  simp [contourOffset, transverseDirection, bondDirection, e₁, e₂, i] at hp
  omega

/-- At a fixed degree there is a unique bare shape and a unique
translation for a set of contour sites in (2.43)–(2.44) and (2.52),
pp. 18–20. This identifies the nonzero geometry in the determinant
transport, even when the color-dependent factor vanishes. -/
theorem BareEndpoint.eq_and_anchor_eq_of_placed_sites {e f : BareEndpoint}
    (hd : e.degree = f.degree) {x y : Position}
    (h : Set.range (fun i => x + e.sites i) = Set.range (fun i => y + f.sites i)) :
    e = f ∧ x = y := by
  have hxy : x ∈ Set.range (fun i => y + f.sites i) := by
    rw [← h]
    exact ⟨0, by simp only [e.sites_zero, add_zero]⟩
  have hyx : y ∈ Set.range (fun i => x + e.sites i) := by
    rw [h]
    exact ⟨0, by simp only [f.sites_zero, add_zero]⟩
  obtain ⟨i, hi⟩ := hxy
  obtain ⟨j, hj⟩ := hyx
  have hx : x = y := by
    obtain ⟨hi₁, hi₂⟩ := f.sites_nonneg i
    obtain ⟨hj₁, hj₂⟩ := e.sites_nonneg j
    have hx₁ := congrArg Prod.fst hi
    have hx₂ := congrArg Prod.snd hi
    have hy₁ := congrArg Prod.fst hj
    have hy₂ := congrArg Prod.snd hj
    simp only [Prod.fst_add, Prod.snd_add] at hx₁ hx₂ hy₁ hy₂
    exact Prod.ext (by omega) (by omega)
  refine ⟨?_, hx⟩
  rw [← hx] at h
  have h' : Set.range e.sites = Set.range f.sites := by
    ext p
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := h ▸ (Set.mem_range_self (f := fun l => x + e.sites l) i)
      exact ⟨j, add_left_cancel hj⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨i, hi⟩ := h.symm ▸ (Set.mem_range_self (f := fun l => x + f.sites l) j)
      exact ⟨i, add_left_cancel hi⟩
  rcases e with _ | ⟨b, k⟩ <;> rcases f with _ | ⟨c, l⟩
  · rfl
  · simp [BareEndpoint.degree] at hd
  · simp [BareEndpoint.degree] at hd
  · have hkl : k = l := by simpa [BareEndpoint.degree] using hd
    subst l
    cases b <;> cases c
    · rfl
    · exact False.elim (contour_ranges_differ k h')
    · exact False.elim (contour_ranges_differ k h'.symm)
    · rfl

/-- Once a contour and its anchor are fixed, the colored word's
positions determine the determinant permutation in (6.6), p. 47. -/
theorem BareEndpoint.perm_eq_of_site_eq (e : BareEndpoint)
    (σ τ : Equiv.Perm (Fin (2 * (e.degree + 1))))
    (h : ∀ i, e.sites (σ i) = e.sites (τ i)) : σ = τ := by
  have he : 0 < e.degree := by cases e <;> simp [BareEndpoint.degree]
  have hi : Function.Injective e.sites := by
    rw [e.sites_eq_native]
    exact planeTopBareShapeOffset_injective_of_positive he _
  exact Equiv.ext fun i => hi (h i)

private theorem translated_range_of_site_permutation (e : BareEndpoint) {x : Position}
    {σ : Equiv.Perm (Fin (2 * (e.degree + 1)))} {p : Fin (2 * (e.degree + 1)) → Position}
    (h : ∀ i, x + e.sites (σ i) = p i) :
    Set.range (fun i => x + e.sites i) = Set.range p := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨j, rfl⟩ := σ.surjective i
    exact ⟨j, (h j).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨σ i, h i⟩

/-- On its actual contour, the restored determinant of (6.5)–(6.6),
pp. 46–47, has one nonzero placement and permutation. The inverse
vertex factorial is kept for the subsequent signed averaging. -/
theorem BareEndpoint.restoredContour_on_sites (e : BareEndpoint) (x : Position)
    (c : Fin (2 * (e.degree + 1)) → Fin 4) :
    planeTopRestoredBareContour e.sites 0 (fun i => (x + e.sites i, c i)) =
      ((2 * (e.degree + 1)).factorial : ℂ)⁻¹ *
        ∏ i, constantSiteVector (x + e.sites i) (c i) := by
  classical
  have he : 0 < e.degree := by cases e <;> simp [BareEndpoint.degree]
  have hi : Function.Injective e.sites := by
    rw [e.sites_eq_native]
    exact planeTopBareShapeOffset_injective_of_positive he _
  rw [planeTopRestoredBareContour,
    planeTopBareWord_anchored_signed e.sites hi (fun i => (x + e.sites i, c i)) 0]
  apply congrArg (((2 * (e.degree + 1)).factorial : ℂ)⁻¹ * ·)
  rw [Finset.sum_eq_single_of_mem (1 : Equiv.Perm (Fin (2 * (e.degree + 1)))) (Finset.mem_univ _)]
  · simp [Equiv.Perm.one_apply, e.sites_zero]
  · intro σ _ hσ
    apply ite_eq_right
    intro h
    let y := x + e.sites 0 - e.sites (σ 0)
    have hm : ∀ i, y + e.sites (σ i) = x + e.sites i := h
    have hy := (BareEndpoint.eq_and_anchor_eq_of_placed_sites (e := e) (f := e) rfl
      (translated_range_of_site_permutation e hm)).2
    apply hσ
    apply e.perm_eq_of_site_eq
    intro i
    change e.sites (σ i) = e.sites i
    exact add_left_cancel (show x + e.sites (σ i) = x + e.sites i from hy ▸ hm i)

/-- A restored bare determinant from (6.5)–(6.6), pp. 46–47, has
zero value when the external word's positions cannot be obtained
by placing the specified contour. -/
theorem BareEndpoint.restoredContour_eq_zero_of_no_placement (e : BareEndpoint)
    (w : Fin (2 * (e.degree + 1)) → Leg)
    (h : ∀ x : Position, Set.range (fun i => x + e.sites i) ≠ Set.range (fun i => (w i).1)) :
    planeTopRestoredBareContour e.sites 0 w = 0 := by
  classical
  have he : 0 < e.degree := by cases e <;> simp [BareEndpoint.degree]
  have hi : Function.Injective e.sites := by
    rw [e.sites_eq_native]
    exact planeTopBareShapeOffset_injective_of_positive he _
  rw [planeTopRestoredBareContour, planeTopBareWord_anchored_signed _ hi]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro σ _
  apply ite_eq_right
  intro hσ
  exact h _ (translated_range_of_site_permutation e hσ)

/-- On a placed bare contour with its slots in the original order,
the restored native kernel of (6.5)–(6.6), pp. 46–47, is exactly
the printed endpoint activity times the phases and the inverse
vertex factorial. No other contour contributes at these positions. -/
theorem BareEndpoint.nativeBare_on_sites (e : BareEndpoint) (a : ℝ) (x : Position)
    (c : Fin (2 * (e.degree + 1)) → Fin 4) :
    let w := fun i => (x + e.sites i, c i)
    planeBare a e.degree w * (∏ i, fermiPhase (w i).2 (w i).1) =
      ((2 * (e.degree + 1)).factorial : ℂ)⁻¹ *
        ((e.activity a) * ∏ i, constantSiteVector (w i).1 (w i).2) := by
  classical
  intro w
  have hv : bareCoordinate a < 32 := by
    unfold bareCoordinate
    linarith [Real.exp_pos a]
  have ha : plaquetteParameter (bareCoordinate a) = a := by
    rw [plaquetteParameter, show 1 - bareCoordinate a / 32 = Real.exp a by
      unfold bareCoordinate; ring, Real.log_exp]
  have h := planeBare_restored_eq_shapeSum hv e.degree w
  rw [ha] at h
  rw [h, Finset.sum_eq_single_of_mem e.orientation (Finset.mem_univ _)]
  · rw [← e.activity_eq_native, ← e.sites_eq_native, e.restoredContour_on_sites]
    ring
  · intro b _ hb
    cases e with
    | plaquette =>
      have ht : b = true := by cases b <;> simp_all [BareEndpoint.orientation]
      simp [ht, BareEndpoint.degree, planeTopBareShapeActivity]
    | contour dir len =>
      let other := BareEndpoint.contour b len
      have ho : other.sites = planeTopBareShapeOffset (BareEndpoint.contour dir len).degree b :=
        other.sites_eq_native
      rw [← ho]
      apply mul_eq_zero_of_right
      apply other.restoredContour_eq_zero_of_no_placement
      intro y hy
      have he := (BareEndpoint.eq_and_anchor_eq_of_placed_sites
        (e := other) (f := BareEndpoint.contour dir len) rfl hy).1
      exact hb (congrArg BareEndpoint.orientation he)

end TiltedIsing.Impl.Reference.GMT17Printed
