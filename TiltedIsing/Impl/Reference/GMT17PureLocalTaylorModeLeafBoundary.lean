-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorModeShapeConservation
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorModeShapeConservation
import Mathlib.Tactic

/-! # Local leaves at prescribed boundary momenta

The coefficients of the bare and subtraction leaves have one inverse
area for each degree above one. Once the chiralities and the exact
momentum constraint are fixed, their remaining momentum dependence is
constant for quartics and affine for quadratics. These are the leaves of
the loop expansion of GMT20 Appendix B (arXiv:1904.07526).
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open Classical SiteCluster TiltedIsing.Impl.Grassmann

private theorem boundaryWeight_eq_single_of_matching {D : ℝ → ℕ}
    (G : OrderedModeExpansion D) (L : ℝ) (a : G.Shape)
    (ext : Fin (G.valence a) → Fin (D L)) (m₀ : G.Assignment L a)
    (hunique : ∀ m, (∀ j, genSite (G.label L a m j) = ext j) → m = m₀) :
    G.boundaryWeight L a ext =
      if ∀ j, genSite (G.label L a m₀ j) = ext j then G.weight L a m₀ else 0 := by
  unfold OrderedModeExpansion.boundaryWeight
  split_ifs with h
  · refine Finset.sum_eq_single (⟨m₀,h⟩ : {m // ∀ j, genSite (G.label L a m j) = ext j})
      (fun m _ hm => ?_) (fun hb => (hb (Finset.mem_univ _)).elim)
    exact (hm (Subtype.ext (hunique m.val m.property))).elim
  · apply Finset.sum_eq_zero
    intro m _
    exact (h (hunique m.val m.property ▸ m.property)).elim

/-- The quadratic leaf has one boundary assignment. Its volume-normalized
coefficient is the value plus the evaluated first-order jet. -/
theorem quadraticModeExpansion_boundaryWeight (c0 L : ℝ) (c : ℝ → ℂ) (r : ℝ → LocalValues)
    (w : ℤˣ) (ext : Fin 2 → Fin (irDim c0 L)) :
    let m := ((irEquiv c0 L).symm (ext 0)).1
    (quadraticModeExpansion c0 c r).boundaryWeight L w ext =
      if ext 0 = ext 1 ∧ ((irEquiv c0 L).symm (ext 0)).2 = w then
        c L * ((L : ℂ)^2)⁻¹ *
          ((r L).nu w + ((adaptedMode L m.val).1 : ℂ) * ((r L).grad w).1 +
            ((adaptedMode L m.val).2 : ℂ) * ((r L).grad w).2)
      else 0 := by
  intro m
  refine (boundaryWeight_eq_single_of_matching (quadraticModeExpansion c0 c r) L w ext m ?_).trans ?_
  · intro p hp
    have h := hp (0 : Fin 2)
    change genSite (modeLabel false (irEquiv c0 L (p,w))) = ext 0 at h
    rw [genSite_modeLabel] at h
    have hh := congrArg (fun i => ((irEquiv c0 L).symm i).1) h
    rw [Equiv.symm_apply_apply] at hh
    exact hh
  · have he : (∀ j, genSite ((quadraticModeExpansion c0 c r).label L w m j) = ext j) ↔
        ext 0 = ext 1 ∧ ((irEquiv c0 L).symm (ext 0)).2 = w := by
      simp only [quadraticModeExpansion, genSite_modeLabel]
      constructor
      · intro h
        have h₀ := h 0
        have h₁ := h 1
        exact ⟨h₀.symm.trans h₁, by rw [← h₀, Equiv.symm_apply_apply]⟩
      · intro h j
        have h₀ : irEquiv c0 L (m,w) = ext 0 := by
          apply (irEquiv c0 L).symm.injective
          rw [Equiv.symm_apply_apply]
          exact Prod.ext rfl h.2.symm
        fin_cases j
        · exact h₀
        · exact h₀.trans h.1
    by_cases h : ext 0 = ext 1 ∧ ((irEquiv c0 L).symm (ext 0)).2 = w
    · simp only [ite_eq_left h, ite_eq_left (he.mpr h)]
      rfl
    · simp only [ite_eq_right h, ite_eq_right (fun hh => h (he.mp hh))]

/-- The quartic leaf has one boundary assignment when the four chiralities
match. Its only further restriction is exact momentum conservation. -/
theorem quarticModeExpansion_boundaryWeight (c0 L : ℝ) (c : ℝ → ℂ)
    (ext : Fin 4 → Fin (irDim c0 L)) :
    let m j := ((irEquiv c0 L).symm (ext j)).1
    (quarticModeExpansion c0 c).boundaryWeight L () ext =
      if (∀ j, ((irEquiv c0 L).symm (ext j)).2 = ![1,1,-1,-1] j) ∧
        (m 3).val = (m 0).val - (m 1).val + (m 2).val then
        c L * ((L : ℂ)^6)⁻¹ else 0 := by
  intro m
  let a : (quarticModeExpansion c0 c).Assignment L () := (m 0,m 1,m 2,m 3)
  have ha (j : Fin 4) : ![a.1,a.2.1,a.2.2.1,a.2.2.2] j = m j := by
    fin_cases j <;> rfl
  refine (boundaryWeight_eq_single_of_matching (quarticModeExpansion c0 c) L () ext a ?_).trans ?_
  · intro p hp
    have h (j : Fin 4) : ![p.1,p.2.1,p.2.2.1,p.2.2.2] j = m j := by
      have hj := hp j
      simp only [quarticModeExpansion, genSite_modeLabel] at hj
      simpa only [m, Equiv.symm_apply_apply] using
        congrArg (fun i => ((irEquiv c0 L).symm i).1) hj
    exact Prod.ext (h 0) (Prod.ext (h 1) (Prod.ext (h 2) (h 3)))
  · have he : (∀ j, genSite ((quarticModeExpansion c0 c).label L () a j) = ext j) ↔
        ∀ j, ((irEquiv c0 L).symm (ext j)).2 = ![1,1,-1,-1] j := by
      simp only [quarticModeExpansion, genSite_modeLabel, ha]
      constructor
      · intro h j
        rw [← h j, Equiv.symm_apply_apply]
      · intro h j
        apply (irEquiv c0 L).symm.injective
        rw [Equiv.symm_apply_apply]
        exact Prod.ext rfl (h j).symm
    simp only [he]
    change (if ∀ j, ((irEquiv c0 L).symm (ext j)).2 = ![1,1,-1,-1] j then
      if (m 3).val = (m 0).val - (m 1).val + (m 2).val then c L * ((L : ℂ)^6)⁻¹ else 0
      else 0) = _
    split_ifs <;> simp_all

/-- On a conserving boundary, only chirality restricts the normalized
quartic coefficient. This applies both to the prescribed bare endpoint
and to a quartic subtraction at an earlier shell. -/
theorem quarticModeExpansion_normalizedBoundary_of_conserves
    (c0 : ℝ) {L : ℝ} (hL : 0 < L) (c : ℝ → ℂ)
    (ext : Fin 4 → Fin (irDim c0 L))
    (hcons : (∑ j, orientedMomentum (![false,true,false,true] j)
      (doubledModeMomentum c0 L (ext j))) = 0) :
    (L : ℂ)^6 * (quarticModeExpansion c0 c).boundaryWeight L () ext =
      if ∀ j, ((irEquiv c0 L).symm (ext j)).2 = ![1,1,-1,-1] j then c L else 0 := by
  let m j := ((irEquiv c0 L).symm (ext j)).1
  have h : (m 3).val = (m 0).val - (m 1).val + (m 2).val := by
    rw [Fin.sum_univ_four] at hcons
    let d (j : Fin 4) := doubledModeMomentum c0 L (ext j)
    change d 0 + (-d 1) + d 2 + (-d 3) = 0 at hcons
    have h₁ := congrArg Prod.fst hcons
    have h₂ := congrArg Prod.snd hcons
    simp only [d, doubledModeMomentum, Prod.fst_add, Prod.snd_add, Prod.fst_neg,
      Prod.snd_neg, Prod.fst_zero, Prod.snd_zero] at h₁ h₂
    apply Prod.ext <;>
      simp only [m, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> omega
  have hw := quarticModeExpansion_boundaryWeight c0 L c ext
  dsimp only at hw
  dsimp only [m] at h
  simp only [h, and_true] at hw
  calc
    _ = (L : ℂ)^6 * (if ∀ j, ((irEquiv c0 L).symm (ext j)).2 = ![1,1,-1,-1] j then
          c L * ((L : ℂ)^6)⁻¹ else 0) := congrArg ((L : ℂ)^6 * ·) hw
    _ = _ := by
      split_ifs
      · rw [mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL.ne')), mul_one]
      · exact mul_zero _

/-- On conserving labels the normalized quadratic leaf is affine in
the common momentum, with a volume-independent chirality restriction. -/
theorem quadraticModeExpansion_normalizedBoundary_of_conserves
    (c0 : ℝ) {L : ℝ} (hL : 0 < L) (c : ℝ → ℂ) (r : ℝ → LocalValues)
    (w : ℤˣ) (ext : Fin 2 → Fin (irDim c0 L))
    (hcons : doubledModeMomentum c0 L (ext 0) = doubledModeMomentum c0 L (ext 1)) :
    let m := ((irEquiv c0 L).symm (ext 0)).1
    (L : ℂ)^2 * (quadraticModeExpansion c0 c r).boundaryWeight L w ext =
      if ∀ j, ((irEquiv c0 L).symm (ext j)).2 = w then
        c L * ((r L).nu w + ((adaptedMode L m.val).1 : ℂ) * ((r L).grad w).1 +
          ((adaptedMode L m.val).2 : ℂ) * ((r L).grad w).2)
      else 0 := by
  intro m
  have hm : m = ((irEquiv c0 L).symm (ext 1)).1 := by
    have hx := congrArg Prod.fst hcons
    have hy := congrArg Prod.snd hcons
    simp only [doubledModeMomentum] at hx hy
    apply Subtype.ext
    exact Prod.ext (by dsimp only [m]; omega) (by dsimp only [m]; omega)
  let F := (r L).nu w + ((adaptedMode L m.val).1 : ℂ) * ((r L).grad w).1 +
    ((adaptedMode L m.val).2 : ℂ) * ((r L).grad w).2
  have hw := quadraticModeExpansion_boundaryWeight c0 L c r w ext
  change _ = (if ext 0 = ext 1 ∧ ((irEquiv c0 L).symm (ext 0)).2 = w then
    c L * ((L : ℂ)^2)⁻¹ * F else 0) at hw
  by_cases hχ : ∀ j, ((irEquiv c0 L).symm (ext j)).2 = w
  · have he : ext 0 = ext 1 := (irEquiv c0 L).symm.injective
      (Prod.ext hm ((hχ 0).trans (hχ 1).symm))
    have h := And.intro he (hχ 0)
    simp only [h, hχ] at hw ⊢
    rw [hw]
    change (L : ℂ)^2 * (c L * ((L : ℂ)^2)⁻¹ * F) = c L * F
    rw [← mul_assoc, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL.ne')),
      mul_one]
  · have h : ¬ (ext 0 = ext 1 ∧ ((irEquiv c0 L).symm (ext 0)).2 = w) := by
      intro he
      apply hχ
      intro j
      fin_cases j
      · exact he.2
      · exact he.1 ▸ he.2
    simp only [h, hχ, ite_false] at hw ⊢
    exact congrArg ((L : ℂ)^2 * ·) hw |>.trans (mul_zero _)

end TiltedIsing.Impl.Reference.GMT20Parameters
