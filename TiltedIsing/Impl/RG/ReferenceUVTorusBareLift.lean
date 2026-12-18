-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusLiftQuotient
import Mathlib.Tactic

/-! # The bare selected BBF density

The two occurrences of a bare density have the same site. When that
site changes lift, the product of their characters is one. The
contracted occurrences therefore contribute the same sign as the
retained occurrences. The retained subset is never identified with a
set of sites, so this calculation includes coincident external legs.
-/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Classical Grassmann

private def bareSiteColour {r q : ℕ} (z : JetKernelOneStepInputSlots
    (referenceUV_bareDegree r q)) : Fin (2*r+q) × Fin 2 :=
  (referenceUV_bareSite z, ⟨z.2.val % 2, Nat.mod_lt _ (by decide)⟩)

private def bareSiteColourInv {r q : ℕ} (p : Fin (2*r+q) × Fin 2) :
    JetKernelOneStepInputSlots (referenceUV_bareDegree r q) := by
  by_cases hp : p.1.val < 2*r
  · let i : Fin (r+q) := ⟨p.1.val / 2, by omega⟩
    exact ⟨i, ⟨2*(p.1.val % 2)+p.2.val, by
      have hi : i.val < r := by dsimp [i]; omega
      rw [referenceUV_bareDegree, ite_eq_left hi]
      have := p.2.isLt
      omega⟩⟩
  · let i : Fin (r+q) := ⟨p.1.val-r, by have := p.1.isLt; omega⟩
    exact ⟨i, ⟨p.2.val, by
      have hi : ¬ i.val < r := by dsimp [i]; omega
      rw [referenceUV_bareDegree, ite_eq_right hi]
      exact p.2.isLt⟩⟩

private theorem bareSiteColour_leftInverse {r q : ℕ} :
    Function.LeftInverse (@bareSiteColourInv r q) (@bareSiteColour r q) := by
  rintro ⟨i, k⟩
  by_cases hi : i.val < r
  · have hk : k.val < 4 :=
      lt_of_lt_of_eq k.isLt (show referenceUV_bareDegree r q i = 4 from ite_eq_left hi)
    have hsite : (bareSiteColour (⟨i,k⟩ : JetKernelOneStepInputSlots
        (referenceUV_bareDegree r q))).1.val = 2*i.val+k.val/2 := by
      simp [bareSiteColour, referenceUV_bareSite, hi]
    have hin : 2*i.val+k.val/2 < 2*r := by omega
    have hin' : (bareSiteColour (⟨i,k⟩ : JetKernelOneStepInputSlots
        (referenceUV_bareDegree r q))).1.val < 2*r := by
      rw [hsite]
      exact hin
    unfold bareSiteColourInv
    rw [dite_eq_left hin']
    apply Sigma.ext
    · apply Fin.ext
      simp only [hsite]
      omega
    · refine (Fin.heq_ext_iff (congrArg (referenceUV_bareDegree r q) (Fin.ext ?_))).2 ?_
      · change (bareSiteColour (⟨i,k⟩ : JetKernelOneStepInputSlots
          (referenceUV_bareDegree r q))).1.val / 2 = i.val
        omega
      · change 2 * ((bareSiteColour (⟨i,k⟩ : JetKernelOneStepInputSlots
          (referenceUV_bareDegree r q))).1.val % 2) + k.val % 2 = k.val
        omega
  · have hk : k.val < 2 :=
      lt_of_lt_of_eq k.isLt (show referenceUV_bareDegree r q i = 2 from ite_eq_right hi)
    have hsite : (bareSiteColour (⟨i,k⟩ : JetKernelOneStepInputSlots
        (referenceUV_bareDegree r q))).1.val = r+i.val := by
      simp [bareSiteColour, referenceUV_bareSite, hi]
    have hout : ¬ (bareSiteColour (⟨i,k⟩ : JetKernelOneStepInputSlots
        (referenceUV_bareDegree r q))).1.val < 2*r := by rw [hsite]; omega
    unfold bareSiteColourInv
    rw [dite_eq_right hout]
    apply Sigma.ext
    · apply Fin.ext
      simp only [hsite]
      omega
    · refine (Fin.heq_ext_iff (congrArg (referenceUV_bareDegree r q) (Fin.ext ?_))).2 ?_
      · change (bareSiteColour (⟨i,k⟩ : JetKernelOneStepInputSlots
          (referenceUV_bareDegree r q))).1.val - r = i.val
        omega
      · change k.val % 2 = k.val
        omega

private theorem bareSiteColour_rightInverse {r q : ℕ} :
    Function.RightInverse (@bareSiteColourInv r q) (@bareSiteColour r q) := by
  intro p
  have hk := p.2.isLt
  by_cases hp : p.1.val < 2*r
  · have hi : p.1.val / 2 < r := by omega
    unfold bareSiteColourInv
    rw [dite_eq_left hp]
    apply Prod.ext <;> apply Fin.ext <;>
      simp [bareSiteColour, referenceUV_bareSite, hi] <;> omega
  · have hi : ¬ p.1.val - r < r := by omega
    unfold bareSiteColourInv
    rw [dite_eq_right hp]
    apply Prod.ext <;> apply Fin.ext <;>
      simp [bareSiteColour, referenceUV_bareSite, hi] <;> omega

private def bareSiteColourEquiv {r q : ℕ} :
    JetKernelOneStepInputSlots (referenceUV_bareDegree r q) ≃ Fin (2*r+q) × Fin 2 :=
  ⟨bareSiteColour, bareSiteColourInv, bareSiteColour_leftInverse, bareSiteColour_rightInverse⟩

/-- The product of site-image signs over all occurrences in the bare
action is one, since each site occurs in a density with two legs. -/
theorem referenceUV_bareSiteSign_prod {r q : ℕ} (a : Fin (2*r+q) → ℤ × ℤ) :
    (∏ z : JetKernelOneStepInputSlots (referenceUV_bareDegree r q),
      referenceDensityTorusImageSign (a (referenceUV_bareSite z))) = 1 := by
  rw [Fintype.prod_equiv bareSiteColourEquiv
    (fun z => referenceDensityTorusImageSign (a (referenceUV_bareSite z)))
    (fun p => referenceDensityTorusImageSign (a p.1))
    (fun _ => rfl), Fintype.prod_prod_type]
  apply Finset.prod_eq_one
  intro i _
  simpa [Fin.prod_univ_two, pow_two] using referenceUV_imageSign_sq (a i)

/-- A selected marked density transforms by precisely the outgoing
fermion character when each bare site chooses a new image. -/
theorem referenceUV_bareMarkedDensity_add_siteImages
    {r q f : ℕ} (L : ℝ) (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (M : ℕ) (h : ℤ) (n : ℕ)
    (S : Finset (ForestPair (Fin (r+q))))
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length)
    (x : ReferenceUVBarePositions r q) (a : Fin (2*r+q) → ℤ × ℤ) :
    let A := referenceUV_bareSelectedCoefficient L v χ s j
    A.markedDensity L hL M h n S H (fun i => x i + referenceUV_imageDisplacement L (a i)) =
      referenceUV_liftSign (a ∘ Sum.elim
        (referenceUV_bareSite ∘ referenceUV_bareRetainedSlot s) referenceUV_bareSource) *
      A.markedDensity L hL M h n S H x := by
  let role := referenceUV_bareRole s.val
  let k := firstTreeRoleCount role .fastBlack
  have hs := (Finset.mem_filter.mp s.property).2
  let e := (firstTreeBalancedRoleEnum role hs.1).trans
    (jetKernelOneStepInputEnum (referenceUV_bareDegree r q)).symm
  let site := referenceUV_bareSite ∘ e
  let b := fun i : Fin k => site (Fin.castAdd _ (Fin.castAdd k i))
  let w := fun i : Fin k => site (Fin.castAdd _ (Fin.natAdd k i))
  let B := ∏ i : Fin k, referenceDensityTorusImageSign (a (b i))
  let W := ∏ i : Fin k, referenceDensityTorusImageSign (a (w i))
  let E := ∏ i : Fin f, referenceDensityTorusImageSign
    (a (referenceUV_bareSite (referenceUV_bareRetainedSlot s i)))
  have hprod : B * W * E = 1 := by
    have hp := (Fintype.prod_equiv e _ (fun (z : JetKernelOneStepInputSlots
      (referenceUV_bareDegree r q)) => referenceDensityTorusImageSign
        (a (referenceUV_bareSite z))) (fun _ => rfl)).trans (referenceUV_bareSiteSign_prod a)
    rw [Fin.prod_univ_add, Fin.prod_univ_add] at hp
    have he : (∏ i : Fin (firstTreeRoleCount role .external),
        referenceDensityTorusImageSign (a (site (Fin.natAdd (k+k) i)))) = E := by
      apply Fintype.prod_equiv (finCongr hs.2)
      intro i
      simp only [referenceUV_bareRetainedSlot, Function.comp_apply, site, e,
        Equiv.trans_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
      rfl
    change B * W * (∏ i : Fin (firstTreeRoleCount role .external),
      referenceDensityTorusImageSign (a (site (Fin.natAdd (k+k) i)))) = 1 at hp
    rw [he] at hp
    exact hp
  have he : E ^ 2 = 1 := by
    rw [show E ^ 2 =
        ∏ i : Fin f, referenceDensityTorusImageSign
          (a (referenceUV_bareSite (referenceUV_bareRetainedSlot s i))) ^ 2 by
      simp only [E, pow_two, Finset.prod_mul_distrib]]
    simp [referenceUV_imageSign_sq]
  have hsign : B * W = E := by
    calc
      B * W = (B * W) * E ^ 2 := by rw [he, mul_one]
      _ = (B * W * E) * E := by ring
      _ = E := by rw [hprod, one_mul]
  dsimp only [ReferenceUVSelectedCoefficient.markedDensity]
  rw [show referenceUV_liftSign (a ∘ Sum.elim
      (referenceUV_bareSite ∘ referenceUV_bareRetainedSlot s) referenceUV_bareSource) = E from rfl]
  rw [← hsign]
  exact referenceUV_markedDensity_add_images _ _ _ S H L hL M h n _ _
    (x ∘ b) (x ∘ w) (a ∘ b) (a ∘ w)

end TiltedIsing.Impl.RG
