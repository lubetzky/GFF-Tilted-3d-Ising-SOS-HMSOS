-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarActualArityBudget
public import TiltedIsing.Impl.RG.ReferenceUVTorusCanonicalDegrees
import Mathlib.Tactic

/-! # The source-free exterior chart for comparing all local sectors -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- All positive even source-free degrees at order (r), including
both local sectors. -/
@[expose] def referencePlanar_p115_sourceFreeDegrees (r : ℕ) : Finset ℕ :=
  (Finset.range (4*r+1)).filter (fun f => 2 ≤ f ∧ Even f)

/-- One exterior representative for each of the source-free degrees. -/
@[expose] def referencePlanar_p115_canonicalExteriors (r : ℕ) :
    Finset (Finset (Fin (2*(2*r)))) :=
  (referencePlanar_p115_sourceFreeDegrees r).image (referenceUV_exteriorPrefix (2*r))

/-- The canonical chart does not count any fermion degree twice. -/
theorem referencePlanar_p115_canonicalExteriors_card_inj (r : ℕ) :
    Set.InjOn Finset.card
      (↑(referencePlanar_p115_canonicalExteriors r) : Set (Finset (Fin (2*(2*r))))) := by
  intro u hu v hv he
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hv
  have hf' := Finset.mem_range.mp (Finset.mem_filter.mp hf).1
  have hg' := Finset.mem_range.mp (Finset.mem_filter.mp hg).1
  rw [referenceUV_exteriorPrefix_card (by omega), referenceUV_exteriorPrefix_card (by omega)] at he
  rw [he]

/-- Every exterior representative has positive even degree. -/
theorem referencePlanar_p115_canonicalExteriors_mem (r : ℕ)
    (u : referencePlanar_p115_canonicalExteriors r) : 2 ≤ u.val.card ∧ Even u.val.card := by
  obtain ⟨f, hf, he⟩ := Finset.mem_image.mp u.property
  have hf' := Finset.mem_range.mp (Finset.mem_filter.mp hf).1
  rw [← he, referenceUV_exteriorPrefix_card (by omega)]
  exact (Finset.mem_filter.mp hf).2

/-- The common pin for the canonical source-free exterior word. -/
@[expose] def referencePlanar_p115_canonicalPin (r : ℕ) (u : referencePlanar_p115_canonicalExteriors r) :
    Fin u.val.card ⊕ Fin 0 :=
  finSumFinEquiv.symm ⟨0, by have h := (referencePlanar_p115_canonicalExteriors_mem r u).1; omega⟩

/-- The finite exterior chart is exactly the full degree sum for a
family supported within the available bare fermion slots. -/
theorem referencePlanar_p115_canonicalDegreeMass_eq
    (r : ℕ) (A : ℝ)
    (X : ∀ (_r q f : ℕ), (Fin q → Bool) → (Fin f → Bool × Bool) → (Fin f ⊕ Fin q) → ℝ≥0∞)
    (hX : ∀ f, 4*r < f → referencePlanar_p115_inputMass A X r 0 f = 0) :
    (∑ u : referencePlanar_p115_canonicalExteriors r, ENNReal.ofReal (A^u.val.card) *
      ∑ α : Fin u.val.card → Bool × Bool,
        X r 0 u.val.card Fin.elim0 α (referencePlanar_p115_canonicalPin r u)) =
      ∑' f, referencePlanar_p115_inputMass A X r 0 f := by
  classical
  let U := referencePlanar_p115_canonicalExteriors r
  let m f := referencePlanar_p115_inputMass A X r 0 f
  calc
    _ = ∑ u : U, m u.val.card := by
      apply Finset.sum_congr rfl
      intro u _
      unfold m referencePlanar_p115_inputMass
      rw [dite_eq_left (referencePlanar_p115_canonicalExteriors_mem r u)]
      let F (c : Fin 0 → Bool) :=
        ∑ β, X r 0 u.val.card c β (referencePlanar_p115_canonicalPin r u)
      change ENNReal.ofReal (A^u.val.card) * F Fin.elim0 =
        ENNReal.ofReal (A^u.val.card) * ∑ c, F c
      rw [Fintype.sum_subsingleton F Fin.elim0]
    _ = ∑ f ∈ referencePlanar_p115_sourceFreeDegrees r, m f := by
      rw [← Finset.attach_eq_univ, Finset.sum_attach U (fun u => m u.card)]
      unfold U referencePlanar_p115_canonicalExteriors
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro f hf
        have hf' := Finset.mem_range.mp (Finset.mem_filter.mp hf).1
        rw [referenceUV_exteriorPrefix_card (by omega)]
      · intro f hf g hg he
        have hf' := Finset.mem_range.mp (Finset.mem_filter.mp hf).1
        have hg' := Finset.mem_range.mp (Finset.mem_filter.mp hg).1
        have he' := congrArg Finset.card he
        rwa [referenceUV_exteriorPrefix_card (by omega), referenceUV_exteriorPrefix_card (by omega)] at he'
    _ = _ := by
      symm
      apply tsum_eq_sum
      intro f hf
      by_cases he : 2 ≤ f ∧ Even f
      · have hgt : 4*r < f := by
          by_contra! h
          exact hf (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), he⟩)
        exact hX f hgt
      · simp only [referencePlanar_p115_inputMass, dite_eq_right he]

end TiltedIsing.Impl.RG
