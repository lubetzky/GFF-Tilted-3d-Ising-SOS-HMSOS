-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusCellLift
public import TiltedIsing.Impl.RG.ReferenceUVTorusBareLift
import Mathlib.Tactic

/-! # Re-pinning the bare positions in the actual BBF terms

Re-pinning the joint bare Haar law subtracts a common position
and then chooses new representatives. The potential is invariant and
the covariance produces the retained fermion character.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The explicit image indices used to put a relative configuration
back in the central square. -/
@[expose] noncomputable def referenceUV_wrapImages {I : Type*} (L : ℝ) [Fact (0 < L)]
    (j : I) (x : I → ℝ × ℝ) : I → ℤ × ℤ :=
  fun i => referenceUV_liftImageIndex L (x i - x j) (referenceUV_wrapReanchor L j x i)

theorem referenceUV_wrapImages_measurable {I : Type*} (L : ℝ) [Fact (0 < L)] (j : I) :
    Measurable (referenceUV_wrapImages L j) := by
  apply Measurable.of_eval
  intro i
  exact (referenceUV_liftImageIndex_measurable L).comp
    (((measurable_pi_apply i).sub (measurable_pi_apply j)).prodMk
      ((measurable_pi_apply i).comp (referenceUV_wrapReanchor_measurable L j)))

/-- The position identifications for a bare selection. Keeping them as
a map of slots retains the multiplicities at every density site. -/
@[expose] noncomputable def referenceUV_bareOutputSites {r q f : ℕ}
    (s : {s // s ∈ referenceUV_bareSelections r q f}) :
    (Fin f ⊕ Fin q) → Fin (2*r+q) :=
  Sum.elim (referenceUV_bareSite ∘ referenceUV_bareRetainedSlot s) referenceUV_bareSource

private theorem bare_markedDensity_translate
    {r q f : ℕ} (L : ℝ) (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (M : ℕ) (h : ℤ) (n : ℕ)
    (S : Finset (ForestPair (Fin (r+q))))
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length)
    (x : ReferenceUVBarePositions r q) (t : ℝ × ℝ) :
    (referenceUV_bareSelectedCoefficient L v χ s j).markedDensity L hL M h n S H
      (fun i => x i + t) =
    (referenceUV_bareSelectedCoefficient L v χ s j).markedDensity L hL M h n S H x := by
  unfold ReferenceUVSelectedCoefficient.markedDensity
  congr 1
  ext a b
  simp only [referenceUV_torusOccurrenceCovariance, Matrix.of_apply]
  split_ifs
  · have hd : (referenceUV_bareSelectedCoefficient L v χ s j).blackPosition (fun i => x i+t) a -
          (referenceUV_bareSelectedCoefficient L v χ s j).whitePosition (fun i => x i+t) b =
        (referenceUV_bareSelectedCoefficient L v χ s j).blackPosition x a -
          (referenceUV_bareSelectedCoefficient L v χ s j).whitePosition x b :=
      add_sub_add_right_eq_sub _ _ _
    rw [hd]
  · rfl

/-- The actual finite marked BBF density at the new pinned site carries
the image character evaluated on the retained slots, even when some
retained and source slots share the same bare coordinate. -/
theorem referenceUV_bareMarkedDensity_wrapReanchor
    {r q f : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j k : Fin f ⊕ Fin q)
    (M : ℕ) (h : ℤ) (n : ℕ)
    (S : Finset (ForestPair (Fin (r+q))))
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length)
    (x : ReferenceUVBarePositions r q) :
    let u := referenceUV_bareOutputSites s
    (referenceUV_bareSelectedCoefficient L v χ s k).markedDensity L hL M h n S H
      (referenceUV_wrapReanchor L (u k) x) =
    referenceUV_liftSign (referenceUV_wrapImages L k (x ∘ u)) *
      (referenceUV_bareSelectedCoefficient L v χ s j).markedDensity L hL M h n S H x := by
  let u := referenceUV_bareOutputSites s
  let y := fun i => x i + -x (u k)
  let a := referenceUV_wrapImages L (u k) x
  have hp : referenceUV_wrapReanchor L (u k) x =
      fun i => y i + referenceUV_imageDisplacement L (a i) := by
    funext i
    exact (referenceUV_wrapReanchor_apply_eq_add_image L (u k) x i).trans
      (by simp only [y, sub_eq_add_neg, a, referenceUV_wrapImages])
  change (referenceUV_bareSelectedCoefficient L v χ s j).markedDensity L hL M h n S H
    (referenceUV_wrapReanchor L (u k) x) = _
  rw [hp, referenceUV_bareMarkedDensity_add_siteImages, bare_markedDensity_translate]
  rfl

end TiltedIsing.Impl.RG
