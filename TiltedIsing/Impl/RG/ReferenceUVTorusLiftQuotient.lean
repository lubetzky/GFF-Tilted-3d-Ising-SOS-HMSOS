-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusLiftMeasure
public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientSourceOperations
import Mathlib.Tactic

/-! # Absolute torus coefficients and periodic source operations

Relative positions on the torus are common to the two signed
charts. Source traces and the relative displacements of the marked
source product use periodic potentials.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

theorem referenceUV_toSquareTorus_add_image (L : ℝ) (x : ℝ × ℝ) (a : ℤ × ℤ) :
    referenceUV_toSquareTorus L (x + referenceUV_imageDisplacement L a) =
      referenceUV_toSquareTorus L x := by
  have h (u : ℝ) (b : ℤ) : ((u + L * (b : ℝ) : ℝ) : AddCircle L) = u := by
    rw [mul_comm L, ← zsmul_eq_mul, AddCircle.coe_add, AddCircle.coe_zsmul,
      AddCircle.coe_period, smul_zero, add_zero]
  exact Prod.ext (h x.1 a.1) (h x.2 a.2)

theorem referenceUV_toSquareTorus_measurable (L : ℝ) :
    Measurable (referenceUV_toSquareTorus L) :=
  ((((AddCircle.continuous_mk' L).comp continuous_fst).prodMk
    ((AddCircle.continuous_mk' L).comp continuous_snd))).measurable

/-- Quotient of the full relative configuration at the chosen slot. -/
@[expose] def referenceUV_relativeTorusPositions {I : Type*} (L : ℝ) (j : I)
    (x : I → ℝ × ℝ) : I → ReferenceUVSquareTorus L :=
  fun i => referenceUV_toSquareTorus L (x i - x j)

theorem referenceUV_relativeTorusPositions_measurable {I : Type*} (L : ℝ) (j : I) :
    Measurable (referenceUV_relativeTorusPositions L j) :=
  Measurable.of_eval fun i => (referenceUV_toSquareTorus_measurable L).comp
    ((measurable_pi_apply i).sub (measurable_pi_apply j))

theorem referenceUV_relativeTorusPositions_add_images {I : Type*} (L : ℝ) (j : I)
    (x : I → ℝ × ℝ) (t : ℝ × ℝ) (a : I → ℤ × ℤ) :
    referenceUV_relativeTorusPositions L j
        (fun i => x i + t + referenceUV_imageDisplacement L (a i)) =
      referenceUV_relativeTorusPositions L j x := by
  funext i
  have hd :
      (x i + t + referenceUV_imageDisplacement L (a i)) -
          (x j + t + referenceUV_imageDisplacement L (a j)) =
        x i - x j + referenceUV_imageDisplacement L (a i - a j) := by
    apply Prod.ext <;>
      simp only [referenceUV_imageDisplacement, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, Int.cast_sub] <;> ring
  exact congrArg (referenceUV_toSquareTorus L) hd |>.trans
    (referenceUV_toSquareTorus_add_image L _ _)

/-- Pushing variation down to relative torus coordinates gives exactly
the same measure in every chart related. -/
theorem ReferenceUVSignedReanchor.variation_map_relativeTorus {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {f q : ℕ}
    {L : ℝ} {x : X → (Fin f ⊕ Fin q) → ℝ × ℝ} {y : Y → (Fin f ⊕ Fin q) → ℝ × ℝ}
    {e : X ≃ᵐ Y} {a : X → (Fin f ⊕ Fin q) → ℤ × ℤ} {t : X → ℝ × ℝ}
    {μ : VectorMeasure X ℂ} {ν : VectorMeasure Y ℂ} [IsFiniteMeasure μ.variation]
    (h : ReferenceUVSignedReanchor L x y e a t μ ν)
    (ha : Measurable fun z => referenceUV_liftSign (a z))
    (hy : Measurable y) (j : Fin f ⊕ Fin q) :
    ν.variation.map (referenceUV_relativeTorusPositions L j ∘ y) =
      μ.variation.map (referenceUV_relativeTorusPositions L j ∘ x) := by
  have hy' := (referenceUV_relativeTorusPositions_measurable L j).comp hy
  have hp : (referenceUV_relativeTorusPositions L j ∘ y) ∘ e =
      referenceUV_relativeTorusPositions L j ∘ x := by
    funext z
    simp only [Function.comp_apply]
    rw [show y (e z) = _ from funext (h.1 z), referenceUV_relativeTorusPositions_add_images]
  rw [h.variation ha, Measure.map_map hy' e.measurable, hp]

/-- The potential in an opposite-source trace is invariant under the
input change of lifts, even when the deleted source positions collide. -/
theorem referenceUV_sourcePairDisplacement_add_images {f q : ℕ} (L : ℝ)
    (x : (Fin f ⊕ Fin (q+2)) → ℝ × ℝ) (t : ℝ × ℝ)
    (a : (Fin f ⊕ Fin (q+2)) → ℤ × ℤ) :
    referenceUV_sourcePairDisplacement L
        (fun i => x i + t + referenceUV_imageDisplacement L (a i)) =
      referenceUV_sourcePairDisplacement L x :=
  congrFun (referenceUV_relativeTorusPositions_add_images L
    (Sum.inr (Fin.natAdd q 1)) x t a) (Sum.inr (Fin.natAdd q 0))

/-- Deleting the appended pair leaves exactly the original fermion
character. This identity is independent of the selected source images. -/
theorem referenceUV_liftSign_keepSourcePair {f q : ℕ}
    (a : Fin f ⊕ Fin (q+2) → ℤ × ℤ) :
    referenceUV_liftSign (a ∘ referenceUV_keepSourcePair) = referenceUV_liftSign a := rfl

/-- Re-pinning the restored product on a common lift only changes the
relative origin. Both deleted source positions have already been used
in the relative displacement of the two factors. -/
theorem referenceUV_reanchor_restoreSourceProduct {f₁ f₂ q₁ q₂ : ℕ}
    (j k : Fin (f₁+f₂) ⊕ Fin (q₁+q₂))
    (p : ((Fin f₁ ⊕ Fin (q₁+1)) → ℝ × ℝ) ×
      ((Fin f₂ ⊕ Fin (q₂+1)) → ℝ × ℝ) × (ℝ × ℝ)) :
    referenceUV_reanchor k (referenceUV_restoreSourceProduct j p) =
      referenceUV_restoreSourceProduct k p :=
  referenceUV_reanchor_reanchor j k _

/-- Moving the output anchor on a common lift commutes with the source
trace as an equality of coefficient measures. -/
theorem referenceUV_torusSourcePairTrace_reanchor {f q : ℕ}
    (L : ℝ) (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (j k : Fin f ⊕ Fin q)
    (μ : VectorMeasure ((Fin f ⊕ Fin (q+2)) → ℝ × ℝ) ℂ) :
    (referenceUV_torusSourcePairTrace L v χ j μ).map (referenceUV_reanchor k) =
      referenceUV_torusSourcePairTrace L v χ k μ := by
  have hm (i : Fin f ⊕ Fin q) : Measurable (referenceUV_dropSourcePair i) :=
    (referenceUV_reanchor_measurable i).comp
      (Measurable.of_eval fun t => measurable_pi_apply (referenceUV_keepSourcePair t))
  unfold referenceUV_torusSourcePairTrace referenceUV_traceSourcePair
  apply VectorMeasure.ext
  intro U hU
  rw [VectorMeasure.map_apply _ (referenceUV_reanchor_measurable k) hU,
    VectorMeasure.map_apply _ (hm j) ((referenceUV_reanchor_measurable k) hU),
    VectorMeasure.map_apply _ (hm k) hU]
  congr 1
  ext x
  simp only [Set.mem_preimage, referenceUV_dropSourcePair, referenceUV_reanchor_reanchor]

/-- Moving the output anchor on a common lift commutes with the source
product as an equality of coefficient measures. -/
theorem referenceUV_torusSourceProductOnChart_reanchor {f₁ f₂ q₁ q₂ : ℕ}
    (L : ℝ) (v : ReferenceUVSquareTorus L → ℂ)
    (j k : Fin (f₁+f₂) ⊕ Fin (q₁+q₂))
    (μ : VectorMeasure ((Fin f₁ ⊕ Fin (q₁+1)) → ℝ × ℝ) ℂ)
    (ν : VectorMeasure ((Fin f₂ ⊕ Fin (q₂+1)) → ℝ × ℝ) ℂ) :
    (referenceUV_torusSourceProductOnChart L v j μ ν).map (referenceUV_reanchor k) =
      referenceUV_torusSourceProductOnChart L v k μ ν := by
  unfold referenceUV_torusSourceProductOnChart referenceUV_joinCoefficients
  apply VectorMeasure.ext
  intro U hU
  rw [VectorMeasure.map_apply _ (referenceUV_reanchor_measurable k) hU,
    VectorMeasure.map_apply _ (referenceUV_restoreSourceProduct_measurable j)
      ((referenceUV_reanchor_measurable k) hU),
    VectorMeasure.map_apply _ (referenceUV_restoreSourceProduct_measurable k) hU]
  congr 1
  ext x
  simp only [Set.mem_preimage, referenceUV_reanchor_restoreSourceProduct]

end TiltedIsing.Impl.RG
