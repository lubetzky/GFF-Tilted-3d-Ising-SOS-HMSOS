-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarConvolution
public import TiltedIsing.Impl.RG.ReferenceUVTorusWrappedMeasure
import Mathlib.Tactic

/-! # Displacement measures for the scalar two-source sector -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The second source position relative to the first, as a periodic
displacement on the torus. -/
@[expose] def referenceUV_torusScalarDisplacement (L : ℝ)
    (x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) : ReferenceUVSquareTorus L :=
  referenceUV_toSquareTorus L (x (.inr 1)-x (.inr 0))

theorem referenceUV_torusScalarDisplacement_measurable (L : ℝ) :
    Measurable (referenceUV_torusScalarDisplacement L) :=
  (referenceUV_toSquareTorus_measurable L).comp ((measurable_pi_apply _).sub (measurable_pi_apply _))

/-- The full two-point chart weight equals the edge weight of the
periodic displacement. -/
theorem referenceUV_torusSteinerWeight_eq_scalarEdgeWeight (L : ℝ) [Fact (0 < L)]
    (κ : ℝ) (x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) :
    referenceUV_torusSteinerWeight L κ x =
      referenceUV_torusScalarEdgeWeight L κ (referenceUV_torusScalarDisplacement L x) := by
  classical
  let a := referenceUV_toSquareTorus L (x (.inr 1))
  let b := referenceUV_toSquareTorus L (x (.inr 0))
  have hd : referenceUV_torusScalarDisplacement L x = a-b := rfl
  have hs : Finset.univ.image (fun i => referenceUV_toSquareTorus L (x i)) = {a,b} := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      rcases i with i | i
      · exact Fin.elim0 i
      · fin_cases i
        · exact Or.inr rfl
        · exact Or.inl rfl
    · rintro (rfl | rfl)
      · exact ⟨.inr 1,rfl⟩
      · exact ⟨.inr 0,rfl⟩
  rw [referenceUV_torusSteinerWeight, referenceUV_steinerTupleWeight, hs,
    referenceUV_steinerWeight, referenceUV_steinerLength_pair, Finset.coe_insert, Finset.coe_singleton,
    Metric.diam_pair, referenceUV_torusScalarEdgeWeight, hd, referenceUV_edgeWeight, dist_eq_norm]

/-- Taking the relative displacement can only decrease the weighted
variation of a signed two-source measure. -/
theorem referenceUV_torusScalarDisplacement_weightedVariation_le
    (L : ℝ) [Fact (0 < L)] (κ : ℝ)
    (μ : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ) :
    (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z
      ∂(μ.map (referenceUV_torusScalarDisplacement L)).variation) ≤
      ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂μ.variation := by
  refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans_eq ?_
  rw [lintegral_map (referenceUV_torusScalarEdgeWeight_measurable L κ)
    (referenceUV_torusScalarDisplacement_measurable L)]
  exact lintegral_congr fun x => (referenceUV_torusSteinerWeight_eq_scalarEdgeWeight L κ x).symm

/-- The scalar displacement is unchanged by the change of anchor. -/
theorem referenceUV_torusScalarDisplacement_wrap (L : ℝ) [Fact (0 < L)]
    (j : Fin 0 ⊕ Fin 2) (x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) :
    referenceUV_torusScalarDisplacement L (referenceUV_wrapReanchor L j x) =
      referenceUV_torusScalarDisplacement L x := by
  let Q := referenceUV_toSquareTorus L
  have h (i : Fin 0 ⊕ Fin 2) : Q (referenceUV_wrapReanchor L j x i) = Q (x i)-Q (x j) :=
    referenceUV_squareCellLift_quotient L _
  change Q (referenceUV_wrapReanchor L j x (.inr 1)) -
    Q (referenceUV_wrapReanchor L j x (.inr 0)) = Q (x (.inr 1))-Q (x (.inr 0))
  rw [h, h]
  abel

/-- Pushing the scalar measure to its displacement forgets the choice
of pin. There are no lift signs with zero fermions. -/
theorem referenceUV_torusScalarDisplacement_map_reanchor (L : ℝ) [Fact (0 < L)]
    (j : Fin 0 ⊕ Fin 2) (μ : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ) :
    (referenceUV_wrappedCoefficientReanchor L j μ).map (referenceUV_torusScalarDisplacement L) =
      μ.map (referenceUV_torusScalarDisplacement L) := by
  have hs : referenceUV_positiveWrap L j = Set.univ := by
    ext x
    simp [referenceUV_positiveWrap, referenceUV_liftSign]
  change ((μ.restrict (referenceUV_positiveWrap L j) -
    μ.restrict (referenceUV_positiveWrap L j)ᶜ).map (referenceUV_wrapReanchor L j)).map
    (referenceUV_torusScalarDisplacement L) = _
  rw [hs, Set.compl_univ, VectorMeasure.restrict_univ, VectorMeasure.restrict_empty, sub_zero]
  ext S hS
  rw [VectorMeasure.map_apply _ (referenceUV_torusScalarDisplacement_measurable L) hS,
    VectorMeasure.map_apply _ (referenceUV_wrapReanchor_measurable L j)
      (referenceUV_torusScalarDisplacement_measurable L hS),
    VectorMeasure.map_apply _ (referenceUV_torusScalarDisplacement_measurable L) hS]
  congr 1
  ext x
  simp only [Set.mem_preimage, referenceUV_torusScalarDisplacement_wrap]

end TiltedIsing.Impl.RG
