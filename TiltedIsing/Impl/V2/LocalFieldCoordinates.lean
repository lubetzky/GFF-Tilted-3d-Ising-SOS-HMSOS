-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Frozen.V2.Defs.LocalFieldBorel
public import TiltedIsing.Frozen.V2.Defs.LocalFieldCoord
import TiltedIsing.Impl.V2.LocalFieldPolish
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Coordinates and uniqueness of probability laws on the local Sobolev carrier -/

open MeasureTheory Set

namespace TiltedIsing.V2

local notation "CoordIndex" => ℕ × ((ℤ × ℤ) × Bool)

private theorem continuous_coord {s : ℝ} {χ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (ji : CoordIndex) : Continuous (fun z : LocalField s χ => z.coord ji.1 ji.2) :=
  (lp.evalCLM ℝ (fun _ : (ℤ × ℤ) × Bool => ℝ) 2 ji.2).continuous.comp
    ((continuous_apply ji.1).comp continuous_subtype_val)

public section

/-- The countable family of coordinates is a measurable embedding of the local field. -/
theorem LocalField.measurableEmbedding_coords
    {s : ℝ} {χ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} :
    MeasurableEmbedding (fun (z : LocalField s χ) (ji : CoordIndex) => z.coord ji.1 ji.2) := by
  apply (continuous_pi fun ji => continuous_coord (s := s) (χ := χ) ji).measurableEmbedding
  intro z w hzw
  exact Subtype.ext (funext fun j => lp.ext (funext fun i => congrFun hzw (j, i)))

/-- Finite-dimensional coordinate marginals determine the probability law of a local field. -/
theorem LocalField.probabilityMeasure_ext
    {s : ℝ} {χ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (μ ν : ProbabilityMeasure (LocalField s χ))
    (h : ∀ (m : ℕ) (ji : Fin m → CoordIndex),
      (μ : Measure (LocalField s χ)).map
          (fun z => (WithLp.toLp 2 (fun a => z.coord (ji a).1 (ji a).2) :
            EuclideanSpace ℝ (Fin m))) =
        (ν : Measure (LocalField s χ)).map
          (fun z => (WithLp.toLp 2 (fun a => z.coord (ji a).1 (ji a).2) :
            EuclideanSpace ℝ (Fin m)))) :
    μ = ν := by
  classical
  let coords (z : LocalField s χ) (ji : CoordIndex) := z.coord ji.1 ji.2
  have he : MeasurableEmbedding coords := LocalField.measurableEmbedding_coords
  apply Subtype.ext
  apply he.map_injective
  change (μ : Measure (LocalField s χ)).map coords = (ν : Measure (LocalField s χ)).map coords
  have : IsFiniteMeasure ((μ : Measure (LocalField s χ)).map coords) :=
    Measure.isFiniteMeasure_map _ _
  refine ext_of_generate_finite (measurableCylinders (fun _ : CoordIndex => ℝ))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ (by simp)
  intro C hC
  obtain ⟨t, S, hS, rfl⟩ := (mem_measurableCylinders C).mp hC
  let e : t ≃ Fin (Fintype.card t) := Fintype.equivFin t
  let ji (a : Fin (Fintype.card t)) : CoordIndex := e.symm a
  let projection (z : LocalField s χ) : EuclideanSpace ℝ (Fin (Fintype.card t)) :=
    WithLp.toLp 2 (fun a => coords z (ji a))
  let restore (u : EuclideanSpace ℝ (Fin (Fintype.card t))) (i : t) : ℝ := u (e i)
  have hrestore : Measurable restore :=
    (continuous_pi fun i => PiLp.continuous_apply 2 (fun _ => ℝ) (e i)).measurable
  have hprojection : Measurable projection :=
    (PiLp.continuous_toLp 2 (fun _ => ℝ)).measurable.comp
      (Measurable.of_eval fun a => measurable_pi_apply (ji a) |>.comp he.measurable)
  have hpre : projection ⁻¹' (restore ⁻¹' S) = coords ⁻¹' cylinder t S := by
    have hcomp (z : LocalField s χ) : restore (projection z) = t.restrict (coords z) := by
      funext i
      change coords z (↑(e.symm (e i))) = coords z i
      rw [Equiv.symm_apply_apply]
    ext z
    simp only [mem_preimage, mem_cylinder, hcomp]
  simp only [Measure.map_apply he.measurable (hS.cylinder t), ← hpre]
  simpa only [Measure.map_apply hprojection (hrestore hS)] using
    congrArg (fun M : Measure (EuclideanSpace ℝ (Fin (Fintype.card t))) =>
      M (restore ⁻¹' S)) (show (μ : Measure _).map projection = (ν : Measure _).map projection from h _ ji)

end

end TiltedIsing.V2
