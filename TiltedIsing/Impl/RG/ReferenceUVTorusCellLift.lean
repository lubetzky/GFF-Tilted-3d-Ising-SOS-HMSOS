-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusBaseChart
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic

/-! # Measurable representatives for the pinned square torus

The upper endpoint convention fixes a single representative of every
torus point. It agrees with the closed square used by the bare Haar
measure up to its null boundary. Differences of two charts give
measurable integer image indices.
-/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

/-- A measurable centered representative of a point on the add circle. -/
@[expose] noncomputable def referenceUV_circleCellLift (L : ℝ) [Fact (0 < L)] (x : AddCircle L) : ℝ :=
  (AddCircle.measurableEquivIoc L (-L/2) x).val

private theorem circleCellLift_measurable (L : ℝ) [Fact (0 < L)] :
    Measurable (referenceUV_circleCellLift L) :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIoc L (-L/2)).measurable

private theorem circleCellLift_quotient (L : ℝ) [Fact (0 < L)] (x : AddCircle L) :
    ((referenceUV_circleCellLift L x : ℝ) : AddCircle L) = x := by
  have h := (AddCircle.measurableEquivIoc L (-L/2)).symm_apply_apply x
  simpa only [referenceUV_circleCellLift, AddCircle.measurableEquivIoc, AddCircle.equivIoc,
    MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk,
    QuotientAddGroup.equivIocMod_symm_apply] using h

private theorem circleCellLift_zero (L : ℝ) [hL : Fact (0 < L)] :
    referenceUV_circleCellLift L 0 = 0 := by
  have h : (0 : ℝ) ∈ Set.Ioc (-L/2) (-L/2+L) := ⟨by linarith [hL.out], by linarith [hL.out]⟩
  have hh := congrArg Subtype.val (AddCircle.equivIoc_coe_eq (p := L) h)
  exact hh

private theorem circleCellLift_preserving (L : ℝ) [Fact (0 < L)] :
    MeasurePreserving (referenceUV_circleCellLift L) volume (volume.restrict (Metric.closedBall 0 (L/2))) := by
  have h₁ := AddCircle.measurePreserving_equivIoc (T := L) (a := -L/2)
  have h₂ := measurePreserving_subtype_coe
    (μa := (volume : Measure ℝ)) (measurableSet_Ioc (a := -L/2) (b := -L/2+L))
  have h := h₂.comp h₁
  change MeasurePreserving (referenceUV_circleCellLift L) volume _ at h
  convert h using 1
  have he : -L/2+L = L/2 := by ring
  rw [he, restrict_Ioc_eq_restrict_Icc, Real.closedBall_eq_Icc]
  congr 1
  ring

/-- A measurable representative in the central square, with one
consistent convention at the period boundary. -/
@[expose] noncomputable def referenceUV_squareCellLift (L : ℝ) [Fact (0 < L)]
    (x : ReferenceUVSquareTorus L) : ℝ × ℝ :=
  (referenceUV_circleCellLift L x.1, referenceUV_circleCellLift L x.2)

theorem referenceUV_squareCellLift_quotient (L : ℝ) [Fact (0 < L)]
    (x : ReferenceUVSquareTorus L) :
    referenceUV_toSquareTorus L (referenceUV_squareCellLift L x) = x :=
  Prod.ext (circleCellLift_quotient L x.1) (circleCellLift_quotient L x.2)

theorem referenceUV_squareCellLift_zero (L : ℝ) [Fact (0 < L)] :
    referenceUV_squareCellLift L 0 = 0 :=
  Prod.ext (circleCellLift_zero L) (circleCellLift_zero L)

theorem referenceUV_squareCellLift_measurable (L : ℝ) [Fact (0 < L)] :
    Measurable (referenceUV_squareCellLift L) :=
  ((circleCellLift_measurable L).comp measurable_fst).prodMk
    ((circleCellLift_measurable L).comp measurable_snd)

theorem referenceUV_squareCellLift_preserving (L : ℝ) [Fact (0 < L)] :
    MeasurePreserving (referenceUV_squareCellLift L) volume
      (volume.restrict (Metric.closedBall 0 (L/2))) := by
  have h := (circleCellLift_preserving L).prod (circleCellLift_preserving L)
  rw [Measure.prod_restrict, closedBall_prod_same] at h
  exact h

/-- Image index of a pair of representatives of the same torus point.
The formula by floors makes the dependence on the two lifts measurable. -/
@[expose] noncomputable def referenceUV_liftImageIndex (L : ℝ) (x y : ℝ × ℝ) : ℤ × ℤ :=
  (⌊(y.1-x.1)/L⌋, ⌊(y.2-x.2)/L⌋)

theorem referenceUV_liftImageIndex_measurable (L : ℝ) :
    Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => referenceUV_liftImageIndex L p.1 p.2) :=
  ((measurable_snd.fst.sub measurable_fst.fst).div_const L).floor.prodMk
    ((measurable_snd.snd.sub measurable_fst.snd).div_const L).floor

theorem referenceUV_add_image_of_quotient_eq (L : ℝ) [hL : Fact (0 < L)]
    (x y : ℝ × ℝ) (h : referenceUV_toSquareTorus L y = referenceUV_toSquareTorus L x) :
    y = x + referenceUV_imageDisplacement L (referenceUV_liftImageIndex L x y) := by
  have hc (u v : ℝ) (hv : (v : AddCircle L) = u) :
      v = u + L * ((⌊(v-u)/L⌋ : ℤ) : ℝ) := by
    have hh : ((v-u : ℝ) : AddCircle L) = 0 := by
      rw [AddCircle.coe_sub, hv, sub_self]
    have hx : ∃ m : ℤ, m • L = v-u := by rwa [AddCircle.coe_eq_zero_iff] at hh
    obtain ⟨m, hm⟩ := hx
    rw [← hm, zsmul_eq_mul, mul_div_cancel_right₀ _ hL.out.ne', Int.floor_intCast]
    rw [zsmul_eq_mul] at hm
    linarith
  exact Prod.ext (hc x.1 y.1 (congrArg Prod.fst h)) (hc x.2 y.2 (congrArg Prod.snd h))

/-- Re-pinning and choosing the representatives for the new frame. -/
@[expose] noncomputable def referenceUV_wrapReanchor {I : Type*}
    (L : ℝ) [Fact (0 < L)] (j : I) (x : I → ℝ × ℝ) : I → ℝ × ℝ :=
  referenceUV_squareCellLift L ∘ referenceUV_relativeTorusPositions L j x

theorem referenceUV_wrapReanchor_measurable {I : Type*} (L : ℝ) [Fact (0 < L)] (j : I) :
    Measurable (referenceUV_wrapReanchor L j) :=
  Measurable.of_eval fun i => (referenceUV_squareCellLift_measurable L).comp
    ((measurable_pi_apply i).comp (referenceUV_relativeTorusPositions_measurable L j))

/-- The square representatives after re-pinning differ from the usual
relative positions by the explicitly measurable choice of images. -/
theorem referenceUV_wrapReanchor_apply_eq_add_image {I : Type*}
    (L : ℝ) [Fact (0 < L)] (j : I) (x : I → ℝ × ℝ) (i : I) :
    referenceUV_wrapReanchor L j x i = (x i - x j) +
      referenceUV_imageDisplacement L
        (referenceUV_liftImageIndex L (x i - x j) (referenceUV_wrapReanchor L j x i)) :=
  referenceUV_add_image_of_quotient_eq L _ _ (referenceUV_squareCellLift_quotient L _)

/-- Re-pinning the lifted bare Haar law and reducing back into the
central square gives exactly the bare Haar law at the new site. -/
theorem referenceUV_bareHaarOnLift_map_wrapReanchor {n : ℕ} (L : ℝ) [Fact (0 < L)]
    (j k : Fin n) :
    (referenceUV_bareHaarOnLift L j).map (referenceUV_wrapReanchor L k) =
      referenceUV_bareHaarOnLift L k := by
  let F := fun (u : Fin n → ReferenceUVSquareTorus L) i => referenceUV_squareCellLift L (u i)
  have hF : Measurable F := Measurable.of_eval fun i =>
    (referenceUV_squareCellLift_measurable L).comp (measurable_pi_apply i)
  change (referenceUV_bareHaarOnLift L j).map (F ∘ referenceUV_relativeTorusPositions L k) = _
  rw [← Measure.map_map hF (referenceUV_relativeTorusPositions_measurable L k),
    referenceUV_bareHaarOnLift_map_reanchor, referenceUV_bareHaarOnLift_map]
  unfold referenceUV_pinnedHaar referenceUV_bareHaarOnLift
  let m (i : Fin n) : Measure (ReferenceUVSquareTorus L) :=
    if i = k then Measure.dirac 0 else volume
  have (i : Fin n) : IsFiniteMeasure (m i) := by
    by_cases hi : i = k <;> simp [m, hi] <;> infer_instance
  change (Measure.pi m).map _ = _
  rw [Measure.pi_map_pi (fun _ => (referenceUV_squareCellLift_measurable L).aemeasurable)]
  congr 1
  funext i
  by_cases hi : i = k
  · simp [m, hi, Measure.map_dirac' (referenceUV_squareCellLift_measurable L),
      referenceUV_squareCellLift_zero]
  · simp [m, hi, (referenceUV_squareCellLift_preserving L).map_eq]

end TiltedIsing.Impl.RG
