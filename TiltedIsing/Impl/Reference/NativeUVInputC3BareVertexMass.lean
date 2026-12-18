-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3BareVertexHaar
public import TiltedIsing.Impl.RG.ReferenceUVTorusPotentialBudgets
import Mathlib.Tactic

/-! # Weighted mass of one bare partial-top interaction or density vertex -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- Pin the first density site of an interaction and the only site of
a source before taking the independent vertex Haar product. -/
@[expose] def nativeUVC3BareVertexAnchor {r q : ℕ} :
    (k : Fin r ⊕ Fin q) → referenceUV_bareVertexSites k
  | .inl _ => (0 : Fin 2)
  | .inr _ => ()

private theorem steinerWeight_finTwo (L : ℝ) [Fact (0 < L)] (κ : ℝ)
    (y : Fin 2 → ℝ × ℝ) :
    referenceUV_torusSteinerWeight L κ y = ENNReal.ofReal
      (referenceUV_steinerEdgeWeight κ (referenceUV_toSquareTorus L (y 0))
        (referenceUV_toSquareTorus L (y 1))) := by
  classical
  unfold referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight
  have he : (Finset.univ.image fun i : Fin 2 => referenceUV_toSquareTorus L (y i)) =
      {referenceUV_toSquareTorus L (y 0),referenceUV_toSquareTorus L (y 1)} := by
    rw [show (Finset.univ : Finset (Fin 2)) = {0,1} from by decide]
    simp
  rw [he]
  simp only [referenceUV_steinerWeight, Finset.coe_insert, Finset.coe_singleton, Metric.diam_pair,
    referenceUV_steinerLength_pair, referenceUV_steinerEdgeWeight]

private theorem bareVertex_pairMass (L : ℝ) [Fact (0 < L)] (κ : ℝ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) :
    let Q := referenceUV_toSquareTorus L
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let ρ := Measure.pi (fun i : Fin 2 => if i = 0 then Measure.dirac 0 else m)
    (∫⁻ y : Fin 2 → ℝ × ℝ, referenceUV_torusSteinerWeight L κ y ∂
      ρ.withDensity (fun y => ‖v (Q (y 0-y 1))‖ₑ)) =
      ∫⁻ d, referenceUV_torusProductEdgeWeight L κ d * ‖v (Q (-d))‖ₑ ∂m := by
  intro Q m ρ
  let e := MeasurableEquiv.piFinTwo (fun _ => ℝ × ℝ)
  let X := (ℝ × ℝ) × (ℝ × ℝ)
  let F (p : X) := ‖v (Q (p.1-p.2))‖ₑ *
    ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (Q p.1) (Q p.2))
  have hQ : Measurable Q := referenceUV_toSquareTorus_measurable L
  have hdist : Measurable (fun p : X => Q (p.1-p.2)) := hQ.comp (measurable_fst.sub measurable_snd)
  have hwE (p : X) : ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (Q p.1) (Q p.2)) =
      referenceUV_torusSteinerWeight L κ (e.symm p) := by
    rw [steinerWeight_finTwo]
    rfl
  have hF : Measurable F := by
    unfold F
    simp only [hwE]
    exact (hv.measurable.comp hdist).enorm.mul
      ((referenceUV_torusSteinerWeight_measurable L κ).comp e.symm.measurable)
  have hm : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  let ν (i : Fin 2) := if i = 0 then Measure.dirac (0 : ℝ × ℝ) else m
  have finiteCoordinate (i : Fin 2) : SigmaFinite (ν i) := by
    dsimp [ν]
    split_ifs <;> infer_instance
  have he : MeasurePreserving e ρ ((Measure.dirac 0).prod m) := by
    simpa only [e, ν, ite_eq_left rfl, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] using
      measurePreserving_piFinTwo ν
  have hw : Measurable (fun y : Fin 2 → ℝ × ℝ => ‖v (Q (y 0-y 1))‖ₑ) :=
    (hv.measurable.comp (hQ.comp ((measurable_pi_apply (0 : Fin 2)).sub
      (measurable_pi_apply (1 : Fin 2))))).enorm
  rw [lintegral_withDensity_eq_lintegral_mul _ hw (referenceUV_torusSteinerWeight_measurable L κ)]
  simp only [Pi.mul_apply, steinerWeight_finTwo]
  change (∫⁻ y, F (e y) ∂ρ) = _
  have hmap : Measurable (Prod.mk (0 : ℝ × ℝ) : (ℝ × ℝ) → X) :=
    measurable_const.prodMk measurable_id
  rw [he.lintegral_comp hF, Measure.dirac_prod, lintegral_map hF hmap]
  apply lintegral_congr
  intro d
  unfold F referenceUV_torusProductEdgeWeight
  rw [zero_sub, show Q 0 = 0 from rfl, mul_comm]

private theorem bareVertex_unitMass (L : ℝ) [Fact (0 < L)] (κ : ℝ) :
    (∫⁻ y : Unit → ℝ × ℝ, referenceUV_torusSteinerWeight L κ y ∂
      Measure.pi (fun _ : Unit => Measure.dirac (0 : ℝ × ℝ))) = 1 := by
  classical
  have hw (y : Unit → ℝ × ℝ) : referenceUV_torusSteinerWeight L κ y = 1 := by
    unfold referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight
    have he : (Finset.univ.image fun i : Unit => referenceUV_toSquareTorus L (y i)) =
        {referenceUV_toSquareTorus L (y ())} := by simp
    rw [he, referenceUV_steinerWeight, referenceUV_steinerLength_singleton]
    simp
  simp_rw [hw, lintegral_const, one_mul, Measure.pi_univ, Measure.dirac_apply_of_mem (Set.mem_univ _)]
  simp

/-- The pinned bare product has one weighted potential mass per
interaction and one per source in neutral test normalization. -/
theorem nativeUVC3BareVertex_productMass_eq
    {r q : ℕ} (L : ℝ) [Fact (0 < L)] (κ : ℝ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) :
    let μ (i : Fin (r+q)) :=
      (nativeUVC3BareVertexPinnedHaar L i
        (nativeUVC3BareVertexAnchor ((finSumFinEquiv (m := r) (n := q)).symm i))).withDensity
        (fun x => ‖referenceUV_bareSpatialVertexWeight L v (fun _ _ => 1)
          ((finSumFinEquiv (m := r) (n := q)).symm i) x‖ₑ)
    (∏ i, ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂μ i) =
      (∫⁻ d, referenceUV_torusProductEdgeWeight L κ d *
          ‖v (referenceUV_toSquareTorus L (-d))‖ₑ ∂
          (volume.restrict (Metric.closedBall 0 (L/2))))^r := by
  classical
  intro μ
  let e : Fin r ⊕ Fin q ≃ Fin (r+q) := finSumFinEquiv
  let F (i : Fin (r+q)) := ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂μ i
  let P := ∫⁻ d, referenceUV_torusProductEdgeWeight L κ d *
      ‖v (referenceUV_toSquareTorus L (-d))‖ₑ ∂(volume.restrict (Metric.closedBall 0 (L/2)))
  let cell := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
  let siteLaw (k : Fin r ⊕ Fin q) (l : referenceUV_bareVertexSites k) :=
    if l = nativeUVC3BareVertexAnchor k then Measure.dirac (0 : ℝ × ℝ) else cell
  let massOf (k : Fin r ⊕ Fin q) :=
    ∫⁻ x : referenceUV_bareVertexSites k → ℝ × ℝ, referenceUV_torusSteinerWeight L κ x ∂
      (Measure.pi (siteLaw k)).withDensity
        (fun x => ‖referenceUV_bareSpatialVertexWeight L v (fun _ _ => 1) k x‖ₑ)
  have hread (i : Fin (r+q)) : F i = massOf (e.symm i) := rfl
  have h (k : Fin r ⊕ Fin q) :
      F (e k) = Sum.elim (fun _ => P) (fun _ => 1) k := by
    rw [hread, Equiv.symm_apply_apply]
    cases k with
    | inl k =>
      have hsite : siteLaw (.inl k) = fun l : Fin 2 =>
          if l = 0 then Measure.dirac (0 : ℝ × ℝ) else cell := by
        funext l
        change Fin 2 at l
        unfold siteLaw
        by_cases hl : l = 0
        · have he : l = nativeUVC3BareVertexAnchor (r := r) (q := q) (.inl k) := hl
          exact (ite_eq_left he).trans (ite_eq_left hl).symm
        · have he : l ≠ nativeUVC3BareVertexAnchor (r := r) (q := q) (.inl k) := hl
          exact (ite_eq_right he).trans (ite_eq_right hl).symm
      change (∫⁻ x : Fin 2 → ℝ × ℝ, referenceUV_torusSteinerWeight L κ x ∂
        (Measure.pi (siteLaw (.inl k))).withDensity
          (fun x => ‖v (referenceUV_toSquareTorus L (x (0 : Fin 2)-x (1 : Fin 2)))‖ₑ)) = P
      rw [hsite]
      exact bareVertex_pairMass L κ v hv
    | inr k =>
      have hsite : siteLaw (.inr k) = fun _ : Unit => Measure.dirac (0 : ℝ × ℝ) := by
        funext l
        change Unit at l
        have he : l = nativeUVC3BareVertexAnchor (r := r) (q := q) (.inr k) :=
          Subsingleton.elim (l : Unit) _
        exact ite_eq_left he
      change (∫⁻ x : Unit → ℝ × ℝ, referenceUV_torusSteinerWeight L κ x ∂
        (Measure.pi (siteLaw (.inr k))).withDensity (fun _ => ‖(1 : ℂ)‖ₑ)) = 1
      rw [hsite]
      have hOne : (fun _ : Unit → ℝ × ℝ => ‖(1 : ℂ)‖ₑ) = 1 := by
        funext x
        exact enorm_one
      change (∫⁻ x : Unit → ℝ × ℝ, referenceUV_torusSteinerWeight L κ x ∂
        (Measure.pi (fun _ : Unit => Measure.dirac (0 : ℝ × ℝ))).withDensity
          (fun _ : Unit → ℝ × ℝ => ‖(1 : ℂ)‖ₑ)) = 1
      rw [hOne, withDensity_one]
      exact bareVertex_unitMass L κ
  change (∏ i, F i) = P^r
  rw [← e.prod_comp F]
  simp only [h, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.prod_const, one_pow, mul_one]

end TiltedIsing.Impl.Reference
