-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedMixedSelectedLines
import Mathlib.MeasureTheory.Measure.Prod

/-! # Product Haar and Dirac shifts on staged vertices -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The independent ordinary shifts have the product law that places a Dirac mass at
zero on every fixed direction slot. The ordinary slots may occur in any order. -/
theorem stagedOrdinaryShift_measurePreserving {p : ℕ} {V G : Type*}
    [Fintype V] [Zero G] [MeasurableSpace G] (o : Fin p ↪ V)
    (m : Measure G) [IsFiniteMeasure m] :
    MeasurePreserving (stagedOrdinaryShift o) (Measure.pi fun _ : Fin p => m)
      (by
        classical
        exact Measure.pi fun i : V =>
          if i ∈ Set.range o then m else Measure.dirac (0 : G)) := by
  classical
  let P (i : V) := i ∈ Set.range o
  letI : Fintype (Subtype P) := Subtype.fintype P
  letI : Fintype {i // ¬ P i} := Subtype.fintype (fun i => ¬ P i)
  let μ (i : V) := if P i then m else Measure.dirac (0 : G)
  let : ∀ i, SigmaFinite (μ i) := fun i => by
    unfold μ
    split <;> infer_instance
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V => G) P
  let er := Equiv.ofInjective o o.injective
  have hOrd (i : Subtype P) : μ i = m := ite_eq_left i.property
  have hFixed (i : {i // ¬ P i}) : μ i = Measure.dirac (0 : G) := ite_eq_right i.property
  have hDirac : (Measure.pi fun i : {i // ¬ P i} => μ i) = Measure.dirac 0 := by
    simp only [hFixed]
    refine Measure.pi_eq fun s hs => ?_
    simp only [Measure.dirac_apply' _ (MeasurableSet.pi Set.countable_univ fun i _ => hs i)]
    by_cases h : ∀ i, (0 : G) ∈ s i
    · have hz : (0 : {i // ¬ P i} → G) ∈ Set.pi Set.univ s := fun i _ => h i
      simp only [Set.indicator_of_mem hz, Pi.one_apply]
      exact (Finset.prod_eq_one fun i _ => Measure.dirac_apply_of_mem (h i)).symm
    · push_neg at h
      obtain ⟨i, hi⟩ := h
      have hz : (0 : {i // ¬ P i} → G) ∉ Set.pi Set.univ s :=
        fun hmem => hi (hmem i (Set.mem_univ _))
      simp only [Set.indicator_of_notMem hz]
      exact (Finset.prod_eq_zero (Finset.mem_univ i)
        (by rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_notMem hi])).symm
  have hReindex : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Subtype P => G) er)
      (Measure.pi fun _ : Fin p => m) (Measure.pi fun i : Subtype P => μ i) := by
    simpa only [hOrd] using measurePreserving_piCongrLeft (fun i : Subtype P => μ i) er
  have hInsert : MeasurePreserving
      (fun x : Subtype P → G => (x, (0 : {i // ¬ P i} → G)))
      (Measure.pi fun i : Subtype P => μ i)
      ((Measure.pi fun i : Subtype P => μ i).prod
        (Measure.pi fun i : {i // ¬ P i} => μ i)) :=
    ⟨measurable_id.prodMk measurable_const, by rw [hDirac, Measure.prod_dirac]⟩
  have hMerge := MeasurePreserving.symm e (measurePreserving_piEquivPiSubtypeProd μ P)
  have hShift : stagedOrdinaryShift o = e.symm ∘
      (fun x : Subtype P → G => (x, (0 : {i // ¬ P i} → G))) ∘
      MeasurableEquiv.piCongrLeft (fun _ : Subtype P => G) er := by
    funext x i
    by_cases hi : i ∈ Set.range o <;>
      simp only [Function.comp_apply, e, MeasurableEquiv.piEquivPiSubtypeProd,
        MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk, Equiv.piEquivPiSubtypeProd_symm_apply,
        MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast,
        stagedOrdinaryShift, P, er, hi, dite_true, dite_false, Pi.zero_apply, cast_eq]
  rw [hShift]
  exact hMerge.comp (hInsert.comp hReindex)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
