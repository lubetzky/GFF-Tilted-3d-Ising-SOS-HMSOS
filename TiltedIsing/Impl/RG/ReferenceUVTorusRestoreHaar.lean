-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusAnchorHaar
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! # Restoring the translation coordinate in a pinned Haar chart

To contract coefficient measures from independently
pinned blocks, each block's common translation must be restored.
The Haar product of the anchor and the relative coordinates pushes
to the original product measure.
-/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

/-- The common translation and each non-anchor displacement have
independent Haar laws. The conclusion holds for unnormalized Haar
measure, with no normalization factor. -/
theorem referenceUV_restoreHaar_measurePreserving
    {G : Type*} [MeasurableSpace G] [AddCommGroup G]
    [MeasurableAdd₂ G] [MeasurableSub₂ G]
    (m : Measure G) [IsFiniteMeasure m] [m.IsAddRightInvariant]
    {n : ℕ} (j : Fin (n+1)) :
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => G) j
    MeasurePreserving (fun p : G × (Fin n → G) => e.symm (p.1, p.2 + fun _ => p.1))
      (m.prod (Measure.pi (fun _ : Fin n => m)))
      (Measure.pi (fun _ : Fin (n+1) => m)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => G) j
  let m' := Measure.pi (fun _ : Fin n => m)
  let shift := fun (p : G × (Fin n → G)) => (p.1, p.2 + fun _ => p.1)
  have hshift : MeasurePreserving shift (m.prod m') (m.prod m') := by
    refine MeasurePreserving.skew_product (g := fun x y => y + fun _ => x)
      (MeasurePreserving.id m) ?_ ?_
    · exact measurable_snd.add (Measurable.of_eval fun _ => measurable_fst)
    · exact Filter.Eventually.of_forall fun t => map_add_right_eq_self m' (fun _ => t)
  exact ((measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => m) j).symm e).comp hshift

/-- Restoring the common translation gives the usual integral over
the full set of sites, for any integrand for which the integral is
defined. -/
theorem referenceUV_restoreHaar_integral
    {G E : Type*} [MeasurableSpace G] [AddCommGroup G]
    [MeasurableAdd₂ G] [MeasurableSub₂ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : Measure G) [IsFiniteMeasure m] [m.IsAddRightInvariant]
    {n : ℕ} (j : Fin (n+1)) (F : (Fin (n+1) → G) → E) :
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => G) j
    (∫ p : G × (Fin n → G), F (e.symm (p.1, p.2 + fun _ => p.1))
      ∂m.prod (Measure.pi (fun _ : Fin n => m))) =
        ∫ x, F x ∂Measure.pi (fun _ : Fin (n+1) => m) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => G) j
  let shift : G × (Fin n → G) ≃ᵐ G × (Fin n → G) :=
    ⟨⟨fun p => (p.1, p.2 + fun _ => p.1), fun p => (p.1, p.2 - fun _ => p.1),
      fun p => Prod.ext rfl (add_sub_cancel_right p.2 _),
      fun p => Prod.ext rfl (sub_add_cancel p.2 _)⟩,
      measurable_fst.prodMk
        (measurable_snd.add (Measurable.of_eval fun _ => measurable_fst)),
      measurable_fst.prodMk
        (measurable_snd.sub (Measurable.of_eval fun _ => measurable_fst))⟩
  have h : MeasurePreserving (shift.trans e.symm)
      (m.prod (Measure.pi (fun _ : Fin n => m)))
      (Measure.pi (fun _ : Fin (n+1) => m)) :=
    referenceUV_restoreHaar_measurePreserving m j
  exact h.integral_comp' F

/-- The equivalent restoration from a pinned vector of all positions,
including the coordinate carrying a Dirac measure. -/
theorem referenceUV_restorePinnedHaar_measurePreserving
    {G : Type*} [MeasurableSpace G] [MeasurableSingletonClass G]
    [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableSub₂ G]
    (m : Measure G) [IsFiniteMeasure m] [m.IsAddRightInvariant]
    {n : ℕ} (j : Fin (n+1)) :
    MeasurePreserving (fun p : G × (Fin (n+1) → G) => fun i => p.2 i + p.1)
      (m.prod (referenceUV_pinnedHaar m j))
      (Measure.pi (fun _ : Fin (n+1) => m)) := by
  classical
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => G) j
  let m' := Measure.pi (fun _ : Fin n => m)
  let m₀ := Measure.dirac (0 : G)
  let pin := referenceUV_pinnedHaar m j
  let f (i : Fin (n+1)) := if i = j then m₀ else m
  have (i : Fin (n+1)) : IsFiniteMeasure (f i) := by
    by_cases hi : i = j <;> simp [f, hi] <;> infer_instance
  have : IsFiniteMeasure pin := by
    change IsFiniteMeasure (Measure.pi f)
    infer_instance
  have hj : Measurable (fun x : Fin (n+1) → G => x j) := measurable_pi_apply j
  have he : MeasurePreserving e pin (m₀.prod m') := by
    simpa [e, m', f, pin, referenceUV_pinnedHaar, Fin.succAbove_ne]
      using measurePreserving_piFinSuccAbove f j
  have htail : MeasurePreserving (fun x : Fin (n+1) → G => (e x).2) pin m' :=
    (measurePreserving_snd (μ := m₀) (ν := m')).comp he
  have hz : ∀ᵐ x ∂pin, x j = 0 := by
    have hm : pin.map (fun x : Fin (n+1) → G => x j) = (m' Set.univ) • m₀ := by
      change pin.map (Prod.fst ∘ e) = _
      rw [← Measure.map_map measurable_fst e.measurable, he.map_eq, Measure.map_fst_prod]
    refine ae_of_ae_map (μ := pin) (p := fun x : G => x = 0) hj.aemeasurable ?_
    rw [hm]
    exact Measure.ae_smul_measure (show ∀ᵐ x ∂m₀, x = 0 by simp [m₀]) _
  let useTail := fun p : G × (Fin (n+1) → G) =>
    e.symm (p.1, (e p.2).2 + fun _ => p.1)
  let restore := fun p : G × (Fin (n+1) → G) => fun i => p.2 i + p.1
  have hrest : Measurable restore := Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp measurable_snd).add measurable_fst
  have htail' : MeasurePreserving useTail (m.prod pin)
      (Measure.pi (fun _ : Fin (n+1) => m)) :=
    (referenceUV_restoreHaar_measurePreserving m j).comp
      ((MeasurePreserving.id m).prod htail)
  refine ⟨hrest, (Measure.map_congr ?_).trans htail'.map_eq⟩
  have hs : ∀ᵐ p ∂m.prod pin, p.2 j = 0 := by
    apply (Measure.ae_prod_iff_ae_ae ((hj.comp measurable_snd)
      (measurableSet_singleton 0))).mpr
    exact Filter.Eventually.of_forall fun _ => hz
  filter_upwards [hs] with p hp
  apply e.injective
  change e (restore p) = e (e.symm _)
  rw [e.apply_symm_apply]
  exact Prod.ext (by change p.2 j + p.1 = p.1; rw [hp, zero_add]) rfl

end TiltedIsing.Impl.RG
