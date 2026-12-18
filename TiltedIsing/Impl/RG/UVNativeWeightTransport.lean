-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVInputRevised
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Positivity

/-! # Weighted variation under the UV coordinate map -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference.GMT20Parameters

private theorem measurable_orderedTreeCost {X : Type*} [MeasurableSpace X] {k : ℕ}
    (d : Fin k → Fin k → X → ℝ) (hd : ∀ i j, Measurable (d i j)) :
    Measurable (fun x => sInf
      {v : ℝ | ∃ (p : Equiv.Perm (Fin k)) (parent : Fin k → Fin k),
        (∀ i : Fin k, i.val ≠ 0 → parent i < i) ∧
        v = ∑ i : Fin k, if i.val = 0 then 0 else Real.sqrt (d (p i) (p (parent i)) x)}) := by
  classical
  let Labels := {a : Equiv.Perm (Fin k) × (Fin k → Fin k) //
    ∀ i : Fin k, i.val ≠ 0 → a.2 i < i}
  let cost (a : Labels) (x : X) :=
    ∑ i : Fin k, if i.val = 0 then 0 else Real.sqrt (d (a.val.1 i) (a.val.1 (a.val.2 i)) x)
  let tree (x : X) := sInf (range fun a => cost a x)
  have hmCost (a : Labels) : Measurable (cost a) := by
    apply Finset.measurable_sum
    intro i _
    split
    · exact measurable_const
    · exact Real.continuous_sqrt.measurable.comp (hd _ _)
  have hmTree : Measurable tree := by
    letI : Nonempty Labels := ⟨⟨(Equiv.refl _, fun i => ⟨0, Nat.zero_lt_of_lt i.isLt⟩),
      fun i hi => Nat.pos_of_ne_zero hi⟩⟩
    have hbdd (x : X) : BddBelow (range fun a => cost a x) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨a, rfl⟩
      apply Finset.sum_nonneg
      intro i _
      split <;> positivity
    apply measurable_of_Iio
    intro b
    have he : tree ⁻¹' Iio b = ⋃ a : Labels, cost a ⁻¹' Iio b := by
      ext x
      change sInf (range fun a => cost a x) < b ↔ _
      rw [csInf_lt_iff (hbdd x) (range_nonempty _)]
      simp only [mem_range, exists_exists_eq_and, mem_iUnion, mem_preimage, mem_Iio]
    rw [he]
    exact MeasurableSet.iUnion fun a => hmCost a measurableSet_Iio
  have hTree (x : X) :
      {v : ℝ | ∃ (p : Equiv.Perm (Fin k)) (parent : Fin k → Fin k),
        (∀ i : Fin k, i.val ≠ 0 → parent i < i) ∧
        v = ∑ i : Fin k, if i.val = 0 then 0 else Real.sqrt (d (p i) (p (parent i)) x)} =
      range (fun a => cost a x) := by
    ext v
    constructor
    · rintro ⟨p, parent, hp, rfl⟩
      exact ⟨⟨(p, parent), hp⟩, rfl⟩
    · rintro ⟨⟨⟨p, parent⟩, hp⟩, rfl⟩
      exact ⟨p, parent, hp, rfl⟩
  have he (x : X) : sInf
      {v : ℝ | ∃ (p : Equiv.Perm (Fin k)) (parent : Fin k → Fin k),
        (∀ i : Fin k, i.val ≠ 0 → parent i < i) ∧
        v = ∑ i : Fin k, if i.val = 0 then 0 else Real.sqrt (d (p i) (p (parent i)) x)} =
      tree x := congrArg sInf (hTree x)
  simpa only [he] using hmTree

private theorem measurable_finsetSup {X I : Type*} [MeasurableSpace X]
    (s : Finset I) (g : I → X → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) :
    Measurable (fun x => s.sup fun i => g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simpa only [Finset.sup_insert] using (hg i).max ih

private theorem measurable_weightOfDistances {X : Type*} [MeasurableSpace X] {k : ℕ}
    (d : Fin k → Fin k → X → ℝ) (hd : ∀ i j, Measurable (d i j)) (c : ℝ) :
    Measurable (fun x =>
      let diam := (Finset.univ.sup fun i => Finset.univ.sup fun j => ENNReal.ofReal (d i j x)).toReal
      let tree := sInf {v : ℝ | ∃ (p : Equiv.Perm (Fin k)) (parent : Fin k → Fin k),
        (∀ i : Fin k, i.val ≠ 0 → parent i < i) ∧
        v = ∑ i : Fin k, if i.val = 0 then 0 else Real.sqrt (d (p i) (p (parent i)) x)}
      ENNReal.ofReal ((1 + diam)^2 * Real.exp (c * tree))) := by
  have hmRow (i : Fin k) :
      Measurable (fun x => Finset.univ.sup fun j : Fin k => ENNReal.ofReal (d i j x)) :=
    measurable_finsetSup Finset.univ (fun j x => ENNReal.ofReal (d i j x))
      (fun j => (hd i j).ennreal_ofReal)
  have hmDiam : Measurable
      (fun x => (Finset.univ.sup fun i => Finset.univ.sup
        fun j : Fin k => ENNReal.ofReal (d i j x)).toReal) :=
    (measurable_finsetSup Finset.univ _ hmRow).ennreal_toReal
  exact (((measurable_const.add hmDiam).pow_const 2).mul
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_orderedTreeCost d hd)))).ennreal_ofReal

private theorem measurable_posV2 {k : ℕ} (i : Fin k) :
    Measurable (fun x : RelV2 k => posV2 x i) := by
  unfold posV2
  split
  · exact measurable_const
  · exact measurable_pi_apply _

private theorem measurable_scaledWrappedDistance {k : ℕ} (scale L : ℝ) (i j : Fin k) :
    Measurable (fun x : RelV2 k =>
      let w (y : ℝ) := y - L * (⌊y / L + 1/2⌋ : ℤ)
      let z := posV2 x i - posV2 x j
      scale * planeNorm (w z.1, w z.2)) := by
  let w (y : ℝ) := y - L * (⌊y / L + 1/2⌋ : ℤ)
  have hw : Measurable w := by
    have hcast : Measurable (fun n : ℤ => (n : ℝ)) := measurable_of_countable _
    have hf : Measurable (fun y : ℝ => y / L + 1/2) :=
      (measurable_id.div_const L).add_const (1/2)
    exact measurable_id.sub (measurable_const.mul (hcast.comp (Int.measurable_floor.comp hf)))
  have hz := (measurable_posV2 i).sub (measurable_posV2 j)
  have he : Measurable (fun z : ℝ × ℝ => planeNorm z) :=
    Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add
      (measurable_snd.pow_const 2))
  exact measurable_const.mul (he.comp ((hw.comp hz.fst).prodMk (hw.comp hz.snd)))

/-- The spatial weight is measurable even at a period seam or a collision. -/
theorem measurable_weightV2 (D : AdaptedInfraredCutoffData) (c L : ℝ) (k : ℕ) :
    Measurable (weightV2 (k := k) D c L) :=
  measurable_weightOfDistances _ (measurable_scaledWrappedDistance (packet8UVLengthUnit D) L) c

/-- Weighted variation of a pushforward is bounded by the original
variation tested against the pulled-back spatial weight. -/
theorem tvV2_map_le {X : Type*} [MeasurableSpace X] {k : ℕ}
    (D : AdaptedInfraredCutoffData) (c L : ℝ)
    (π : X → RelV2 k) (hπ : Measurable π) (μ : VectorMeasure X ℂ) :
    tvV2 D c L univ (μ.map π) ≤ ∫⁻ x, weightV2 D c L (π x) ∂μ.variation := by
  rw [tvV2, setLIntegral_univ, ← lintegral_map (measurable_weightV2 D c L k) hπ]
  exact lintegral_mono' VectorMeasure.variation_map_le le_rfl

end TiltedIsing.Impl.RG.Weak51
