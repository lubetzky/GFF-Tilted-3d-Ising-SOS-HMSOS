-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTreeHaarMass
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

/-- In a forest with both root translations prescribed, only the ordinary
vertices are integrated. Each such vertex has an earlier parent, where
indices zero and one denote the fixed roots. -/
theorem rootedForest_haarMass
    {G : Type*} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableSub₂ G]
    (μ : Measure G) [IsFiniteMeasure μ] [μ.IsAddRightInvariant]
    (u v : G) (n : ℕ) (p : (i : Fin n) → Fin (i.val+2))
    (d : Fin n → G) (F : Fin n → G → ℝ≥0∞) (hF : ∀ i, Measurable (F i)) :
    (∫⁻ t : Fin n → G, ∏ i, F i (t i + (d i -
        Fin.cons (α := fun _ => G) u (Fin.cons (α := fun _ => G) v t) ((p i).castLE (by omega))))
      ∂Measure.pi (fun _ : Fin n => μ)) = ∏ i, ∫⁻ z, F i z ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    let l := Fin.last n
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => G) l
    let ν := Measure.pi (fun _ : Fin n => μ)
    let H (t : Fin (n+1) → G) :=
      ∏ i, F i (t i + (d i - Fin.cons (α := fun _ => G) u (Fin.cons (α := fun _ => G) v t) ((p i).castLE (by omega))))
    let J (t : Fin n → G) :=
      ∏ i : Fin n, F i.castSucc (t i + (d i.castSucc -
        Fin.cons (α := fun _ => G) u (Fin.cons (α := fun _ => G) v t) ((p i.castSucc).castLE (by omega))))
    let A (t : Fin n → G) := d l - Fin.cons (α := fun _ => G) u (Fin.cons (α := fun _ => G) v t) (p l)
    have hCoord {k : ℕ} (r : Fin (k+2)) :
        Measurable (fun t : Fin k → G => Fin.cons (α := fun _ => G) u (Fin.cons (α := fun _ => G) v t) r) := by
      refine Fin.cases ?_ (fun i => ?_) r
      · simpa only [Fin.cons_zero] using measurable_const (a := u)
      · refine Fin.cases ?_ (fun j => ?_) i
        · simpa only [Fin.cons_succ, Fin.cons_zero] using measurable_const (a := v)
        · simpa only [Fin.cons_succ] using measurable_pi_apply j
    have hH : Measurable H := by
      exact Finset.measurable_prod _ fun i _ => (hF i).comp
        ((measurable_pi_apply i).add (measurable_const.sub (hCoord _)))
    have hJ : Measurable J := by
      exact Finset.measurable_prod _ fun i _ => (hF i.castSucc).comp
        ((measurable_pi_apply i).add (measurable_const.sub (hCoord _)))
    have hParent (t : Fin n → G) (z : G) (r : Fin (n+2)) :
        Fin.cons (α := fun _ => G) u (Fin.cons (α := fun _ => G) v (Fin.snoc t z)) r.castSucc =
          Fin.cons (α := fun _ => G) u (Fin.cons (α := fun _ => G) v t) r := by
      refine Fin.cases ?_ (fun i => ?_) r
      · rfl
      · refine Fin.cases ?_ (fun j => ?_) i
        · rfl
        · simp only [Fin.castSucc_succ, Fin.cons_succ, Fin.snoc_castSucc]
    have hcomp (z : G) (t : Fin n → G) :
        H (e.symm (z,t)) = J t * F l (z + A t) := by
      have he : e.symm (z,t) = Fin.snoc t z := by
        simp [e, l, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Fin.insertNth_last']
      rw [he]
      unfold H J A
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        have hi : (p i.castSucc).castLE (by omega : i.castSucc.val+2 ≤ n+1+2) =
            ((p i.castSucc).castLE (by omega : i.castSucc.val+2 ≤ n+2)).castSucc := rfl
        rw [hi, hParent]
      · exact congrArg (fun a => F l (z + (d l - a))) (hParent t z (p l))
    have hinner (t : Fin n → G) :
        (∫⁻ z, H (e.symm (z,t)) ∂μ) = J t * ∫⁻ z, F l z ∂μ := by
      simp_rw [hcomp]
      have hShift : Measurable (fun z : G => z + A t) := measurable_id.add measurable_const
      have hG : Measurable (fun z => F l (z + A t)) := (hF l).comp hShift
      rw [lintegral_const_mul _ hG, ← lintegral_map (hF l) hShift, map_add_right_eq_self]
    have hpin : MeasurePreserving e.symm (μ.prod ν) (Measure.pi (fun _ : Fin (n+1) => μ)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) l).symm e
    have hrec : (∫⁻ t, J t ∂ν) = ∏ i : Fin n, ∫⁻ z, F i.castSucc z ∂μ :=
      ih (fun i => p i.castSucc) (d ∘ Fin.castSucc) (F ∘ Fin.castSucc) (fun i => hF i.castSucc)
    change (∫⁻ t, H t ∂_) = _
    rw [← hpin.lintegral_comp hH]
    calc
      _ = ∫⁻ t, (∫⁻ z, H (e.symm (z,t)) ∂μ) ∂ν :=
        lintegral_prod_symm _ (hH.comp e.symm.measurable).aemeasurable
      _ = _ := by
        simp_rw [hinner]
        rw [lintegral_mul_const _ hJ, hrec, Fin.prod_univ_castSucc]

/-- Cutting the edge on the path between the prescribed roots leaves two
components. The cut edge pays only its pointwise bound, while the other
edges retain their Haar masses. -/
theorem twoRootTree_haarMass_le
    {G : Type*} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableSub₂ G]
    (μ : Measure G) [IsFiniteMeasure μ] [μ.IsAddRightInvariant]
    (u v : G) (n : ℕ) (p : (i : Fin n) → Fin (i.val+2))
    (d : Fin n → G) (F : Fin n → G → ℝ≥0∞) (hF : ∀ i, Measurable (F i))
    (edge : (Fin n → G) → ℝ≥0∞) (B : ℝ≥0∞) (hEdge : ∀ t, edge t ≤ B) :
    (∫⁻ t : Fin n → G, edge t * ∏ i, F i (t i + (d i -
        Fin.cons (α := fun _ => G) u (Fin.cons (α := fun _ => G) v t)
          ((p i).castLE (by omega))))
      ∂Measure.pi (fun _ : Fin n => μ)) ≤ B * ∏ i, ∫⁻ z, F i z ∂μ := by
  let H (t : Fin n → G) := ∏ i, F i (t i + (d i -
    Fin.cons (α := fun _ => G) u (Fin.cons (α := fun _ => G) v t)
      ((p i).castLE (by omega))))
  have hCoord (r : Fin (n+2)) :
      Measurable (fun t : Fin n → G => Fin.cons (α := fun _ => G) u
        (Fin.cons (α := fun _ => G) v t) r) := by
    refine Fin.cases ?_ (fun i => ?_) r
    · simpa only [Fin.cons_zero] using measurable_const (a := u)
    · refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_succ, Fin.cons_zero] using measurable_const (a := v)
      · simpa only [Fin.cons_succ] using measurable_pi_apply j
  have hH : Measurable H := by
    exact Finset.measurable_prod _ fun i _ => (hF i).comp
      ((measurable_pi_apply i).add (measurable_const.sub (hCoord _)))
  calc
    _ ≤ ∫⁻ t, B * H t ∂Measure.pi (fun _ : Fin n => μ) :=
      lintegral_mono fun t => mul_le_mul' (hEdge t) le_rfl
    _ = _ := by
      rw [lintegral_const_mul _ hH, rootedForest_haarMass μ u v n p d F hF]

/-- The cut-edge gain holds pointwise in the coefficient configuration.
The remaining integral may therefore use any finite incoming variation
measure, including collision mass. -/
theorem twoRootTree_haarMass_with_weight
    {G X : Type*} [MeasurableSpace G] [MeasurableSpace X] [AddCommGroup G]
    [MeasurableAdd₂ G] [MeasurableSub₂ G]
    (μ : Measure G) [IsFiniteMeasure μ] [μ.IsAddRightInvariant]
    (ν : Measure X) [IsFiniteMeasure ν] (u v : G) (n : ℕ)
    (p : (i : Fin n) → Fin (i.val+2))
    (d : Fin n → X → G) (hd : ∀ i, Measurable (d i))
    (F : Fin n → G → ℝ≥0∞) (hF : ∀ i, Measurable (F i))
    (edge : (Fin n → G) × X → ℝ≥0∞) (B : X → ℝ≥0∞) (hB : Measurable B)
    (hEdge : ∀ a, edge a ≤ B a.2) :
    (∫⁻ a : (Fin n → G) × X, edge a * ∏ i, F i (a.1 i + (d i a.2 -
        Fin.cons (α := fun _ => G) u (Fin.cons (α := fun _ => G) v a.1)
          ((p i).castLE (by omega))))
      ∂(Measure.pi (fun _ : Fin n => μ)).prod ν) ≤
      (∫⁻ x, B x ∂ν) * ∏ i, ∫⁻ z, F i z ∂μ := by
  let E (a : (Fin n → G) × X) := ∏ i, F i (a.1 i + (d i a.2 -
    Fin.cons (α := fun _ => G) u (Fin.cons (α := fun _ => G) v a.1)
      ((p i).castLE (by omega))))
  let η := Measure.pi (fun _ : Fin n => μ)
  have hCoord (r : Fin (n+2)) :
      Measurable (fun t : Fin n → G => Fin.cons (α := fun _ => G) u
        (Fin.cons (α := fun _ => G) v t) r) := by
    refine Fin.cases ?_ (fun i => ?_) r
    · simpa only [Fin.cons_zero] using measurable_const (a := u)
    · refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_succ, Fin.cons_zero] using measurable_const (a := v)
      · simpa only [Fin.cons_succ] using measurable_pi_apply j
  have hE : Measurable E := by
    refine Finset.measurable_prod _ fun i _ => (hF i).comp ?_
    exact ((measurable_pi_apply i).comp measurable_fst).add
      (((hd i).comp measurable_snd).sub ((hCoord _).comp measurable_fst))
  have hInner (x : X) : (∫⁻ t, B x * E (t,x) ∂η) =
      B x * ∏ i, ∫⁻ z, F i z ∂μ := by
    have hEx : Measurable (fun t => E (t,x)) := hE.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_const_mul _ hEx]
    exact congrArg (B x * ·) (rootedForest_haarMass μ u v n p (fun i => d i x) F hF)
  calc
    _ ≤ ∫⁻ a, B a.2 * E a ∂η.prod ν :=
      lintegral_mono fun a => mul_le_mul' (hEdge a) le_rfl
    _ = ∫⁻ x, (∫⁻ t, B x * E (t,x) ∂η) ∂ν :=
      lintegral_prod_symm _ ((hB.comp measurable_snd).mul hE).aemeasurable
    _ = _ := by
      simp_rw [hInner]
      rw [lintegral_mul_const _ hB]

end TiltedIsing.Impl.RG.Weak51.WardMerger
