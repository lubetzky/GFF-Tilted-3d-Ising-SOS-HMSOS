-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-! # Haar mass of a rooted continuum shell tree

For any fixed incoming relative positions, the edge displacements are
functions of independent common translations of the vertices. Removing
the last vertex in a rooted ordering integrates the corresponding edge
against Haar measure. The free root translation contributes the area
once. This is the spatial integration.
-/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG

/-- Each edge of a rooted, earlier-parent tree pays its own Haar mass.
The offsets can depend on both endpoint configurations. The theorem
holds pointwise in those offsets, so it can be integrated against
arbitrary finite coefficient measures, including collision mass. -/
theorem referenceUV_rootedTree_haarMass
    {G : Type*} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableSub₂ G]
    (μ : Measure G) [IsFiniteMeasure μ] [μ.IsAddRightInvariant]
    (n : ℕ) (p : Fin n → Fin (n+1)) (hp : ∀ i, (p i).val ≤ i.val)
    (d : Fin n → G) (F : Fin n → G → ℝ≥0∞) (hF : ∀ i, Measurable (F i)) :
    (∫⁻ t : Fin (n+1) → G, ∏ i, F i (t i.succ + (d i - t (p i)))
      ∂Measure.pi (fun _ : Fin (n+1) => μ)) =
      μ Set.univ * ∏ i, ∫⁻ z, F i z ∂μ := by
  induction n with
  | zero =>
    simp [Measure.pi_univ]
  | succ n ih =>
    let l := Fin.last n
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+2) => G) (Fin.last (n+1))
    let ν := Measure.pi (fun _ : Fin (n+1) => μ)
    let H := fun (t : Fin (n+2) → G) => ∏ i, F i (t i.succ + (d i - t (p i)))
    let p' (i : Fin n) : Fin (n+1) :=
      (p i.castSucc).castLT (by have h := hp i.castSucc; omega)
    let r : Fin (n+1) := (p l).castLT (Nat.lt_succ_of_le (show (p l).val ≤ n from hp l))
    let J := fun (t : Fin (n+1) → G) =>
      ∏ i : Fin n, F i.castSucc (t i.succ + (d i.castSucc - t (p' i)))
    have hH : Measurable H := by
      unfold H
      exact Finset.measurable_prod _ fun i _ => (hF i).comp
        ((measurable_pi_apply i.succ).add (measurable_const.sub (measurable_pi_apply (p i))))
    have hJ : Measurable J := by
      unfold J
      exact Finset.measurable_prod _ fun i _ => (hF i.castSucc).comp
        ((measurable_pi_apply i.succ).add (measurable_const.sub (measurable_pi_apply (p' i))))
    have hcomp (z : G) (t : Fin (n+1) → G) :
        H (e.symm (z,t)) = J t * F l (z + (d l - t r)) := by
      have he : e.symm (z,t) = Fin.snoc t z := by
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_last']
      have hi (i : Fin n) : i.castSucc.succ = i.succ.castSucc := rfl
      have hpi (i : Fin n) : p i.castSucc = (p' i).castSucc := by
        apply Fin.ext
        rfl
      have hpl : p l = r.castSucc := by
        apply Fin.ext
        rfl
      have hl : l.succ = Fin.last (n+1) := rfl
      rw [he]
      unfold H J
      rw [Fin.prod_univ_castSucc]
      have hlast : (Fin.snoc t z : Fin (n+2) → G) (Fin.last n).succ = z := by
        change (Fin.snoc t z : Fin (n+2) → G) l.succ = z
        rw [hl, Fin.snoc_last]
      have hparent : (Fin.snoc t z : Fin (n+2) → G) (p (Fin.last n)) = t r := by
        change (Fin.snoc t z : Fin (n+2) → G) (p l) = t r
        rw [hpl, Fin.snoc_castSucc]
      simp only [hi, hpi, Fin.snoc_castSucc, hlast, hparent, l]
    have hshift (c : G) : (∫⁻ z, F l (z+c) ∂μ) = ∫⁻ z, F l z ∂μ := by
      have hc : Measurable (fun z : G => z + c) := measurable_id.add measurable_const
      calc
        _ = ∫⁻ z, F l z ∂μ.map (fun z => z + c) := (lintegral_map (hF l) hc).symm
        _ = _ := by rw [map_add_right_eq_self]
    have hpin : MeasurePreserving e.symm (μ.prod ν) (Measure.pi (fun _ : Fin (n+2) => μ)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+2) => μ) (Fin.last (n+1))).symm e
    have hrec : (∫⁻ t, J t ∂ν) = μ Set.univ * ∏ i : Fin n, ∫⁻ z, F i.castSucc z ∂μ := by
      exact ih p' (fun i => hp i.castSucc) (d ∘ Fin.castSucc) (F ∘ Fin.castSucc)
        (fun i => hF i.castSucc)
    have hinner (t : Fin (n+1) → G) :
        (∫⁻ z, H (e.symm (z,t)) ∂μ) = J t * ∫⁻ z, F l z ∂μ := by
      simp_rw [hcomp]
      have hg : Measurable (fun z : G => F l (z + (d l - t r))) :=
        (hF l).comp (measurable_id.add measurable_const)
      rw [lintegral_const_mul _ hg, hshift]
    change (∫⁻ t, H t ∂Measure.pi (fun _ : Fin (n+2) => μ)) = _
    rw [← hpin.lintegral_comp hH]
    exact (lintegral_prod_symm _ (show Measurable (fun a : G × (Fin (n+1) → G) =>
      H (e.symm a)) from hH.comp e.symm.measurable).aemeasurable).trans (by
      simp_rw [hinner]
      rw [lintegral_mul_const _ hJ, hrec, mul_assoc, Fin.prod_univ_castSucc])

/-- The Haar tree integral applies with arbitrary vertex labels. A
strictly decreasing rank toward the root supplies a valid integration
order. Each edge is indexed by its nonroot endpoint. -/
theorem referenceUV_rootedTree_haarMass_of_rank
    {G : Type*} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableSub₂ G]
    (μ : Measure G) [IsFiniteMeasure μ] [μ.IsAddRightInvariant]
    {n : ℕ} (root : Fin (n+1)) (rank : Fin (n+1) → ℕ)
    (hr : ∀ i, i ≠ root → rank root < rank i)
    (p : {i : Fin (n+1) // i ≠ root} → Fin (n+1)) (hp : ∀ i, rank (p i) < rank i.val)
    (d : {i : Fin (n+1) // i ≠ root} → G)
    (F : {i : Fin (n+1) // i ≠ root} → G → ℝ≥0∞) (hF : ∀ i, Measurable (F i)) :
    (∫⁻ t : Fin (n+1) → G, ∏ i, F i (t i.val + (d i - t (p i)))
      ∂Measure.pi (fun _ : Fin (n+1) => μ)) =
      μ Set.univ * ∏ i, ∫⁻ z, F i z ∂μ := by
  classical
  let I := {i : Fin (n+1) // i ≠ root}
  let σ := Tuple.sort rank
  have hσ : Monotone (rank ∘ σ) := Tuple.monotone_sort rank
  have hidx (i j : Fin (n+1)) (h : rank i < rank j) : σ.symm i < σ.symm j := by
    by_contra! hh
    have h' := hσ hh
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h'
    exact (not_le_of_gt h) h'
  have hroot : σ.symm root = 0 := by
    by_contra hh
    have hi : σ 0 ≠ root := by
      intro h
      apply hh
      rw [← h, σ.symm_apply_apply]
    have h := hidx root (σ 0) (hr _ hi)
    rw [σ.symm_apply_apply] at h
    exact (Fin.not_lt_zero _) h
  let f (i : Fin n) : I := ⟨σ i.succ, by
    intro h
    have he := congrArg σ.symm h
    rw [σ.symm_apply_apply, hroot] at he
    exact Fin.succ_ne_zero i he⟩
  have hfi : Function.Injective f := by
    intro i j h
    exact Fin.succ_injective _ (σ.injective (congrArg Subtype.val h))
  have hfs : Function.Surjective f := by
    intro x
    have h0 : σ.symm x.val ≠ 0 := by
      rw [← hroot]
      exact fun h => x.property (σ.symm.injective h)
    refine ⟨(σ.symm x.val).pred h0, Subtype.ext ?_⟩
    change σ ((σ.symm x.val).pred h0).succ = x.val
    rw [Fin.succ_pred, σ.apply_symm_apply]
  let e : Fin n ≃ I := Equiv.ofBijective f ⟨hfi,hfs⟩
  let p' (i : Fin n) : Fin (n+1) := σ.symm (p (e i))
  have hpa (i : Fin n) : (p' i).val ≤ i.val := by
    have h := hidx (p (e i)) (e i).val (hp (e i))
    change p' i < σ.symm (σ i.succ) at h
    rw [σ.symm_apply_apply] at h
    exact Nat.le_of_lt_succ h
  let T := fun (t : Fin (n+1) → G) => ∏ i : I, F i (t i.val + (d i - t (p i)))
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin (n+1) => G) σ
  have hT : Measurable T := by
    unfold T
    exact Finset.measurable_prod _ fun i _ => (hF i).comp
      ((measurable_pi_apply i.val).add (measurable_const.sub (measurable_pi_apply (p i))))
  have hM := measurePreserving_piCongrLeft (fun _ : Fin (n+1) => (μ : Measure G)) σ
  have hEt (t : Fin (n+1) → G) (i : Fin (n+1)) : E t i = t (σ.symm i) := by
    simp [E, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have heq (t : Fin (n+1) → G) : T (E t) =
      ∏ i : Fin n, F (e i) (t i.succ + (d (e i) - t (p' i))) := by
    symm
    apply Fintype.prod_equiv e
    intro i
    rw [hEt, hEt]
    change _ = F (e i) (t (σ.symm (σ i.succ)) + (d (e i) - t (p' i)))
    rw [σ.symm_apply_apply]
  change (∫⁻ t, T t ∂Measure.pi (fun _ : Fin (n+1) => μ)) = _
  calc
    _ = ∫⁻ t, T (E t) ∂Measure.pi (fun _ : Fin (n+1) => μ) :=
      (hM.lintegral_comp hT).symm
    _ = ∫⁻ t : Fin (n+1) → G, ∏ i : Fin n,
          F (e i) (t i.succ + (d (e i) - t (p' i))) ∂Measure.pi (fun _ : Fin (n+1) => μ) :=
      lintegral_congr heq
    _ = μ Set.univ * ∏ i : Fin n, ∫⁻ z, F (e i) z ∂μ :=
      referenceUV_rootedTree_haarMass μ n p' hpa (d ∘ e) (F ∘ e) (fun i => hF (e i))
    _ = _ := congrArg (μ Set.univ * ·) (Fintype.prod_equiv e _ _ (fun _ => rfl))

/-- Haar edge masses can be evaluated before integrating the incoming
relative positions. The coefficient configuration may carry arbitrary
finite mass on coincidences. -/
theorem referenceUV_rootedTree_haarMass_with_weight
    {G X : Type*} [MeasurableSpace G] [MeasurableSpace X]
    [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableSub₂ G]
    (μ : Measure G) [IsFiniteMeasure μ] [μ.IsAddRightInvariant]
    (ν : Measure X) [IsFiniteMeasure ν]
    {n : ℕ} (root : Fin (n+1)) (rank : Fin (n+1) → ℕ)
    (hr : ∀ i, i ≠ root → rank root < rank i)
    (p : {i : Fin (n+1) // i ≠ root} → Fin (n+1)) (hp : ∀ i, rank (p i) < rank i.val)
    (d : {i : Fin (n+1) // i ≠ root} → X → G) (hd : ∀ i, Measurable (d i))
    (F : {i : Fin (n+1) // i ≠ root} → G → ℝ≥0∞) (hF : ∀ i, Measurable (F i))
    (W : X → ℝ≥0∞) (hW : Measurable W) :
    (∫⁻ c : (Fin (n+1) → G) × X,
      W c.2 * ∏ i, F i (c.1 i.val + (d i c.2 - c.1 (p i)))
      ∂(Measure.pi (fun _ : Fin (n+1) => μ)).prod ν) =
      (∫⁻ x, W x ∂ν) * (μ Set.univ * ∏ i, ∫⁻ z, F i z ∂μ) := by
  let I := {i : Fin (n+1) // i ≠ root}
  let G₀ := Fin (n+1) → G
  let Q := fun (c : G₀ × X) => W c.2 * ∏ i : I, F i (c.1 i.val + (d i c.2 - c.1 (p i)))
  have hQ : Measurable Q :=
    (hW.comp measurable_snd).mul (Finset.measurable_prod _ fun i _ =>
      (hF i).comp (((measurable_pi_apply i.val).comp measurable_fst).add
        (((hd i).comp measurable_snd).sub ((measurable_pi_apply (p i)).comp measurable_fst))))
  change (∫⁻ c, Q c ∂(Measure.pi (fun _ : Fin (n+1) => μ)).prod ν) = _
  rw [lintegral_prod_symm _ hQ.aemeasurable]
  have hinner (x : X) : (∫⁻ t : G₀, Q (t,x) ∂Measure.pi (fun _ : Fin (n+1) => μ)) =
      W x * (μ Set.univ * ∏ i, ∫⁻ z, F i z ∂μ) := by
    have hi : Measurable (fun t : G₀ => ∏ i : I, F i (t i.val + (d i x - t (p i)))) :=
      Finset.measurable_prod _ fun i _ => (hF i).comp
        ((measurable_pi_apply i.val).add (measurable_const.sub (measurable_pi_apply (p i))))
    change (∫⁻ t : G₀, W x * ∏ i : I, F i (t i.val + (d i x - t (p i)))
      ∂Measure.pi (fun _ : Fin (n+1) => μ)) = _
    rw [lintegral_const_mul _ hi, referenceUV_rootedTree_haarMass_of_rank
      μ root rank hr p hp (fun i => d i x) F hF]
  simp_rw [hinner]
  exact lintegral_mul_const _ hW

end TiltedIsing.Impl.RG
