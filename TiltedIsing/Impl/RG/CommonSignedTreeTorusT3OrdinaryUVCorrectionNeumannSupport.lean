-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionNeumannChains
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionNeumannEntries
import Mathlib.Tactic

/-! # Colour masks and the signed product on reciprocal chain assignments -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Transfer

/-- The chain summand is the product over its labelled steps, with the
single test at its terminal slot. `path j` consists of the opposite
colour and the outgoing same-colour slot of the compensator at step `j`. -/
theorem physicalT3_neumannChainWeight_eq_prod {ι : Type*}
    (C J : Matrix ι ι ℂ) (black : Bool) (test : ι → ℂ)
    (k : ℕ) (start : ι) (path : PhysicalT3NeumannChain ι k) :
    let moving : Fin (k+1) → ι := Fin.cons start (Prod.snd ∘ path)
    physicalT3NeumannChainWeight C J black test k start path =
      (∏ j : Fin k, physicalT3NeumannLink C J black
        (moving j.castSucc) (path j).1 (moving j.succ)) * test (moving (Fin.last k)) := by
  induction k generalizing start with
  | zero => simp [physicalT3NeumannChainWeight, Fin.last]
  | succ k ih =>
    intro moving
    rw [physicalT3NeumannChainWeight, ih]
    let tail : Fin (k+1) → ι := Fin.cons (path 0).2 (Prod.snd ∘ path ∘ Fin.succ)
    have hm (j : Fin (k+1)) : moving j.succ = tail j := by
      induction j using Fin.cases <;> simp [moving, tail]
    simp only [Fin.prod_univ_succ, Fin.castSucc_succ, Function.comp_apply]
    rw [show Fin.last (k+1) = (Fin.last k).succ from Fin.ext rfl, hm]
    have h0 : moving (0 : Fin (k+1)).castSucc = start := rfl
    rw [h0]
    simp only [hm, tail, Fin.cons_zero, mul_assoc]

/-- A nonzero reciprocal summand carries one colour on each moving
slot and the opposite colour on the contracted slot of every child. -/
theorem physicalT3_neumannChain_color_of_weight_ne_zero {ι : Type*}
    (color : ι → Bool) (C J : Matrix ι ι ℂ)
    (hC : ∀ i j, C i j ≠ 0 → color i = true ∧ color j = false)
    (hJ : ∀ i j, J i j ≠ 0 → color i = true ∧ color j = false)
    (test : ι → ℂ) (k : ℕ) (i : ι) (path : PhysicalT3NeumannChain ι k)
    (h : physicalT3NeumannChainWeight C J (color i) test k i path ≠ 0) :
    ∀ j, color (path j).1 = !color i ∧ color (path j).2 = color i := by
  rw [physicalT3_neumannChainWeight_eq_prod] at h
  intro j
  have hj : physicalT3NeumannLink C J (color i)
      ((Fin.cons (α := fun _ => ι) i (Prod.snd ∘ path)) j.castSucc) (path j).1 (path j).2 ≠ 0 := by
    intro hz
    have hprod := (mul_ne_zero_iff.mp h).1
    apply hprod
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simpa only [Fin.cons_succ,
      Function.comp_apply] using hz)
  cases hc : color i
  · rw [physicalT3NeumannLink, hc, if_neg Bool.false_ne_true, neg_ne_zero, mul_ne_zero_iff] at hj
    simp [hc, (hC _ _ hj.1).1, (hJ _ _ hj.2).2]
  · rw [physicalT3NeumannLink, hc, if_pos rfl, neg_ne_zero, mul_ne_zero_iff] at hj
    simp [hc, (hC _ _ hj.1).2, (hJ _ _ hj.2).1]

/-- The physical compensator matrix has a black row and white column
on every nonzero entry. -/
theorem physicalT3_windowCompensator_color_of_ne_zero
    {m : ℕ} (P : PhysicalDispersionSetup) (V : Finset Pt)
    (ix : Fin m ≃ JetLeg × V) (i j : Fin m)
    (h : vacuumPlanarSpatial_windowCompensator P V ix i j ≠ 0) :
    (ix i).1.1.val % 2 = 0 ∧ (ix j).1.1.val % 2 ≠ 0 := by
  simp only [vacuumPlanarSpatial_windowCompensator, Matrix.sum_apply] at h
  obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨a, _, hsa⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  rw [Matrix.single_apply] at hsa
  split_ifs at hsa with heq
  · rcases heq with ⟨hi,hj⟩
    rw [← hi, ← hj, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    change 2 * s.1.val % 2 = 0 ∧ (2 * s.1.val + 1) % 2 ≠ 0
    omega
  · contradiction

/-- The covariance on the same enumerated section uses the same
ordered colour mask as the physical selected-pair product. -/
theorem physicalT3_sectionCutoffMatrix_color_of_ne_zero
    {m : ℕ} (O : AdaptedInfraredCutoffData) (k : Fin 2) (V : Finset Pt)
    (ix : Fin m ≃ JetLeg × V) (i j : Fin m)
    (h : vacuumPlanarSpatial_sectionCutoffMatrix O k V ix i j ≠ 0) :
    (ix i).1.1.val % 2 = 0 ∧ (ix j).1.1.val % 2 ≠ 0 := by
  by_contra hn
  apply h
  change (if (ix i).1.1.val % 2 = 0 ∧ (ix j).1.1.val % 2 = 1 ∧
        infraredLabelFlavor (ix i).1.1 = infraredLabelFlavor (ix j).1.1
      then _ else 0) = 0
  exact if_neg fun hp => hn ⟨hp.1, by omega⟩

/-- The reciprocal summands outside the colour-preserving assignment
carrier vanish on the original physical finite section, at every order. -/
theorem physicalT3_sectionNeumannChain_weight_eq_zero_of_not_color
    {m : ℕ} (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    (V : Finset Pt) (ix : Fin m ≃ JetLeg × V) (i : Fin m)
    (test : Fin m → ℂ) (k : ℕ) (path : PhysicalT3NeumannChain (Fin m) k) :
    let color (j : Fin m) := decide ((ix j).1.1.val % 2 = 0)
    (¬ ∀ j, color (path j).1 = !color i ∧ color (path j).2 = color i) →
    physicalT3NeumannChainWeight (vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix)
      (vacuumPlanarSpatial_windowCompensator P V ix) (color i) test k i path = 0 := by
  intro color h
  by_contra hn
  apply h
  refine physicalT3_neumannChain_color_of_weight_ne_zero color _ _ ?_ ?_ test k i path hn
  · intro a b hab
    simpa only [color, decide_eq_true_eq, decide_eq_false_iff_not] using
      physicalT3_sectionCutoffMatrix_color_of_ne_zero O 0 V ix a b hab
  · intro a b hab
    simpa only [color, decide_eq_true_eq, decide_eq_false_iff_not] using
      physicalT3_windowCompensator_color_of_ne_zero P V ix a b hab

/-- The native child mask is also part of the supported address. Its
failure on any child makes the entire native coefficient zero. -/
theorem physicalT3_productionVertexWeight_eq_zero_of_not_childMask
    {n q t : ℕ} {a : GaussianOccurrenceFamily (Fin (n+1)) (q+q+t)}
    {S : Finset (Fin (q+q) → JetLeg × Pt)}
    (v : PhysicalT3ProductionVertex a [] S)
    (mask : (i : Fin (n+1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (U : SourceWord → Raw)
    (α : Fin t → JetLeg) (x : Fin t → Pt)
    (i : Fin (n+1)) (h : ¬ mask i (Prod.fst ∘ physicalT3PlaneChildWord α x v i)) :
    physicalT3ProductionVertexWeight mask g U α x v = 0 := by
  have hzero : sourceRGRawMaskedInput a mask (fun j => U (subword [] v.1 j)) i
      (Prod.fst ∘ physicalT3PlaneChildWord α x v i)
      (Prod.snd ∘ physicalT3PlaneChildWord α x v i) = 0 := by
    rw [sourceRGRawMaskedInput, ite_eq_right h]
  let K := sourceRGRawMaskedInput a mask (fun j => U (subword [] v.1 j))
  let occ := physicalT3PlaneOccurrences α x v
  have hi : jetKernelOneStepInputProduct a K occ = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hzero
  change _ * (_ * (jetKernelOneStepInputProduct a K occ * _)) = 0
  rw [hi]
  simp

end TiltedIsing.Impl.RG.Packet3
