-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusSteinerChart
public import TiltedIsing.Impl.RG.ReferenceUVTreeHaarMass
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellHaarMass
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusShellPoisson
import TiltedIsing.Impl.RG.ReferenceDensityTorusGreen
import Mathlib.Tactic

/-! # Integrating the weighted tree part of a shell diagram -/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG

private theorem lintegral_pi_mul {n : ℕ} {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
    [∀ i, IsFiniteMeasure (μ i)] (F : ∀ i, X i → ℝ≥0∞) (hF : ∀ i, Measurable (F i)) :
    (∫⁻ x, ∏ i, F i (x i) ∂Measure.pi μ) =
      ∏ i, ∫⁻ z, F i z ∂μ i := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_one]
    rw [Measure.pi_of_empty]
    simp
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove X (0 : Fin (n+1))
    let μ' := fun i => μ ((0 : Fin (n+1)).succAbove i)
    let Q := fun (x : ∀ i, X i) => ∏ i, F i (x i)
    have hQ : Measurable Q :=
      Finset.measurable_prod _ fun i _ => (hF i).comp (measurable_pi_apply i)
    have hμ := (measurePreserving_piFinSuccAbove μ 0).symm e
    change (∫⁻ x, Q x ∂Measure.pi μ) = _
    rw [← hμ.lintegral_comp hQ]
    have he (x : X 0 × (∀ i : Fin n, X ((0 : Fin (n+1)).succAbove i))) :
        Q (e.symm x) = F 0 x.1 * ∏ i : Fin n, F ((0 : Fin (n+1)).succAbove i) (x.2 i) := by
      unfold Q
      rw [Fin.prod_univ_succAbove _ 0]
      simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_mk, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    simp_rw [he]
    have hG : Measurable (fun x : ∀ i : Fin n, X ((0 : Fin (n+1)).succAbove i) =>
        ∏ i, F ((0 : Fin (n+1)).succAbove i) (x i)) :=
      Finset.measurable_prod _ fun i _ => (hF _).comp (measurable_pi_apply i)
    have hP : Measurable (fun x : X 0 × (∀ i : Fin n, X ((0 : Fin (n+1)).succAbove i)) =>
        F 0 x.1 * ∏ i : Fin n, F ((0 : Fin (n+1)).succAbove i) (x.2 i)) :=
      ((hF 0).comp measurable_fst).mul (hG.comp measurable_snd)
    rw [lintegral_prod _ hP.aemeasurable]
    simp_rw [lintegral_const_mul _ hG]
    rw [lintegral_mul_const _ (hF 0), ih μ' _ (fun i => hF _), Fin.prod_univ_succAbove _ 0]

/-- The absolute spatial shell line is unchanged upon reversing an edge. -/
theorem referenceUV_finiteShell_norm_neg
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (hM : h ≤ M) (ω : Bool) (x : ℝ × ℝ) :
    ‖referenceDensityFiniteTorusShellKernel L hL M h ω (-x)‖ =
      ‖referenceDensityFiniteTorusShellKernel L hL M h ω x‖ := by
  rw [referenceTorus_finiteShell_eq_image L hL M _ hM ω (-x),
    referenceTorus_finiteShell_eq_image L hL M _ hM ω x,
    referenceDensityTorusShellImageKernel_eq_neg_unreflected L hL _ ω x]
  simp [referenceDensityTorusShellImageKernel]

/-- The retained set may use any slots of the incoming blocks. Its
weighted tree integral is bounded by one pinned mass per incoming
block, one weighted shell mass per line and the free root Haar area. -/
theorem referenceUV_torusShellTree_integral_le
    {n : ℕ} {I : Fin (n+1) → Type*} [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    {J : Type*} [Fintype J]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (κ : ℝ) (hκ : 0 ≤ κ)
    (root : Fin (n+1)) (rank : Fin (n+1) → ℕ)
    (hr : ∀ i, i ≠ root → rank root < rank i)
    (p : {i : Fin (n+1) // i ≠ root} → Fin (n+1)) (hp : ∀ i, rank (p i) < rank i.val)
    (a : ∀ i : {i : Fin (n+1) // i ≠ root}, I (p i))
    (b : ∀ i : {i : Fin (n+1) // i ≠ root}, I i.val)
    (ω : {i : Fin (n+1) // i ≠ root} → Bool) (keep : J → Σ i, I i)
    (μ : ∀ i, Measure (I i → ℝ × ℝ)) [∀ i, IsFiniteMeasure (μ i)] :
    let G := ReferenceUVSquareTorus L
    let R := fun (c : (Fin (n+1) → G) × (∀ i, I i → ℝ × ℝ)) i =>
      referenceUV_restoreLift L (c.1 i,c.2 i)
    (∫⁻ c, referenceUV_torusSteinerWeight L κ (fun j => R c (keep j).1 (keep j).2) *
        (∏ i : {i : Fin (n+1) // i ≠ root},
          ‖referenceDensityFiniteTorusShellKernel L hL M h (ω i)
            (R c i.val (b i) - R c (p i) (a i))‖ₑ)
      ∂(Measure.pi (fun _ : Fin (n+1) => (volume : Measure G))).prod (Measure.pi μ)) ≤
      (∏ i, ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂μ i) *
        ((volume : Measure G) Set.univ *
          ∏ i : {i : Fin (n+1) // i ≠ root},
            ∫⁻ z, referenceUV_torusShellEdgeMass L hL M h (ω i) κ z ∂volume) := by
  classical
  intro G R
  let V := {i : Fin (n+1) // i ≠ root}
  let X := ∀ i, I i → ℝ × ℝ
  let W := fun (x : X) => ∏ i, referenceUV_torusSteinerWeight L κ (x i)
  let F := fun i : V => referenceUV_torusShellEdgeMass L hL M h (ω i) κ
  let d := fun (i : V) (x : X) =>
    referenceUV_toSquareTorus L (x i.val (b i)) - referenceUV_toSquareTorus L (x (p i) (a i))
  have hW : Measurable W := Finset.measurable_prod _ fun i _ =>
    (referenceUV_torusSteinerWeight_measurable L κ).comp (measurable_pi_apply i)
  have hd (i : V) : Measurable (d i) := by
    exact ((referenceUV_toSquareTorus_measurable L).comp
      ((measurable_pi_apply (b i)).comp (measurable_pi_apply i.val))).sub
      ((referenceUV_toSquareTorus_measurable L).comp
        ((measurable_pi_apply (a i)).comp (measurable_pi_apply (p i))))
  have hF (i : V) : Measurable (F i) := referenceUV_torusShellEdgeMass_measurable L hL M h (ω i) κ
  have : (volume : Measure G).IsAddRightInvariant := by
    change ((volume : Measure (AddCircle L)).prod volume).IsAddRightInvariant
    infer_instance
  have hin := referenceUV_rootedTree_haarMass_with_weight
    (volume : Measure G) (Measure.pi μ) root rank hr p hp d hd F hF W hW
  rw [show (∫⁻ x, W x ∂Measure.pi μ) =
    ∏ i, ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂μ i from
    lintegral_pi_mul μ _ (fun i => referenceUV_torusSteinerWeight_measurable (I := I i) L κ)] at hin
  rw [← hin]
  apply lintegral_mono
  intro c
  let Y := fun i => Finset.univ.image (fun j : I i => referenceUV_toSquareTorus L (R c i j))
  let Q := fun i : V => referenceUV_toSquareTorus L (R c i.val (b i))
  let P := fun i : V => referenceUV_toSquareTorus L (R c (p i) (a i))
  have hset : Finset.univ.image (fun j : J => referenceUV_toSquareTorus L (R c (keep j).1 (keep j).2)) ⊆
      Finset.univ.biUnion Y := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_biUnion.mpr ⟨(keep j).1, Finset.mem_univ _,
      Finset.mem_image_of_mem _ (Finset.mem_univ (keep j).2)⟩
  obtain ⟨i⟩ := (inferInstance : Nonempty (I root))
  have hn : (Finset.univ.biUnion Y).Nonempty := ⟨referenceUV_toSquareTorus L (R c root i),
    Finset.mem_biUnion.mpr ⟨root, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩⟩
  have hg := (referenceUV_steinerWeight_mono κ hκ hn hset).trans
    (referenceUV_steinerWeight_tree_of_rank κ hκ root rank hr p hp Y P Q
      (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ (a i)))
      (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ (b i))))
  have hnonneg (B : Finset G) : 0 ≤ referenceUV_steinerWeight κ B := by
    unfold referenceUV_steinerWeight
    positivity
  have hE (i : V) : 0 ≤ referenceUV_steinerEdgeWeight κ (P i) (Q i) := by
    unfold referenceUV_steinerEdgeWeight
    positivity
  have hh := ENNReal.ofReal_le_ofReal hg
  rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => hnonneg (Y i)),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => hnonneg (Y i)),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => hE i)] at hh
  have hw (i : Fin (n+1)) :
      ENNReal.ofReal (referenceUV_steinerWeight κ (Y i)) =
        referenceUV_torusSteinerWeight L κ (c.2 i) :=
    referenceUV_torusSteinerWeight_restore L κ (c.1 i,c.2 i)
  simp_rw [hw] at hh
  refine le_trans (b := ((∏ i, referenceUV_torusSteinerWeight L κ (c.2 i)) *
    (∏ i : V, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (P i) (Q i)))) *
    (∏ i : V, ‖referenceDensityFiniteTorusShellKernel L hL M h (ω i)
      (R c i.val (b i) - R c (p i) (a i))‖ₑ)) ?_ ?_
  · exact mul_le_mul' hh le_rfl
  apply le_of_eq
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have hq (v : Fin (n+1)) (u : I v) :
      referenceUV_toSquareTorus L (R c v u) = referenceUV_toSquareTorus L (c.2 v u) + c.1 v :=
    referenceUV_squareCellLift_quotient L _
  have he : referenceUV_toSquareTorus L (R c i.val (b i) - R c (p i) (a i)) =
      c.1 i.val + (d i c.2 - c.1 (p i)) := by
    change (_ : AddCircle L × AddCircle L) = _
    have hsub (u v : ℝ × ℝ) : referenceUV_toSquareTorus L (u-v) =
        referenceUV_toSquareTorus L u - referenceUV_toSquareTorus L v :=
      Prod.ext (AddCircle.coe_sub L u.1 v.1) (AddCircle.coe_sub L u.2 v.2)
    rw [hsub, hq, hq]
    unfold d
    abel
  unfold F
  rw [← he, referenceUV_torusShellEdgeMass_eq, ENNReal.ofReal_mul (norm_nonneg _),
    ofReal_norm, mul_comm]
  unfold referenceUV_steinerEdgeWeight
  rw [dist_comm]

end TiltedIsing.Impl.RG
