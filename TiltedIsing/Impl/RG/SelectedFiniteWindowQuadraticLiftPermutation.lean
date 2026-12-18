-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowQuadraticLiftGeometry
import all TiltedIsing.Impl.RG.SelectedFiniteWindowQuadraticLiftGeometry
import all TiltedIsing.Impl.RG.FiniteWindowLiftMajorant
import all TiltedIsing.Impl.RG.FiniteWindowLiftProofs
import all TiltedIsing.Impl.RG.ReferenceUVTorusDilationMeasure
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientRestore
import Mathlib.Tactic

/-! # Relabelling the minimizing images of a quadratic coefficient -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference.GMT20Parameters MeasureTheory
open scoped ENNReal BigOperators

private theorem quadraticSlot_cases (i : Slots 2 0) : i = .inl 0 ∨ i = .inl 1 := by
  rcases i with i | i
  · fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · exact Fin.elim0 i

private theorem images_comp_iff {f q : ℕ} (e : Equiv.Perm (Slots f q)) (o : Slots f q)
    (a : Slots f q → ℤ × ℤ) :
    a ∘ e ∈ images (e.symm o) ↔ a ∈ images o := by
  classical
  simp only [images, Finset.mem_filter, Fintype.mem_piFinset, Function.comp_apply,
    e.apply_symm_apply, and_congr_left_iff]
  intro _
  constructor
  · intro h i
    simpa only [e.apply_symm_apply] using h (e.symm i)
  · exact fun h i => h (e i)

private theorem quadraticCost_comp (e : Equiv.Perm (Slots 2 0)) (x : Pos 2 0)
    (t : Finset (ForestPair (Fin (2+0)))) (ht : t ∈ wickSpanningTrees) :
    cost t (x ∘ e) = cost t x := by
  rw [quadraticTreeCost_eq _ _ ht, quadraticTreeCost_eq _ _ ht]
  simp only [Function.comp_apply]
  have hne : e (.inl 0) ≠ e (.inl 1) := e.injective.ne (by decide)
  rcases quadraticSlot_cases (e (.inl 0)) with h₀ | h₀ <;>
    rcases quadraticSlot_cases (e (.inl 1)) with h₁ | h₁
  · exact False.elim (hne (h₀.trans h₁.symm))
  · rw [h₀, h₁]
  · rw [h₀, h₁]
    congr 1
    unfold planeNorm
    congr 1
    simp only [Prod.fst_sub, Prod.snd_sub]
    ring
  · exact False.elim (hne (h₀.trans h₁.symm))

/-- Permuting the two retained slots transports all minimizing image
assignments bijectively, including ties at the boundary of the period cell. -/
theorem quadraticWindowBest_comp_iff (L : ℝ) (e : Equiv.Perm (Slots 2 0)) (o : Slots 2 0)
    (x : Pos 2 0) (a : Slots 2 0 → ℤ × ℤ) :
    a ∘ e ∈ best L (e.symm o) (x ∘ e) ↔ a ∈ best L o x := by
  classical
  have hm (b : Slots 2 0 → ℤ × ℤ) :
      moved L (b ∘ e) (x ∘ e) = moved L b x ∘ e := rfl
  simp only [best, Finset.mem_filter, images_comp_iff, hm, and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨t, ht, h⟩
    refine ⟨t, ht, fun b hb u hu => ?_⟩
    have h' := h (b ∘ e) ((images_comp_iff e o b).mpr hb) u hu
    simpa only [hm, quadraticCost_comp e _ _ ht, quadraticCost_comp e _ _ hu] using h'
  · rintro ⟨t, ht, h⟩
    refine ⟨t, ht, fun b hb u hu => ?_⟩
    let c := b ∘ e.symm
    have hcb : c ∘ e = b := funext fun i => congrArg b (e.symm_apply_apply i)
    have hc : c ∈ images o := by
      have hm' := (images_comp_iff e.symm (e.symm o) b).mpr hb
      simpa only [Equiv.symm_symm, Equiv.apply_symm_apply] using hm'
    have hbmove : moved L b (x ∘ e) = moved L c x ∘ e :=
      (congrArg (fun d => moved L d (x ∘ e)) hcb).symm.trans (hm c)
    rw [hbmove, quadraticCost_comp e _ _ ht, quadraticCost_comp e _ _ hu]
    exact h c hc u hu

/-- The signed quadratic image average commutes with the fermion
permutation, with its pin transported along the same permutation. -/
theorem quadraticWindowTreeLift_map_permute (L : ℝ)
    (p : Equiv.Perm (Fin 2)) (t : Equiv.Perm (Fin 0))
    (o : Slots 2 0) (μ : VM 2 0) [IsFiniteMeasure μ.variation] :
    let e := p.sumCongr t
    (treeLift L o μ).map (fun x => x ∘ e) =
      treeLift L (e.symm o) (μ.map (fun x => x ∘ e)) := by
  classical
  intro e
  let E : (Slots 2 0 → ℤ × ℤ) ≃ (Slots 2 0 → ℤ × ℤ) :=
    Equiv.arrowCongr e.symm (Equiv.refl _)
  have hE (a : Slots 2 0 → ℤ × ℤ) : E a = a ∘ e := rfl
  have hImages : (images o).map E.toEmbedding = images (e.symm o) := by
    ext a
    constructor
    · rintro ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
      exact (images_comp_iff e o b).mpr hb
    · intro ha
      refine Finset.mem_map.mpr ⟨E.symm a, ?_, E.apply_symm_apply a⟩
      have he : E.symm a ∘ e = a := (hE _).symm.trans (E.apply_symm_apply a)
      exact (images_comp_iff e o (E.symm a)).mp (by rw [he]; exact ha)
  have hBest (x : Pos 2 0) : (best L o x).map E.toEmbedding =
      best L (e.symm o) (x ∘ e) := by
    ext a
    constructor
    · rintro ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
      exact (quadraticWindowBest_comp_iff L e o x b).mpr hb
    · intro ha
      refine Finset.mem_map.mpr ⟨E.symm a, ?_, E.apply_symm_apply a⟩
      have he : E.symm a ∘ e = a := (hE _).symm.trans (E.apply_symm_apply a)
      exact (quadraticWindowBest_comp_iff L e o x (E.symm a)).mp (by rw [he]; exact ha)
  have hSign (a : Slots 2 0 → ℤ × ℤ) : referenceUV_liftSign (E a) = referenceUV_liftSign a := by
    unfold referenceUV_liftSign
    change (∏ i : Fin 2, referenceDensityTorusImageSign (a (.inl (p i)))) = _
    exact Equiv.prod_comp p (fun i => referenceDensityTorusImageSign (a (.inl i)))
  have hWeight (a : Slots 2 0 → ℤ × ℤ) (x : Pos 2 0) :
      packet9_liftWeight L (e.symm o) (E a) (x ∘ e) = packet9_liftWeight L o a x := by
    have hcard := congrArg Finset.card (hBest x)
    rw [Finset.card_map] at hcard
    have ha : E a ∈ best L (e.symm o) (x ∘ e) ↔ a ∈ best L o x :=
      quadraticWindowBest_comp_iff L e o x a
    simp only [packet9_liftWeight, ha, hSign, ← hcard]
  have hm : Measurable (fun x : Pos 2 0 => x ∘ e) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hmove (a : Slots 2 0 → ℤ × ℤ) : Measurable (moved L a) :=
    Measurable.of_eval fun _ => (measurable_pi_apply _).add measurable_const
  unfold treeLift
  rw [vmap_sum, ← hImages, Finset.sum_map]
  refine Finset.sum_congr rfl fun a _ => ?_
  change ((μ.withDensity (packet9_liftWeight L o a) (ContinuousLinearMap.mul ℝ ℂ)).map
    (moved L a)).map (fun x => x ∘ e) =
      ((μ.map (fun x => x ∘ e)).withDensity (packet9_liftWeight L (e.symm o) (E a))
        (ContinuousLinearMap.mul ℝ ℂ)).map (moved L (E a))
  have hBound (x : Pos 2 0) : ‖packet9_liftWeight L (e.symm o) (E a) x‖ ≤ 1 := by
    have h : ‖packet9_liftWeight L (e.symm o) (E a) x‖ₑ ≤ 1 := by
      rw [packet9_liftWeight_enorm]
      split_ifs with hb
      · have hcard : (1 : ℝ≥0∞) ≤ (best L (e.symm o) x).card := by
          exact_mod_cast Finset.card_pos.mpr ⟨_, hb⟩
        exact (ENNReal.inv_le_one).2 hcard
      · exact zero_le
    rw [← ofReal_norm, ← ENNReal.ofReal_one] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp h
  rw [referenceUV_map_withDensity_pullback μ _ hm _
    (packet9_liftWeight_measurable L (e.symm o) (E a)) 1 hBound]
  have hfun : packet9_liftWeight L (e.symm o) (E a) ∘ (fun x => x ∘ e) =
      packet9_liftWeight L o a := funext (hWeight a)
  rw [hfun, vmap_map _ (hmove a) hm, vmap_map _ hm (hmove (E a))]
  rfl

private theorem treeLift_real_smul (L : ℝ) (o : Slots 2 0) (c : ℝ) (μ : VM 2 0) :
    treeLift L o (c • μ) = c • treeLift L o μ := by
  unfold treeLift
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => by
    rw [withDensity_smul_measure, VectorMeasure.map_smul]

private theorem treeLift_finsetSum {I : Type*} (L : ℝ) (o : Slots 2 0)
    (S : Finset I) (μ : I → VM 2 0) (hμ : ∀ i, IsFiniteMeasure (μ i).variation) :
    treeLift L o (∑ i ∈ S, μ i) = ∑ i ∈ S, treeLift L o (μ i) := by
  classical
  unfold treeLift
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  let wt := packet9_liftWeight L o a
  let B := ContinuousLinearMap.mul ℝ ℂ
  have hInt (i : I) : (μ i).Integrable wt :=
    letI := hμ i
    best_density_integrable_of_finiteVariation L o a (μ i)
  have hDensity : (∑ i ∈ S, μ i).withDensity wt B = ∑ i ∈ S, (μ i).withDensity wt B := by
    ext A hA
    let ev : VM 2 0 →+ ℂ := { toFun := fun ν => ν A, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have he : (∑ i ∈ S, (μ i).withDensity wt B) A = ∑ i ∈ S, (μ i).withDensity wt B A :=
      map_sum ev _ _
    rw [VectorMeasure.withDensity_apply (VectorMeasure.Integrable.finsetSum_vectorMeasure (fun i _ => hInt i)), he]
    simp_rw [VectorMeasure.withDensity_apply (hInt _)]
    change (∫ᵛ x in A, wt x ∂[B; ∑ i ∈ S, μ i]) = _
    have hRestrict : (∑ i ∈ S, μ i).restrict A = ∑ i ∈ S, (μ i).restrict A :=
      map_sum (VectorMeasure.restrictₗ (R := ℝ) A) _ _
    rw [hRestrict, VectorMeasure.integral_finsetSum_vectorMeasure (fun i _ => (hInt i).restrict)]
  change ((∑ i ∈ S, μ i).withDensity wt B).map (moved L a) =
    ∑ i ∈ S, ((μ i).withDensity wt B).map (moved L a)
  rw [hDensity, vmap_sum]

private theorem quadraticWindow_treeLift_symmetrize
    (L : ℝ) (W : (Fin 0 → Bool) → (Fin 2 → Bool × Bool) → Slots 2 0 → VM 2 0)
    (hW : ∀ η β o, IsFiniteMeasure (W η β o).variation)
    (η : Fin 0 → Bool) (β : Fin 2 → Bool × Bool) (j : Slots 2 0) :
    referenceUV_symmetrizeCoefficient
      (fun χ γ k => (2 : ℂ)⁻¹ • ∑ o : Slots 2 0,
        (treeLift L o (W χ γ o)).map (referenceUV_reanchor k)) η β j =
    (2 : ℂ)⁻¹ • ∑ o : Slots 2 0, (treeLift L o
      (referenceUV_symmetrizeCoefficient W η β o)).map (referenceUV_reanchor j) := by
  classical
  let A := (((2 : ℕ).factorial : ℂ) * ((0 : ℕ).factorial : ℂ))⁻¹
  let F (o : Slots 2 0) (μ : VM 2 0) := (treeLift L o μ).map (referenceUV_reanchor j)
  let C (p : Equiv.Perm (Fin 2)) (t : Equiv.Perm (Fin 0)) (o : Slots 2 0) :=
    let e := p.sumCongr t
    (W (η ∘ t.symm) (β ∘ p.symm) (e o)).map (fun x => x ∘ e)
  have hC (p t o) : IsFiniteMeasure (C p t o).variation := by
    dsimp only [C]
    let := hW (η ∘ t.symm) (β ∘ p.symm) (p.sumCongr t o)
    infer_instance
  have hFsm (o : Slots 2 0) (c : ℝ) (μ : VM 2 0) : F o ((c : ℂ) • μ) = (c : ℂ) • F o μ := by
    simp only [F, ← vreal_smul_eq, treeLift_real_smul, VectorMeasure.map_smul]
  have hFsum {I : Type} (o : Slots 2 0) (S : Finset I) (μ : I → VM 2 0)
      (hμ : ∀ i, IsFiniteMeasure (μ i).variation) :
      F o (∑ i ∈ S, μ i) = ∑ i ∈ S, F o (μ i) := by
    simp only [F, treeLift_finsetSum L o S μ hμ, vmap_sum]
  have hPin (p : Equiv.Perm (Fin 2)) (t : Equiv.Perm (Fin 0)) :
      let e := p.sumCongr t
      ((2 : ℂ)⁻¹ • ∑ o : Slots 2 0,
        (treeLift L o (W (η ∘ t.symm) (β ∘ p.symm) o)).map (referenceUV_reanchor (e j))).map
        (fun x => x ∘ e) = (2 : ℂ)⁻¹ • ∑ o : Slots 2 0, F o (C p t o) := by
    intro e
    let M (o : Slots 2 0) := W (η ∘ t.symm) (β ∘ p.symm) o
    have hm : Measurable (fun x : Pos 2 0 => x ∘ e) :=
      Measurable.of_eval fun _ => measurable_pi_apply _
    have hr (k : Slots 2 0) : Measurable (referenceUV_reanchor (G := ℝ × ℝ) k) :=
      referenceUV_reanchor_measurable k
    rw [VectorMeasure.map_smul, vmap_sum]
    apply congrArg ((2 : ℂ)⁻¹ • ·)
    calc
      _ = ∑ o : Slots 2 0, ((treeLift L (e o) (M (e o))).map (referenceUV_reanchor (e j))).map
          (fun x => x ∘ e) := (Equiv.sum_comp e _).symm
      _ = _ := by
        refine Finset.sum_congr rfl fun o _ => ?_
        let : IsFiniteMeasure (M (e o)).variation := hW _ _ _
        have hPerm := quadraticWindowTreeLift_map_permute L p t (e o) (M (e o))
        dsimp only at hPerm
        rw [Equiv.symm_apply_apply] at hPerm
        change ((treeLift L (e o) (M (e o))).map (referenceUV_reanchor (e j))).map
          (fun x => x ∘ e) =
          (treeLift L o ((M (e o)).map (fun x => x ∘ e))).map (referenceUV_reanchor j)
        rw [← hPerm, vmap_map _ (hr (e j)) hm, vmap_map _ hm (hr j)]
        rfl
  have hA : A = ((1/2 : ℝ) : ℂ) := by norm_num [A]
  have hSign (p : Equiv.Perm (Fin 2)) : (p.sign : ℂ) = (((p.sign : ℤ) : ℝ) : ℂ) := by
    exact (Complex.ofReal_intCast _).symm
  have hSumF (o : Slots 2 0) :
      A • (∑ p, ∑ t, (p.sign : ℂ) • F o (C p t o)) =
        F o (A • ∑ p, ∑ t, (p.sign : ℂ) • C p t o) := by
    rw [hA, hFsm]
    apply congrArg (((1/2 : ℝ) : ℂ) • ·)
    rw [hFsum o Finset.univ _ (fun p => ?_)]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [hFsum o Finset.univ _ (fun t => ?_)]
      · refine Finset.sum_congr rfl fun t _ => ?_
        rw [hSign p, hFsm]
      · rw [VectorMeasure.variation_smul]
        let := hC p t o
        infer_instance
    · exact nativeWindow_finsetSum_finiteVariation _ _ fun t => by
        rw [VectorMeasure.variation_smul]
        let := hC p t o
        infer_instance
  unfold referenceUV_symmetrizeCoefficient
  simp only [hPin]
  change A • (∑ p, ∑ t, (p.sign : ℂ) • ((2 : ℂ)⁻¹ • ∑ o, F o (C p t o))) =
    (2 : ℂ)⁻¹ • ∑ o, F o (A • ∑ p, ∑ t, (p.sign : ℂ) • C p t o)
  have hcomm (p : Equiv.Perm (Fin 2)) (V : VM 2 0) :
      (p.sign : ℂ) • ((2 : ℂ)⁻¹ • V) = (2 : ℂ)⁻¹ • ((p.sign : ℂ) • V) :=
    smul_comm _ _ _
  simp_rw [hcomm]
  simp only [← Finset.smul_sum, smul_comm A ((2 : ℂ)⁻¹)]
  apply congrArg ((2 : ℂ)⁻¹ • ·)
  calc
    A • (∑ p, (p.sign : ℂ) • ∑ t, ∑ o, F o (C p t o)) =
        A • (∑ o, ∑ p, ∑ t, (p.sign : ℂ) • F o (C p t o)) := by
      refine congrArg (A • ·) ?_
      simp only [Finset.smul_sum]
      calc
        _ = ∑ p, ∑ o, ∑ t, (p.sign : ℂ) • F o (C p t o) := by
          exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = _ := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun o _ => ?_
      simpa only [Finset.smul_sum] using hSumF o

/-- The quadratic window lift may be applied after the signed fermion
projection. It lifts each projected pin and averages only the final change
of anchor. Thus the moment estimate can use projected native coefficients. -/
theorem quadraticWindowLift_plane_eq_lift_wrapped (w : Window) (r : ℕ) (hL : 1 ≤ w.L)
    (β : Fin 2 → Bool × Bool) (j : Slots 2 0) :
    (lift w r (Fin.elim0 : Fin 0 → Bool) β j).plane =
      (2 : ℂ)⁻¹ • ∑ o : Slots 2 0,
        (treeLift w.L o (lift w r (Fin.elim0 : Fin 0 → Bool) β o).torus).map
          (referenceUV_reanchor j) := by
  let : Fact (0 < w.L) := ⟨w.pos⟩
  let W (η : Fin 0 → Bool) (γ : Fin 2 → Bool × Bool) (o : Slots 2 0) :=
    referenceUV_wrappedCoefficientReanchor w.L o (ordered w r η γ o)
  have hW η γ o : IsFiniteMeasure (W η γ o).variation := by
    let : IsFiniteMeasure (ordered w r η γ o).variation := ordered_finiteVariation w r η γ o hL
    exact isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le w.L o _)
  exact quadraticWindow_treeLift_symmetrize w.L W hW Fin.elim0 β j

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
