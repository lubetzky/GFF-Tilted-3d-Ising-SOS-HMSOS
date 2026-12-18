-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowBestRelabel
import all TiltedIsing.Impl.RG.SelectedFiniteWindowQuadraticLiftPermutation
import all TiltedIsing.Impl.RG.FiniteWindowLiftMajorant
import all TiltedIsing.Impl.RG.FiniteWindowLiftProofs
import all TiltedIsing.Impl.RG.ReferenceUVTorusDilationMeasure
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientRestore

/-! # Signed tree lifts commute with the complete slot permutations -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open MeasureTheory
open scoped ENNReal BigOperators

/-- The signed finite-window image average commutes with the fermion
permutation, with the pin and source slots transported along the same permutation. -/
theorem finiteWindowTreeLift_map_permute {f q : ℕ} (L : ℝ)
    (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q))
    (o : Slots f q) (μ : VM f q) [IsFiniteMeasure μ.variation] :
    let e := p.sumCongr t
    (treeLift L o μ).map (fun x => x ∘ e) =
      treeLift L (e.symm o) (μ.map (fun x => x ∘ e)) := by
  classical
  intro e
  let E : (Slots f q → ℤ × ℤ) ≃ (Slots f q → ℤ × ℤ) :=
    Equiv.arrowCongr e.symm (Equiv.refl _)
  have hE (a : Slots f q → ℤ × ℤ) : E a = a ∘ e := rfl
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
  have hBest (x : Pos f q) : (best L o x).map E.toEmbedding =
      best L (e.symm o) (x ∘ e) := by
    ext a
    constructor
    · rintro ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
      exact (finiteWindowBest_comp_iff L e o x b).mpr hb
    · intro ha
      refine Finset.mem_map.mpr ⟨E.symm a, ?_, E.apply_symm_apply a⟩
      have he : E.symm a ∘ e = a := (hE _).symm.trans (E.apply_symm_apply a)
      exact (finiteWindowBest_comp_iff L e o x (E.symm a)).mp (by rw [he]; exact ha)
  have hSign (a : Slots f q → ℤ × ℤ) : referenceUV_liftSign (E a) = referenceUV_liftSign a := by
    unfold referenceUV_liftSign
    change (∏ i : Fin f, referenceDensityTorusImageSign (a (.inl (p i)))) = _
    exact Equiv.prod_comp p (fun i => referenceDensityTorusImageSign (a (.inl i)))
  have hWeight (a : Slots f q → ℤ × ℤ) (x : Pos f q) :
      packet9_liftWeight L (e.symm o) (E a) (x ∘ e) = packet9_liftWeight L o a x := by
    have hcard := congrArg Finset.card (hBest x)
    rw [Finset.card_map] at hcard
    have ha : E a ∈ best L (e.symm o) (x ∘ e) ↔ a ∈ best L o x :=
      finiteWindowBest_comp_iff L e o x a
    simp only [packet9_liftWeight, ha, hSign, ← hcard]
  have hm : Measurable (fun x : Pos f q => x ∘ e) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hmove (a : Slots f q → ℤ × ℤ) : Measurable (moved L a) :=
    Measurable.of_eval fun _ => (measurable_pi_apply _).add measurable_const
  unfold treeLift
  rw [vmap_sum, ← hImages, Finset.sum_map]
  refine Finset.sum_congr rfl fun a _ => ?_
  change ((μ.withDensity (packet9_liftWeight L o a) (ContinuousLinearMap.mul ℝ ℂ)).map
    (moved L a)).map (fun x => x ∘ e) =
      ((μ.map (fun x => x ∘ e)).withDensity (packet9_liftWeight L (e.symm o) (E a))
        (ContinuousLinearMap.mul ℝ ℂ)).map (moved L (E a))
  have hBound (x : Pos f q) : ‖packet9_liftWeight L (e.symm o) (E a) x‖ ≤ 1 := by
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

private theorem finiteWindowTreeLift_real_smul {f q : ℕ} (L : ℝ) (o : Slots f q) (c : ℝ) (μ : VM f q) :
    treeLift L o (c • μ) = c • treeLift L o μ := by
  unfold treeLift
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => by
    rw [withDensity_smul_measure, VectorMeasure.map_smul]

private theorem finiteWindowTreeLift_finsetSum {I : Type*} {f q : ℕ} (L : ℝ) (o : Slots f q)
    (S : Finset I) (μ : I → VM f q) (hμ : ∀ i, IsFiniteMeasure (μ i).variation) :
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
    let ev : VM f q →+ ℂ := { toFun := fun ν => ν A, map_zero' := rfl, map_add' := fun _ _ => rfl }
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

private theorem finiteWindowTreeLift_symmetrize {f q : ℕ}
    (L : ℝ) (W : (Fin q → Bool) → (Fin f → Bool × Bool) → Slots f q → VM f q)
    (hW : ∀ η β o, IsFiniteMeasure (W η β o).variation)
    (η : Fin q → Bool) (β : Fin f → Bool × Bool) (j : Slots f q) :
    referenceUV_symmetrizeCoefficient
      (fun χ γ k => ((f+q : ℕ) : ℂ)⁻¹ • ∑ o : Slots f q,
        (treeLift L o (W χ γ o)).map (referenceUV_reanchor k)) η β j =
    ((f+q : ℕ) : ℂ)⁻¹ • ∑ o : Slots f q, (treeLift L o
      (referenceUV_symmetrizeCoefficient W η β o)).map (referenceUV_reanchor j) := by
  classical
  let A := ((f.factorial : ℂ) * (q.factorial : ℂ))⁻¹
  let F (o : Slots f q) (μ : VM f q) := (treeLift L o μ).map (referenceUV_reanchor j)
  let C (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) (o : Slots f q) :=
    let e := p.sumCongr t
    (W (η ∘ t.symm) (β ∘ p.symm) (e o)).map (fun x => x ∘ e)
  have hC (p t o) : IsFiniteMeasure (C p t o).variation := by
    dsimp only [C]
    let := hW (η ∘ t.symm) (β ∘ p.symm) (p.sumCongr t o)
    infer_instance
  have hFsm (o : Slots f q) (c : ℝ) (μ : VM f q) : F o ((c : ℂ) • μ) = (c : ℂ) • F o μ := by
    simp only [F, ← vreal_smul_eq, finiteWindowTreeLift_real_smul, VectorMeasure.map_smul]
  have hFsum {I : Type} (o : Slots f q) (S : Finset I) (μ : I → VM f q)
      (hμ : ∀ i, IsFiniteMeasure (μ i).variation) :
      F o (∑ i ∈ S, μ i) = ∑ i ∈ S, F o (μ i) := by
    simp only [F, finiteWindowTreeLift_finsetSum L o S μ hμ, vmap_sum]
  have hPin (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) :
      let e := p.sumCongr t
      (((f+q : ℕ) : ℂ)⁻¹ • ∑ o : Slots f q,
        (treeLift L o (W (η ∘ t.symm) (β ∘ p.symm) o)).map (referenceUV_reanchor (e j))).map
        (fun x => x ∘ e) = ((f+q : ℕ) : ℂ)⁻¹ • ∑ o : Slots f q, F o (C p t o) := by
    intro e
    let M (o : Slots f q) := W (η ∘ t.symm) (β ∘ p.symm) o
    have hm : Measurable (fun x : Pos f q => x ∘ e) :=
      Measurable.of_eval fun _ => measurable_pi_apply _
    have hr (k : Slots f q) : Measurable (referenceUV_reanchor (G := ℝ × ℝ) k) :=
      referenceUV_reanchor_measurable k
    rw [VectorMeasure.map_smul, vmap_sum]
    apply congrArg (((f+q : ℕ) : ℂ)⁻¹ • ·)
    calc
      _ = ∑ o : Slots f q, ((treeLift L (e o) (M (e o))).map (referenceUV_reanchor (e j))).map
          (fun x => x ∘ e) := (Equiv.sum_comp e _).symm
      _ = _ := by
        refine Finset.sum_congr rfl fun o _ => ?_
        let : IsFiniteMeasure (M (e o)).variation := hW _ _ _
        have hPerm := finiteWindowTreeLift_map_permute L p t (e o) (M (e o))
        dsimp only at hPerm
        rw [Equiv.symm_apply_apply] at hPerm
        change ((treeLift L (e o) (M (e o))).map (referenceUV_reanchor (e j))).map
          (fun x => x ∘ e) =
          (treeLift L o ((M (e o)).map (fun x => x ∘ e))).map (referenceUV_reanchor j)
        rw [← hPerm, vmap_map _ (hr (e j)) hm, vmap_map _ hm (hr j)]
        rfl
  let α : ℝ := ((f.factorial : ℝ) * (q.factorial : ℝ))⁻¹
  have hA : A = (α : ℂ) := by
    simp only [A,α,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_natCast]
  have hSign (p : Equiv.Perm (Fin f)) : (p.sign : ℂ) = (((p.sign : ℤ) : ℝ) : ℂ) := by
    exact (Complex.ofReal_intCast _).symm
  have hSumF (o : Slots f q) :
      A • (∑ p, ∑ t, (p.sign : ℂ) • F o (C p t o)) =
        F o (A • ∑ p, ∑ t, (p.sign : ℂ) • C p t o) := by
    rw [hA, hFsm]
    apply congrArg ((α : ℂ) • ·)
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
  change A • (∑ p, ∑ t, (p.sign : ℂ) • (((f+q : ℕ) : ℂ)⁻¹ • ∑ o, F o (C p t o))) =
    ((f+q : ℕ) : ℂ)⁻¹ • ∑ o, F o (A • ∑ p, ∑ t, (p.sign : ℂ) • C p t o)
  have hcomm (p : Equiv.Perm (Fin f)) (V : VM f q) :
      (p.sign : ℂ) • (((f+q : ℕ) : ℂ)⁻¹ • V) = ((f+q : ℕ) : ℂ)⁻¹ • ((p.sign : ℂ) • V) :=
    smul_comm _ _ _
  simp_rw [hcomm]
  simp only [← Finset.smul_sum, smul_comm A (((f+q : ℕ) : ℂ)⁻¹)]
  apply congrArg (((f+q : ℕ) : ℂ)⁻¹ • ·)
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

/-- The finite-window lift may be applied after the signed fermion
projection. It lifts each projected pin and averages only the final change
of anchor. Thus the moment estimate can use projected native coefficients. -/
theorem finiteWindowLift_plane_eq_lift_wrapped {f q : ℕ} (w : Window) (r : ℕ) (hL : 1 ≤ w.L)
    (η : Fin q → Bool) (β : Fin f → Bool × Bool) (j : Slots f q) :
    (lift w r η β j).plane =
      ((f+q : ℕ) : ℂ)⁻¹ • ∑ o : Slots f q,
        (treeLift w.L o (lift w r η β o).torus).map
          (referenceUV_reanchor j) := by
  let : Fact (0 < w.L) := ⟨w.pos⟩
  let W (η : Fin q → Bool) (γ : Fin f → Bool × Bool) (o : Slots f q) :=
    referenceUV_wrappedCoefficientReanchor w.L o (ordered w r η γ o)
  have hW η γ o : IsFiniteMeasure (W η γ o).variation := by
    let : IsFiniteMeasure (ordered w r η γ o).variation := ordered_finiteVariation w r η γ o hL
    exact isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le w.L o _)
  exact finiteWindowTreeLift_symmetrize w.L W hW η β j

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
