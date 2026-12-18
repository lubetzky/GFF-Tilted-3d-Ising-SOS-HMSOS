-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftSymmetry
public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrderedQuarterTurn
import all TiltedIsing.Impl.RG.FiniteWindowLiftMajorant
import all TiltedIsing.Impl.RG.SelectedFiniteWindowLiftRelabel
import all TiltedIsing.Impl.RG.ReferenceUVTorusDilationMeasure
import TiltedIsing.Impl.RG.SelectedFiniteWindowDensityImage
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientRestore
import TiltedIsing.Impl.RG.ReferenceUVTorusProjectedPairing
import TiltedIsing.Impl.Reference.PlaneMarkedTrimComplexScale

/-! # Quarter-turn covariance of the signed ordinary UV plane lift -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference.Packet7R1

private theorem liftWeight_integrable {f q : ℕ} (L : ℝ) (o : Slots f q)
    (a : Slots f q → ℤ × ℤ) (μ : VM f q) [IsFiniteMeasure μ.variation] :
    μ.Integrable (packet9_liftWeight L o a) := by
  apply (integrable_const (1 : ℝ)).mono'
    (packet9_liftWeight_measurable L o a).aestronglyMeasurable
  refine Filter.Eventually.of_forall fun x => ?_
  have h : ‖packet9_liftWeight L o a x‖ₑ ≤ 1 := by
    rw [packet9_liftWeight_enorm]
    split_ifs with ha
    · exact ENNReal.inv_le_one.mpr (by exact_mod_cast Finset.card_pos.mpr ⟨a, ha⟩)
    · exact zero_le
  rw [← ofReal_norm, ← ENNReal.ofReal_one] at h
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp h

private theorem treeLift_complex_smul {f q : ℕ} (L : ℝ) (o : Slots f q) (μ : VM f q)
    [IsFiniteMeasure μ.variation] (c : ℂ) :
    treeLift L o (c • μ) = c • treeLift L o μ := by
  unfold treeLift
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← VectorMeasure.map_smul]
  congr 1
  let F := packet9_liftWeight L o a
  have hF : μ.Integrable F := liftWeight_integrable L o a μ
  have hcF : (c • μ).Integrable F := by
    show Integrable F (c • μ).variation
    rw [VectorMeasure.variation_smul]
    exact hF.smul_measure_nnreal
  ext E hE
  change ((c • μ).withDensity F (ContinuousLinearMap.mul ℝ ℂ)) E =
    (c • μ.withDensity F (ContinuousLinearMap.mul ℝ ℂ)) E
  rw [VectorMeasure.withDensity_apply hcF, VectorMeasure.smul_apply,
    VectorMeasure.withDensity_apply hF, VectorMeasure.restrict_smul]
  exact vectorIntegral_smul_complexMeasure _ c F
    (packet9_liftWeight_measurable L o a) (hF.restrict (s := E))

private theorem planeLift_map_of_torus_map_complex {f q : ℕ}
    (w : Window) (r : ℕ) (hL : 1 ≤ w.L)
    (η η' : Fin q → Bool) (β β' : Fin f → Bool × Bool)
    (A : (ℝ × ℝ) →+ (ℝ × ℝ)) (hA : Measurable A) (c : ℂ)
    (hTree : ∀ o (μ : VM f q), IsFiniteMeasure μ.variation →
      (treeLift w.L o μ).map (fun x => A ∘ x) = treeLift w.L o (μ.map (fun x => A ∘ x)))
    (hTorus : ∀ o, ((lift w r η β o).torus).map (fun x => A ∘ x) =
      c • (lift w r η' β' o).torus) (j : Slots f q) :
    ((lift w r η β j).plane).map (fun x => A ∘ x) = c • (lift w r η' β' j).plane := by
  let T : Pos f q → Pos f q := fun x => A ∘ x
  have hT : Measurable T := Measurable.of_eval fun i => hA.comp (measurable_pi_apply i)
  have hR := referenceUV_reanchor_measurable (G := ℝ × ℝ) j
  have hComm : T ∘ referenceUV_reanchor j = referenceUV_reanchor j ∘ T := by
    funext x i
    exact A.map_sub (x i) (x j)
  have hFinite (χ : Fin q → Bool) (γ : Fin f → Bool × Bool) (o : Slots f q) :
      IsFiniteMeasure (lift w r χ γ o).torus.variation := by
    let S (χ : Fin q → Bool) (γ : Fin f → Bool × Bool) (k : Slots f q) :=
      referenceUV_wrappedCoefficientReanchor w.L k (ordered w r χ γ k)
    have hS χ γ k : IsFiniteMeasure (S χ γ k).variation := by
      let : IsFiniteMeasure (ordered w r χ γ k).variation := ordered_finiteVariation w r χ γ k hL
      exact isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le w.L k _)
    exact referenceUV_symmetrizeCoefficient_finiteVariation S hS χ γ o
  have hPin (o : Slots f q) :
      (((treeLift w.L o (lift w r η β o).torus).map (referenceUV_reanchor j)).map T) =
        c • (treeLift w.L o (lift w r η' β' o).torus).map (referenceUV_reanchor j) := by
    rw [vmap_map _ hR hT, hComm, ← vmap_map _ hT hR]
    letI := hFinite η' β' o
    rw [hTree o _ (hFinite η β o), hTorus o, treeLift_complex_smul, VectorMeasure.map_smul]
  rw [finiteWindowLift_plane_eq_lift_wrapped w r hL η β j,
    finiteWindowLift_plane_eq_lift_wrapped w r hL η' β' j, VectorMeasure.map_smul]
  rw [← smul_comm _ c, vmap_sum]
  congr 1
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun o _ => hPin o

/-- Coordinatewise transport can be checked on the actual ordered UV
coefficients. The pin change and the two finite permutation projections
preserve that identity. -/
private theorem finiteWindowLift_torus_map_of_ordered_complex {f q : ℕ}
    (w : Window) (r : ℕ) [Nonempty (Fin (r+q))] (hL : 1 ≤ w.L)
    (η η' : Fin q → Bool) (β β' : Fin f → Bool × Bool)
    (A : (ℝ × ℝ) → (ℝ × ℝ)) (hA : Measurable A) (c : ℂ)
    (hOrdered : ∀ (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) (o : Slots f q),
      (ordered w r (η ∘ t) (β ∘ p) o).map (fun x => A ∘ x) =
        c • ordered w r (η' ∘ t) (β' ∘ p) o) (j : Slots f q) :
    ((lift w r η β j).torus).map (fun x => A ∘ x) = c • (lift w r η' β' j).torus := by
  let T : Pos f q → Pos f q := fun x => A ∘ x
  have hT : Measurable T := Measurable.of_eval fun i => hA.comp (measurable_pi_apply i)
  have hPin (χ : Fin q → Bool) (γ : Fin f → Bool × Bool) (o : Slots f q) :
      referenceUV_wrappedCoefficientReanchor w.L o (ordered w r χ γ o) = ordered w r χ γ o :=
    ordered_wrapReanchor_of_vertices w r χ γ o o hL
  let B (χ : Fin q → Bool) (γ : Fin f → Bool × Bool)
      (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) :=
    (p.sign : ℂ) • (ordered w r (χ ∘ t.symm) (γ ∘ p.symm) ((p.sumCongr t) j)).map
      (fun x => x ∘ p.sumCongr t)
  have hB (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) :
      (B η β p t).map T = c • B η' β' p t := by
    let e := p.sumCongr t
    let P : Pos f q → Pos f q := fun x => x ∘ e
    have hP : Measurable P := Measurable.of_eval fun i => measurable_pi_apply (e i)
    have hComm : T ∘ P = P ∘ T := rfl
    simp only [B, VectorMeasure.map_smul]
    change (p.sign : ℂ) • (((ordered w r (η ∘ t.symm) (β ∘ p.symm) (e j)).map P).map T) = _
    rw [vmap_map _ hP hT, hComm, ← vmap_map _ hT hP, hOrdered p.symm t.symm,
      VectorMeasure.map_smul, smul_comm]
  let a := ((f.factorial : ℂ) * (q.factorial : ℂ))⁻¹
  have hLift (χ : Fin q → Bool) (γ : Fin f → Bool × Bool) :
      (lift w r χ γ j).torus = a • ∑ p, ∑ t, B χ γ p t := by
    simp only [lift, referenceUV_symmetrizeCoefficient, hPin, a, B]
  rw [hLift, hLift, VectorMeasure.map_smul, ← smul_comm a c]
  congr 1
  simp only [vmap_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => hB p t

/-- The ordinary UV plane lift at positive coupling order transforms by
the product of chiral rotation phases on the retained black legs. -/
theorem finiteWindowLift_ordinary_plane_quarterTurn {f : ℕ} (w : Window)
    (hL : 1 ≤ w.L) (r : ℕ) (β : Fin f → Bool × Bool) (j : Slots f 0) :
    ((lift w (r+1) Fin.elim0 β j).plane).map (fun x i => (-(x i).2, (x i).1)) =
      (∏ i, if (β i).2 then (if (β i).1 then -Complex.I else Complex.I) else 1) •
        (lift w (r+1) Fin.elim0 β j).plane := by
  let : Nonempty (Fin (r+1+0)) := ⟨⟨0, Nat.succ_pos r⟩⟩
  let A : (ℝ × ℝ) →+ (ℝ × ℝ) :=
    { toFun := fun x => (-x.2, x.1)
      map_zero' := by simp
      map_add' := fun x y => Prod.ext (neg_add _ _) rfl }
  have hA : Measurable A := measurable_snd.neg.prodMk measurable_fst
  let phase (i : Fin f) : ℂ := if (β i).2 then (if (β i).1 then -Complex.I else Complex.I) else 1
  let d := ∏ i, phase i
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by
    rcases h : β i with ⟨χ, b⟩
    cases χ <;> cases b <;> simp [phase, h, Complex.I_ne_zero]
  have hOrdered (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin 0)) (o : Slots f 0) :
      (ordered w (r+1) (Fin.elim0 ∘ t) (β ∘ p) o).map (fun x => A ∘ x) =
        d • ordered w (r+1) (Fin.elim0 ∘ t) (β ∘ p) o := by
    rw [Subsingleton.elim (Fin.elim0 ∘ t) (Fin.elim0 : Fin 0 → Bool)]
    have hPhase := Equiv.prod_comp p phase
    let μ := ordered w (r+1) Fin.elim0 (β ∘ p) o
    have hRot : d⁻¹ • μ.map (fun x => A ∘ x) = μ := by
      have h := finiteWindow_ordered_quarterTurn w hL Fin.elim0 (β ∘ p) o (r := r+1)
      change ((∏ i : Fin 0, (if (Fin.elim0 i : Bool) then -Complex.I else Complex.I)) /
        (∏ i, phase (p i))) • μ.map (fun x => A ∘ x) = μ at h
      simpa only [Fintype.prod_empty, one_div, hPhase] using h
    calc
      _ = d • (d⁻¹ • μ.map (fun x => A ∘ x)) := by rw [smul_smul, mul_inv_cancel₀ hd, one_smul]
      _ = d • μ := congrArg (d • ·) hRot
  have hTorus := finiteWindowLift_torus_map_of_ordered_complex w (r+1) hL
    Fin.elim0 Fin.elim0 β β A hA d hOrdered
  exact planeLift_map_of_torus_map_complex w (r+1) hL Fin.elim0 Fin.elim0 β β A hA d
    (fun o μ h => @finiteWindowTreeLift_map_quarterTurn f 0 w.L o μ h) hTorus j

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
