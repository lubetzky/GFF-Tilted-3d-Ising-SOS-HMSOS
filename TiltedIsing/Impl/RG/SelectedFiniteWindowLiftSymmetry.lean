-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftQuarterTurn
import all TiltedIsing.Impl.RG.SelectedFiniteWindowLiftRelabel
import all TiltedIsing.Impl.RG.FiniteWindowLiftMajorant
import all TiltedIsing.Impl.RG.ReferenceUVTorusDilationMeasure
import TiltedIsing.Impl.RG.SelectedFiniteWindowDensityImage
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientRestore
import TiltedIsing.Impl.RG.ReferenceUVTorusProjectedPairing

/-! # Square symmetries of the projected plane lift -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

private theorem planeLift_map_of_torus_map {f q : ℕ}
    (w : Window) (r : ℕ) (hL : 1 ≤ w.L)
    (η η' : Fin q → Bool) (β β' : Fin f → Bool × Bool)
    (A : (ℝ × ℝ) →+ (ℝ × ℝ)) (hA : Measurable A) (c : ℝ)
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
  have hFinite (o : Slots f q) : IsFiniteMeasure (lift w r η β o).torus.variation := by
    let S (χ : Fin q → Bool) (γ : Fin f → Bool × Bool) (k : Slots f q) :=
      referenceUV_wrappedCoefficientReanchor w.L k (ordered w r χ γ k)
    have hS χ γ k : IsFiniteMeasure (S χ γ k).variation := by
      let : IsFiniteMeasure (ordered w r χ γ k).variation := ordered_finiteVariation w r χ γ k hL
      exact isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le w.L k _)
    exact referenceUV_symmetrizeCoefficient_finiteVariation S hS η β o
  have hPin (o : Slots f q) :
      (((treeLift w.L o (lift w r η β o).torus).map (referenceUV_reanchor j)).map T) =
        c • (treeLift w.L o (lift w r η' β' o).torus).map (referenceUV_reanchor j) := by
    rw [vmap_map _ hR hT, hComm, ← vmap_map _ hT hR]
    rw [hTree o _ (hFinite o), hTorus o, finiteWindowTreeLift_real_smul, VectorMeasure.map_smul]
  rw [finiteWindowLift_plane_eq_lift_wrapped w r hL η β j,
    finiteWindowLift_plane_eq_lift_wrapped w r hL η' β' j, VectorMeasure.map_smul]
  rw [smul_comm c, vmap_sum]
  congr 1
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun o _ => hPin o

/-- Coordinatewise transport can be checked on the actual ordered UV
coefficients. The pin change and the two finite permutation projections
preserve that identity. -/
theorem finiteWindowLift_torus_map_of_ordered {f q : ℕ}
    (w : Window) (r : ℕ) [Nonempty (Fin (r+q))] (hL : 1 ≤ w.L)
    (η η' : Fin q → Bool) (β β' : Fin f → Bool × Bool)
    (A : (ℝ × ℝ) → (ℝ × ℝ)) (hA : Measurable A) (c : ℝ)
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
  rw [hLift, hLift, VectorMeasure.map_smul, smul_comm c]
  congr 1
  simp only [vmap_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => hB p t

/-- Quarter-turn covariance of the signed projected torus family transfers
to the deterministic plane lift, with its original coefficient factor. -/
theorem finiteWindowLift_plane_map_quarterTurn_of_torus {f q : ℕ}
    (w : Window) (r : ℕ) (hL : 1 ≤ w.L) (η η' : Fin q → Bool)
    (β β' : Fin f → Bool × Bool) (c : ℝ)
    (hTorus : ∀ o, ((lift w r η β o).torus).map (fun x i => (-(x i).2,(x i).1)) =
      c • (lift w r η' β' o).torus) (j : Slots f q) :
    ((lift w r η β j).plane).map (fun x i => (-(x i).2,(x i).1)) =
      c • (lift w r η' β' j).plane := by
  let A : (ℝ × ℝ) →+ (ℝ × ℝ) :=
    { toFun := fun p => (-p.2,p.1)
      map_zero' := by simp
      map_add' := fun p s => Prod.ext (neg_add _ _) rfl }
  exact planeLift_map_of_torus_map w r hL η η' β β' A
    (measurable_snd.neg.prodMk measurable_fst) c
    (fun o μ h => @finiteWindowTreeLift_map_quarterTurn f q w.L o μ h) hTorus j

/-- Second-coordinate reflection covariance transfers from the signed
projected torus family to the deterministic plane lift. The target
chirality labelling may differ from the incoming labelling. -/
theorem finiteWindowLift_plane_map_secondReflection_of_torus {f q : ℕ}
    (w : Window) (r : ℕ) (hL : 1 ≤ w.L) (η η' : Fin q → Bool)
    (β β' : Fin f → Bool × Bool) (c : ℝ)
    (hTorus : ∀ o, ((lift w r η β o).torus).map (fun x i => ((x i).1,-(x i).2)) =
      c • (lift w r η' β' o).torus) (j : Slots f q) :
    ((lift w r η β j).plane).map (fun x i => ((x i).1,-(x i).2)) =
      c • (lift w r η' β' j).plane := by
  let A : (ℝ × ℝ) →+ (ℝ × ℝ) :=
    { toFun := fun p => (p.1,-p.2)
      map_zero' := by simp
      map_add' := fun p s => Prod.ext rfl (neg_add _ _) }
  exact planeLift_map_of_torus_map w r hL η η' β β' A
    (measurable_fst.prodMk measurable_snd.neg) c
    (fun o μ h => @finiteWindowTreeLift_map_secondReflection f q w.L o μ h) hTorus j

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
