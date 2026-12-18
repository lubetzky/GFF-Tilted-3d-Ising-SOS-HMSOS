-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorSymbolJets
public import TiltedIsing.Impl.Sector.FreeCentralSectorReferenceLower

import TiltedIsing.Impl.Sector.FreeCentralSectorReferenceNet
import TiltedIsing.Impl.Transfer.FreeWeightUniform
import Mathlib.Analysis.Matrix.Normed

/-! # Uniform angular bounds for the honeycomb and comparison symbols -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Matrix Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise

noncomputable section

/-- Squared modulus of the free symbol in its angular chart. -/
def freeSectorSquaredAngular (ρ : OpenDensitySimplex) (x : ℝ × ℝ) : ℝ :=
  Complex.normSq (freeSectorGridSymbol ρ (freeSectorMomentumPoint x))

/-- Reference symbol in the reflected angular coordinates of the free symbol. -/
def freeSectorReflectedAngular (σ : OpenDensitySimplex) (x : ℝ × ℝ) : ℝ :=
  freeSectorReferenceAngular (freeSectorNodeHessian σ) ![x.1, -x.2]

private theorem angularDistance_le_pi (p : ℝ × ℝ) (z : Circle × Circle) :
    freeSectorAngularDistance p z ≤ Real.pi := by
  exact norm_prod_le_iff.mpr
    ⟨Complex.abs_arg_le_pi _, Complex.abs_arg_le_pi _⟩

/-- The angular distance is attained by shifting the nodal lift within the
period class of the original node. -/
theorem freeSector_angularDistance_exists_nodeLift (p x : ℝ × ℝ) :
    ∃ y : ℝ × ℝ, freeSectorMomentumPoint y = freeSectorMomentumPoint p ∧
      ‖x - y‖ = freeSectorAngularDistance p (freeSectorMomentumPoint x) := by
  obtain ⟨k, hk, hd⟩ := freeSectorAngularDistance_exists_lift p (freeSectorMomentumPoint x)
  refine ⟨x + (-k + p), ?_, ?_⟩
  · simp [freeSectorMomentumPoint_add, freeSectorMomentumPoint_neg, hk, ← mul_assoc]
  · rwa [show x - (x + (-k + p)) = k - p by abel]

private def squaredSymbolFamily (s : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  Complex.normSq (1 + (s.1.1 : ℂ) * Complex.exp ((s.2.1 : ℂ) * Complex.I) +
    (s.1.2 : ℂ) * Complex.exp ((s.2.2 : ℂ) * Complex.I))

private theorem squaredSymbolFamily_smooth : ContDiff ℝ 3 squaredSymbolFamily := by
  unfold squaredSymbolFamily
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
    Complex.one_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  fun_prop

private theorem squaredSymbolFamily_periodic (w x y : ℝ × ℝ)
    (h : freeSectorMomentumPoint x = freeSectorMomentumPoint y) :
    squaredSymbolFamily (w, x) = squaredSymbolFamily (w, y) := by
  have h₁ := congrArg (fun z : Circle × Circle => (z.1 : ℂ)) h
  have h₂ := congrArg (fun z : Circle × Circle => (z.2 : ℂ)) h
  simp only [freeSectorMomentumPoint, Circle.coe_exp] at h₁ h₂
  simp [squaredSymbolFamily, h₁, h₂]

private theorem squaredAngular_eq (ρ : OpenDensitySimplex) (x : ℝ × ℝ) :
    freeSectorSquaredAngular ρ x = squaredSymbolFamily ((freeWeights ρ 1, freeWeights ρ 2), x) := by
  simp [freeSectorSquaredAngular, squaredSymbolFamily, freeSectorGridSymbol,
    freeSectorMomentumPoint, Circle.coe_exp]

private theorem reflectedAngular_eq (σ : OpenDensitySimplex) (x : ℝ × ℝ) :
    freeSectorReflectedAngular σ x =
      freeSectorReferenceSymbol (freeSectorNodeHessian σ)
        (((freeSectorMomentumPoint x).1 : ℂ), ((freeSectorMomentumPoint x).2⁻¹ : Circle)) := by
  simp only [freeSectorReflectedAngular, freeSectorReferenceAngular, freeSectorMomentumPoint,
    Matrix.cons_val_zero, Matrix.cons_val_one, ← Circle.exp_neg, Circle.coe_exp]

private def referenceSymbolFamily (s : Matrix (Fin 2) (Fin 2) ℝ × (ℝ × ℝ)) : ℝ :=
  freeSectorReferenceAngular s.1 ![s.2.1, -s.2.2]

private theorem referenceSymbolFamily_smooth : ContDiff ℝ 3 referenceSymbolFamily := by
  unfold referenceSymbolFamily
  simp only [freeSectorReferenceAngular, freeSectorReferenceSymbol,
    Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re, dotProduct, Matrix.mulVec,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h (i j : Fin 2) : ContDiff ℝ 3
      (fun p : Matrix (Fin 2) (Fin 2) ℝ × (ℝ × ℝ) => p.1 i j) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).contDiff.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 2 → ℝ) i).contDiff).comp contDiff_fst
  fun_prop

private theorem referenceSymbolFamily_periodic (M : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ × ℝ)
    (h : freeSectorMomentumPoint x = freeSectorMomentumPoint y) :
    referenceSymbolFamily (M, x) = referenceSymbolFamily (M, y) := by
  have he (k : ℝ × ℝ) : referenceSymbolFamily (M, k) =
      freeSectorReferenceSymbol M
        (((freeSectorMomentumPoint k).1 : ℂ), ((freeSectorMomentumPoint k).2⁻¹ : Circle)) := by
    simp only [referenceSymbolFamily, freeSectorReferenceAngular, freeSectorMomentumPoint,
      Matrix.cons_val_zero, Matrix.cons_val_one, ← Circle.exp_neg, Circle.coe_exp]
  rw [he x, he y, h]

/-- Uniform derivative and value bounds for the squared moving symbol. -/
theorem freeSector_squaredAngular_bounds (K : Set OpenDensitySimplex) (hK : IsCompact K) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ ρ ∈ K,
      let f := freeSectorSquaredAngular ρ
      let distToZero := fun x => freeSectorNodeDistance ρ (freeSectorMomentumPoint x)
      ContDiff ℝ 3 f ∧
      (∀ x, distToZero x ≤ Real.pi) ∧
      (∀ x, c * distToZero x ^ 2 ≤ f x) ∧
      (∀ x, ‖iteratedFDeriv ℝ 1 f x‖ ≤ C * distToZero x) ∧
      (∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C) ∧
      (∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ C) := by
  let w := fun ρ : OpenDensitySimplex => (freeWeights ρ 1, freeWeights ρ 2)
  have hw : Continuous w :=
    (Transfer.continuous_freeWeights 1).prodMk (Transfer.continuous_freeWeights 2)
  obtain ⟨b, hb, hlower⟩ := freeSectorGridSymbol_uniform_lower K hK
  obtain ⟨C, hC, hjet⟩ := freeSector_uniform_angularJet_bound (hK.image hw) squaredSymbolFamily_smooth
    (fun a _ => squaredSymbolFamily_periodic a)
  refine ⟨b ^ 2, C, sq_pos_of_pos hb, hC, fun ρ hρ => ?_⟩
  let f := freeSectorSquaredAngular ρ
  have hfe : f = fun x => squaredSymbolFamily (w ρ, x) := funext (squaredAngular_eq ρ)
  have hf : ContDiff ℝ 3 f := hfe ▸ squaredSymbolFamily_smooth.comp (contDiff_const.prodMk contDiff_id)
  have hbnd (j : ℕ) (hj : j ≤ 3) (x : ℝ × ℝ) : ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
    rw [hfe]
    exact hjet (w ρ) ⟨ρ, hρ, rfl⟩ x j hj
  refine ⟨hf, fun x => (min_le_left _ _).trans (angularDistance_le_pi _ _), ?_, ?_,
    hbnd 2 (by decide), hbnd 3 (by decide)⟩
  · intro x
    rw [freeSectorSquaredAngular, ← Complex.sq_norm, ← mul_pow]
    exact pow_le_pow_left₀ (by unfold freeSectorNodeDistance freeSectorAngularDistance; positivity)
      (hlower ρ hρ _) 2
  · intro x
    have hz (p : ℝ × ℝ) (hp : freeDispersion (freeWeights ρ) p = 0) :
        ‖iteratedFDeriv ℝ 1 f x‖ ≤ C * freeSectorAngularDistance p (freeSectorMomentumPoint x) := by
      obtain ⟨y, hy, hd⟩ := freeSector_angularDistance_exists_nodeLift p x
      have hy0 : f y = 0 := by
        simp [f, freeSectorSquaredAngular, hy, freeSectorGridSymbol_momentumPoint, hp]
      rw [← hd]
      exact freeSector_angular_firstJet_le_of_zero hf
        (fun y => Complex.normSq_nonneg _) hy0 (hbnd 2 (by decide)) x
    obtain ⟨hp, hn⟩ := Transfer.freeDispersion_prescribed_zeros ρ
    change _ ≤ C * min (freeSectorAngularDistance (freeFermiMomentum ρ) (freeSectorMomentumPoint x))
      (freeSectorAngularDistance (-freeFermiMomentum ρ) (freeSectorMomentumPoint x))
    rw [mul_min_of_nonneg _ _ hC]
    exact le_min (hz _ hp) (hz _ hn)

private theorem reflectedAngular_lower (σ : OpenDensitySimplex) {c : ℝ}
    (hlow : ∀ v : Fin 2 → ℝ, (∀ i, |v i| ≤ Real.pi) →
      c * ‖v‖ ^ 2 ≤ freeSectorReferenceAngular (freeSectorNodeHessian σ) v)
    (x : ℝ × ℝ) :
    c * freeSectorAngularDistance 0 (freeSectorMomentumPoint x) ^ 2 ≤
      freeSectorReflectedAngular σ x := by
  have hz : freeSectorMomentumPoint 0 = 1 := by simp [freeSectorMomentumPoint]
  let y := freeSectorPrincipalAngles (freeSectorMomentumPoint x)
  have hxy := (freeSectorMomentumPoint_principalAngles (freeSectorMomentumPoint x)).symm
  have he : freeSectorReflectedAngular σ x = freeSectorReflectedAngular σ y := by
    rw [reflectedAngular_eq, reflectedAngular_eq, ← hxy]
  let v : Fin 2 → ℝ := ![y.1, -y.2]
  have hn : ‖v‖ = ‖y‖ := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2
      intro i
      fin_cases i
      · exact norm_fst_le y
      · simpa [v] using norm_snd_le y
    · apply norm_prod_le_iff.mpr
      exact ⟨by simpa [v] using norm_le_pi_norm v 0, by simpa [v] using norm_le_pi_norm v 1⟩
  have hπ : ∀ i, |v i| ≤ Real.pi := by
    intro i
    fin_cases i <;> simp [v, y, freeSectorPrincipalAngles, Complex.abs_arg_le_pi]
  rw [freeSectorAngularDistance, hz, div_one, he]
  change c * ‖y‖ ^ 2 ≤ _
  rw [← hn]
  exact hlow v hπ

/-- Uniform derivative and value bounds for the one-node reference family. -/
theorem freeSector_reflectedAngular_bounds (K : Set OpenDensitySimplex) (hK : IsCompact K) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ σ ∈ K,
      let f := freeSectorReflectedAngular σ
      let distToZero := fun x => freeSectorAngularDistance 0 (freeSectorMomentumPoint x)
      ContDiff ℝ 3 f ∧
      (∀ x, distToZero x ≤ Real.pi) ∧
      (∀ x, c * distToZero x ^ 2 ≤ f x) ∧
      (∀ x, ‖iteratedFDeriv ℝ 1 f x‖ ≤ C * distToZero x) ∧
      (∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C) ∧
      (∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ C) := by
  obtain ⟨c, hc, hlow⟩ := freeSector_referenceAngular_uniform_lower K hK
  have hHess : IsCompact (freeSectorNodeHessian '' K) :=
    hK.image freeSectorNodeHessian_continuous
  obtain ⟨C, hC, hjet⟩ := freeSector_uniform_angularJet_bound
    (F := referenceSymbolFamily) hHess referenceSymbolFamily_smooth
    (fun M _ => referenceSymbolFamily_periodic M)
  refine ⟨c, C, hc, hC, fun σ hσ => ?_⟩
  let f := freeSectorReflectedAngular σ
  have hz : freeSectorMomentumPoint 0 = 1 := by simp [freeSectorMomentumPoint]
  have hfe : f = fun x => referenceSymbolFamily (freeSectorNodeHessian σ, x) := rfl
  have hf : ContDiff ℝ 3 f := by
    rw [hfe]
    exact referenceSymbolFamily_smooth.comp (contDiff_const.prodMk contDiff_id)
  have hbnd (j : ℕ) (hj : j ≤ 3) (x : ℝ × ℝ) : ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
    rw [hfe]
    exact hjet (freeSectorNodeHessian σ) (Set.mem_image_of_mem _ hσ) x j hj
  refine ⟨hf, fun x => angularDistance_le_pi _ _, ?_, ?_, hbnd 2 (by decide), hbnd 3 (by decide)⟩
  · exact reflectedAngular_lower σ (hlow σ hσ)
  · intro x
    obtain ⟨y, hy, hd⟩ := freeSector_angularDistance_exists_nodeLift 0 x
    have hp := freeSectorNodeHessian_posDef σ
    have hy0 : f y = 0 := by
      change freeSectorReflectedAngular σ y = 0
      rw [reflectedAngular_eq, hy, hz]
      simpa only [Prod.fst_one, Prod.snd_one, inv_one, Circle.coe_one] using
        (freeSectorReferenceSymbol_eq_zero_iff hp (1, 1) (by simp) (by simp)).2 rfl
    have hnonneg (y : ℝ × ℝ) : 0 ≤ f y := by
      change 0 ≤ freeSectorReflectedAngular σ y
      rw [reflectedAngular_eq]
      exact freeSectorReferenceSymbol_nonneg hp _
    change ‖iteratedFDeriv ℝ 1 f x‖ ≤ C * freeSectorAngularDistance 0 (freeSectorMomentumPoint x)
    rw [← hd]
    exact freeSector_angular_firstJet_le_of_zero hf hnonneg hy0 (hbnd 2 (by decide)) x

end

end TiltedIsing.Impl.RG

end
