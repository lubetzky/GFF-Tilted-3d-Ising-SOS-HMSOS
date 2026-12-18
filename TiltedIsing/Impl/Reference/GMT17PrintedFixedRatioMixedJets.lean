-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredCovarianceJetNorm
import TiltedIsing.Impl.RG.InfraredCovarianceMulti
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic

/-! # Mixed jet bounds under a physical linear change of coordinates -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open TiltedIsing.Impl.RG
open scoped ContDiff

private theorem shellPartialY_shellPartialX_of_smooth {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    shellPartialY (shellPartialX f) = shellPartialX (shellPartialY f) := by
  funext q
  have hd : DifferentiableAt ℝ (fderiv ℝ f) q :=
    (contDiff_infty_iff_fderiv.mp hf).2.differentiable (by simp) q
  have hder (v : ℝ × ℝ) : fderiv ℝ (fun q => fderiv ℝ f q v) q =
      (ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ f) q) :=
    ((ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp q hd.hasFDerivAt).fderiv
  change fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) q (0, 1) =
    fderiv ℝ (fun q => fderiv ℝ f q (0, 1)) q (1, 0)
  rw [hder, hder, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) (0, 1) (1, 0)

private theorem shellPartialY_shellMultiPartial_of_smooth {f : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (a b : ℕ) :
    shellPartialY (shellMultiPartial f (a, b)) = shellMultiPartial f (a, b + 1) := by
  unfold shellMultiPartial
  induction a with
  | zero => rfl
  | succ a ih =>
    simp only [shellPartialXIterate]
    rw [shellPartialY_shellPartialX_of_smooth
      (shellPartialXIterate_contDiff a (shellPartialYIterate_contDiff b hf)), ih]

private def momentumAxis (i : Fin 2) : ℝ × ℝ := if i = 0 then (1, 0) else (0, 1)

private theorem infraredWordJet_axisWord {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (word : Fin n → Fin 2) :
    ∃ a b : ℕ, a + b = n ∧ infraredWordJet n (momentumAxis ∘ word) f = shellMultiPartial f (a, b) := by
  induction n with
  | zero => exact ⟨0, 0, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨a, b, hab, h⟩ := ih (Fin.tail word)
    have hTail : Fin.tail (momentumAxis ∘ word) = momentumAxis ∘ Fin.tail word := rfl
    have hx : infraredWordJet (n + 1) (momentumAxis ∘ word) f =
        fun q => fderiv ℝ (shellMultiPartial f (a, b)) q (momentumAxis (word 0)) := by
      simp only [infraredWordJet, hTail, h, Function.comp_apply]
    by_cases h0 : word 0 = 0
    · refine ⟨a + 1, b, by omega, ?_⟩
      rw [hx, h0]
      rfl
    · refine ⟨a, b + 1, by omega, ?_⟩
      rw [hx]
      simp only [momentumAxis, ite_eq_right h0]
      exact shellPartialY_shellMultiPartial_of_smooth hf a b

/-- A global mixed Gevrey estimate bounds the full Fréchet derivative
with `2B` in place of `B`. Smooth commutation of the two axes suffices.
Each direction is expanded in the two coordinate vectors. -/
theorem printedMixedJets_iteratedFDeriv_le {f : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hjet : ∀ (q : ℝ × ℝ) (a b : ℕ), ‖shellMultiPartial f (a, b) q‖ ≤
      A * B ^ (a + b) * (Nat.factorial (a + b) : ℝ)^2) (q : ℝ × ℝ) (n : ℕ) :
    ‖iteratedFDeriv ℝ n f q‖ ≤ A * (2 * B)^n * (Nat.factorial n : ℝ)^2 := by
  classical
  let F := iteratedFDeriv ℝ n f q
  let coord (v : ℝ × ℝ) (i : Fin 2) := if i = 0 then v.1 else v.2
  let C := A * B^n * (Nat.factorial n : ℝ)^2
  have hC : 0 ≤ C := by unfold C; positivity
  have hword (u : Fin n → Fin 2) : ‖F (momentumAxis ∘ u)‖ ≤ C := by
    obtain ⟨a, b, hab, H⟩ := infraredWordJet_axisWord hf n u
    rw [show F (momentumAxis ∘ u) = shellMultiPartial f (a, b) q from
      (infraredWordJet_eq_iteratedFDeriv isOpen_univ hf.contDiffOn n _ q (Set.mem_univ _)).symm.trans
        (congrFun H q)]
    simpa only [hab] using hjet q a b
  apply F.opNorm_le_bound (by positivity)
  intro v
  have hv (i : Fin n) : v i = ∑ j : Fin 2, coord (v i) j • momentumAxis j := by
    rw [Fin.sum_univ_two]
    apply Prod.ext <;> simp [coord, momentumAxis, Prod.smul_def]
  have hc (v : ℝ × ℝ) (i : Fin 2) : ‖coord v i‖ ≤ ‖v‖ := by
    fin_cases i <;> simp [coord, Prod.norm_def]
  have he : F v = ∑ u : Fin n → Fin 2, (∏ i, coord (v i) (u i)) • F (momentumAxis ∘ u) := by
    conv_lhs => rw [funext hv]
    rw [F.map_sum]
    exact Finset.sum_congr rfl fun u _ => F.map_smul_univ _ _
  rw [he]
  calc
    _ ≤ ∑ u : Fin n → Fin 2, ‖(∏ i, coord (v i) (u i)) • F (momentumAxis ∘ u)‖ := norm_sum_le _ _
    _ ≤ ∑ _u : Fin n → Fin 2, (∏ i, ‖v i‖) * C := by
      apply Finset.sum_le_sum
      intro u _
      rw [norm_smul, norm_prod]
      exact mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hc _ (u i)))
        (hword u) (norm_nonneg _) (by positivity)
    _ = (A * (2 * B)^n * (Nat.factorial n : ℝ)^2) * ∏ i, ‖v i‖ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat, C, mul_pow]
      ring

end TiltedIsing.Impl.Reference.GMT17Printed
