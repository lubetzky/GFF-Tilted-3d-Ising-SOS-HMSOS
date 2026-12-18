-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernel
public import TiltedIsing.Impl.RG.JetKernelNorm
import Mathlib.Tactic

/-!
# Deletion of the null quadratic sectors

§5.4.1 [`sec:infrared-scales`].
The deletion acts on full jet kernels and preserves their character and
antisymmetry. It is the identity on reduced kernels. Emptiness of the
physical cross-flavor momentum carrier is reused from the physical
Fermi decomposition; the algebraic deletion alone is not a proof of
nullness of the low-function form.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The quadratic sectors removed by N. The all-pairs formulation makes
permutation invariance explicit and works at every dependent degree. -/
@[expose] def jetCrossQuadratic {n : ℕ} (a : Fin n → JetLeg) : Prop :=
  n = 2 ∧ ¬ ∀ i j, infraredLabelFlavor (a i).1 = infraredLabelFlavor (a j).1

/-- Deletion selects a permutation invariant set of sectors. -/
theorem jetCrossQuadratic_comp {n : ℕ} (a : Fin n → JetLeg)
    (π : Equiv.Perm (Fin n)) : jetCrossQuadratic (a ∘ π) ↔ jetCrossQuadratic a := by
  unfold jetCrossQuadratic
  have he : (∀ i j, infraredLabelFlavor ((a ∘ π) i).1 =
      infraredLabelFlavor ((a ∘ π) j).1) ↔
      ∀ i j, infraredLabelFlavor (a i).1 = infraredLabelFlavor (a j).1 := by
    constructor
    · intro h i j
      simpa only [Function.comp_apply, π.apply_symm_apply] using h (π.symm i) (π.symm j)
    · intro h i j
      exact h _ _
  rw [he]

/-- On a quadratic word N deletes exactly the unequal-flavor case. -/
theorem jetCrossQuadratic_two (a : Fin 2 → JetLeg) :
    jetCrossQuadratic a ↔
      infraredLabelFlavor (a 0).1 ≠ infraredLabelFlavor (a 1).1 := by
  simp only [jetCrossQuadratic, true_and]
  constructor
  · intro h he
    apply h
    intro i j
    fin_cases i <;> fin_cases j <;> simp_all
  · intro h he
    exact h (he 0 1)

/-- N deletes cross-flavor quadratics without projecting any leg. -/
@[expose] noncomputable def JetKernel.reduce {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) : JetKernel p where
  value n a x := if jetCrossQuadratic a then 0 else K.value n a x
  antisymmetric n a x π := by
    simp only [jetCrossQuadratic_comp]
    split_ifs <;> simp only [mul_zero, K.antisymmetric]
  support n a h x := by
    split_ifs <;> simp only [K.support n a h x]
  translate n a x z := by
    split_ifs <;> simp only [zero_mul, K.translate]

/-- Every output of N is reduced, as a kernel identity. -/
theorem JetKernel.reduce_isReduced {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) :
    K.reduce.IsReduced := by
  intro a h x
  simp only [reduce, if_pos ((jetCrossQuadratic_two a).mpr h)]

/-- N leaves every reduced full kernel unchanged. -/
theorem JetKernel.reduce_eq_of_isReduced {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (hK : K.IsReduced) : K.reduce = K := by
  cases K with
  | mk value antisymmetric support translate =>
    unfold reduce
    congr 1
    funext n a x
    change (if jetCrossQuadratic a then 0 else value n a x) = value n a x
    split_ifs with h
    · obtain ⟨rfl, h⟩ := h
      exact (hK a ((jetCrossQuadratic_two a).mp ⟨rfl, h⟩) x).symm
    · rfl

/-- Idempotence is an exact statement before norms. -/
theorem JetKernel.reduce_idempotent {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) :
    K.reduce.reduce = K.reduce :=
  K.reduce.reduce_eq_of_isReduced K.reduce_isReduced

/-- In particular N is the identity on the irrelevant space. -/
theorem JetKernel.IsIrrelevant.reduce_eq {p : Fin 2 → ℝ × ℝ}
    {K : JetKernel p} (hK : K.IsIrrelevant) : K.reduce = K :=
  K.reduce_eq_of_isReduced hK.1

/-- Deleting sectors cannot increase an individual pinned norm. -/
theorem JetKernel.reduce_sectorNorm_le {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ s : ℝ) (n : ℕ) (a : Fin (n + 1) → JetLeg) :
    K.reduce.sectorNorm κ s n a ≤ K.sectorNorm κ s n a := by
  rw [K.reduce.sectorNorm_eq_at κ s n a 0, K.sectorNorm_eq_at κ s n a 0]
  by_cases h : jetCrossQuadratic a
  · simp only [reduce, if_pos h, norm_zero, zero_mul, ENNReal.ofReal_zero,
      tsum_zero, zero_le]
  · simp only [reduce, if_neg h, le_refl]

/-- N costs no constant in the dimensionless scale norm. -/
theorem JetKernel.reduce_normAt_le {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ ρ s : ℝ) : K.reduce.normAt κ ρ s ≤ K.normAt κ ρ s := by
  apply ENNReal.tsum_le_tsum
  intro n
  refine mul_le_mul le_rfl ?_ bot_le bot_le
  unfold degreeNorm
  refine mul_le_mul le_rfl ?_ bot_le bot_le
  exact ENNReal.tsum_le_tsum (fun a => K.reduce_sectorNorm_le κ s (n + 1) a)

/-- The momentum-carrier clause, now with arbitrary derivative
labels. The Fermi decomposition and separation are data of W; no
flavor-conservation premise is imposed on its kernel. -/
theorem jetCrossQuadratic_carrier_isEmpty (W : RenormalizedQuasiparticleInteraction)
    (a : Fin 2 → JetLeg) (hb : InfraredBalancedLabels (fun i => (a i).1))
    (hc : jetCrossQuadratic a) :
    IsEmpty (RenormalizedPhysicalMomenta W (fun i => (a i).1)) :=
  W.crossFlavor_isEmpty _ hb ((jetCrossQuadratic_two a).mp hc)

end TiltedIsing.Impl.RG
