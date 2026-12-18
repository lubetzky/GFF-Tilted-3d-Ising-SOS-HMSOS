-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSectionLift
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionWeightedMass
import Mathlib.Tactic

/-! # Weighted spatial mass of the finite-section lifts

The section lift is a finite reindexing of the plane wave, with unit-modulus phases. Its weighted
row mass therefore costs the number of jet labels at each site, and its weighted column mass costs
no such factor. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer

/-- The finite-section lift has no pointwise norm loss: only the matching zero-jet slot survives. -/
theorem uvSectionLiftWeights_norm_le {d m : ℕ} {V : Finset Pt}
    (ix : Fin m ≃ JetLeg × V) (p : Fin 2 → ℝ × ℝ) (c : Fin 2)
    (A : Fin d → V → ℂ) (i : Fin d) (j : Fin m) :
    ‖vacuumPlanarSpatial_sectionLiftWeights V ix p c A i j‖ ≤ ‖A i (ix j).2‖ := by
  let x := (ix j).2
  let f := (vacuumPlanarSpatial_flavorColor.symm (ix j).1.1).1
  let t (g : Fin 2) (y : V) :=
    let l := vacuumPlanarSpatial_flavorColor (g,c)
    if j = ix.symm ((l, JetMultiIndex.zero), y) then
      A i y * vacuumPlanarSpatial_jetPhase p l y.val else 0
  have hslot {g : Fin 2} {y : V} (h : j = ix.symm ((vacuumPlanarSpatial_flavorColor (g,c),
      JetMultiIndex.zero), y)) : y = x ∧ g = f := by
    have he := (ix.eq_symm_apply).1 h
    refine ⟨(congrArg Prod.snd he).symm, ?_⟩
    have hl := congrArg (fun z : JetLeg × V => z.1.1) he.symm
    simpa only [Equiv.symm_apply_apply, f] using
      congrArg (fun l : Fin 4 => (vacuumPlanarSpatial_flavorColor.symm l).1) hl
  change ‖∑ g : Fin 2, ∑ y : V, t g y‖ ≤ _
  rw [Finset.sum_eq_single f, Finset.sum_eq_single x]
  · by_cases h : j = ix.symm ((vacuumPlanarSpatial_flavorColor (f,c), JetMultiIndex.zero), x)
    · rw [show t f x = A i x * vacuumPlanarSpatial_jetPhase p
          (vacuumPlanarSpatial_flavorColor (f,c)) x.val from ite_eq_left h, norm_mul]
      unfold vacuumPlanarSpatial_jetPhase
      rw [Complex.norm_exp_I_mul_ofReal, mul_one]
    · rw [show t f x = 0 from ite_eq_right h, norm_zero]
      exact norm_nonneg _
  · intro y _ hy
    exact ite_eq_right (fun h => hy (hslot h).1)
  · simp
  · intro g _ hg
    exact Finset.sum_eq_zero fun y _ => ite_eq_right (fun h => hg (hslot h).2)
  · simp

/-- Weighted row and column masses of the actual section lifts are bounded by one plane-kernel
weighted mass. Rows count the four jet labels above each position; columns use injectivity of the
source positions. -/
theorem uvSectionLiftWeights_weightedMass_le_of_kernel
    {d m : ℕ} {V : Finset Pt} (ix : Fin m ≃ JetLeg × V)
    (p : Fin 2 → ℝ × ℝ) (c : Fin 2) (s : Fin d → Pt) (hs : Function.Injective s)
    (A : Fin d → V → ℂ) (g : Pt → ℂ)
    (hA : ∀ i x, ‖A i x‖ ≤ ‖g (s i - x.val)‖)
    {κ σ M : ℝ}
    (hg : Summable fun z : Pt => jetKernelOneStepLineWeight κ σ z * ‖g z‖)
    (hM : (∑' z : Pt, jetKernelOneStepLineWeight κ σ z * ‖g z‖) ≤ M) :
    let L := vacuumPlanarSpatial_sectionLiftWeights V ix p c A
    (∀ i, (∑ j, jetKernelOneStepLineWeight κ σ (s i - (ix j).2.val) * ‖L i j‖) ≤
      Fintype.card JetLeg * M) ∧
    (∀ j, (∑ i, jetKernelOneStepLineWeight κ σ (s i - (ix j).2.val) * ‖L i j‖) ≤ M) := by
  intro L
  let mass (z : Pt) := jetKernelOneStepLineWeight κ σ z * ‖g z‖
  have hmass0 (z : Pt) : 0 ≤ mass z :=
    mul_nonneg (jetKernelOneStepLineWeight_nonneg κ σ z) (norm_nonneg _)
  have hentry (i : Fin d) (j : Fin m) :
      jetKernelOneStepLineWeight κ σ (s i - (ix j).2.val) * ‖L i j‖ ≤
        mass (s i - (ix j).2.val) := by
    dsimp [mass, L]
    exact mul_le_mul_of_nonneg_left
      ((uvSectionLiftWeights_norm_le ix p c A i j).trans (hA i (ix j).2))
      (jetKernelOneStepLineWeight_nonneg κ σ _)
  constructor
  · intro i
    refine (Finset.sum_le_sum fun j _ => hentry i j).trans ?_
    rw [← ix.symm.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have h := tsum_comp_le_tsum_of_inj hg hmass0 (i := fun x : V => s i - x.val)
      (fun _ _ heq => Subtype.ext (sub_right_inj.mp heq))
    simpa only [tsum_fintype, Function.comp_apply, mass] using h.trans hM
  · intro j
    refine (Finset.sum_le_sum fun i _ => hentry i j).trans ?_
    have h := tsum_comp_le_tsum_of_inj hg hmass0 (i := fun i => s i - (ix j).2.val)
      (fun _ _ heq => hs (sub_left_inj.mp heq))
    simpa only [tsum_fintype, Function.comp_apply, mass] using h.trans hM

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
