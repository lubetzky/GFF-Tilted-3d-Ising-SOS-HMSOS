-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfacePrimitiveThinRooted
import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionThinEnumeration
import Mathlib.Tactic

/-! # The rooted thin-group tail for the actual primitive histories -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter Topology MeasureTheory TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical ENNReal TiltedIsing.Impl.Interface.InterfaceDiscreteMeasurable

variable {C₀ : ℕ}

/-- The thin field of the primitive tail inputs follows from deletion,
the positive budget, and a connected pattern count on the torus. The bound holds conditionally on each reference. -/
theorem interfacePrimitiveThinMass_le (U : InterfacePerturbation C₀) :
    ∀ᶠ β : ℝ in atTop,
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ),
        interfaceCompleteHistoryMeasure U β hn M (interfacePrimitiveThinEvent U β M x s) ≤
          ENNReal.ofReal (2 * Real.exp (-(1 / 64 : ℝ) * β ^ (2 / 5 : ℝ) * s)) := by
  have hA : ∀ᶠ β : ℝ in atTop,
      2 * max (Real.log 81) (Real.log 2) ≤ β ^ (2 / 5 : ℝ) / 32 := by
    apply ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).atTop_div_const
      (by norm_num : (0 : ℝ) < 32)).eventually_ge_atTop
  filter_upwards [interfacePrimitiveThinAtPattern_le U, hA] with β hpattern hAβ
  intro n Θ₁ Θ₂ hn M x s
  let μ := interfaceCompleteHistoryMeasure U β hn M
  let enl := interfaceWitnessEnlargement U β M
  let ref := interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M)
  let T := ref.powerset.filter fun P =>
    s ≤ P.card ∧ x ∈ interfaceFaceFootprint P ∧
      ((honeycombTorus n Θ₁ Θ₂).induce (interfaceFaceFootprint P : Set _)).Connected
  have hT (P : Finset (InterfaceFaceOf n Θ₁ Θ₂)) (hP : P ∈ T) :
      (P : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 ∧
        s ≤ P.card ∧ x ∈ interfaceFaceFootprint P ∧
        ((honeycombTorus n Θ₁ Θ₂).induce (interfaceFaceFootprint P : Set _)).Connected := by
    obtain ⟨hr, hs, hx, hc⟩ := Finset.mem_filter.mp hP
    refine ⟨?_, hs, hx, hc⟩
    rw [← interfacePositiveBudgetReferencePatch_coe]
    exact Finset.mem_powerset.mp hr
  have hEnl : InterfaceEnlargementProps (φ := interfaceReferenceSurface M)
      (hφ := sosPhysicalImageReference_monotone M) enl :=
    ⟨interfaceWitnessEnlargement_cover U β M, interfaceWitnessEnlargement_subset_reference U β M,
      interfaceWitnessEnlargement_connected U β M⟩
  have hcover : interfacePrimitiveThinEvent U β M x s ⊆
      ⋃ P ∈ (T : Set _), interfacePrimitiveThinAtPattern U β M P := by
    rintro X ⟨G, hG, ht, hx, hs⟩
    let P := mixedFamilyPattern enl G
    have hP : P ⊆ ref := by
      intro q hq
      rw [← Finset.mem_coe, interfacePositiveBudgetReferencePatch_coe]
      exact interfaceGroupPattern_mem_reference hEnl G hq
    have hc := interfaceGroup_footprint_connected hEnl _ hG
    have hmem : P ∈ T :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hP, hs, hx, hc⟩
    exact Set.mem_iUnion.mpr ⟨P, Set.mem_iUnion.mpr ⟨hmem, ⟨G, hG, rfl, ht⟩⟩⟩
  let A := β ^ (2 / 5 : ℝ) / 32
  let q := Real.exp (-A)
  let r := 81 * q
  let mass := fun P : Finset (InterfaceFaceOf n Θ₁ Θ₂) => Real.exp (-A * P.card)
  have hq : 0 ≤ q := Real.exp_nonneg _
  have hr : 0 ≤ r := mul_nonneg (by norm_num) hq
  have hre : r ≤ Real.exp (-(A / 2)) := by
    dsimp [r, q]
    conv_lhs => lhs; rw [← Real.exp_log (by norm_num : (0 : ℝ) < 81)]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    change 2 * max (Real.log 81) (Real.log 2) ≤ A at hAβ
    linarith [le_max_left (Real.log 81) (Real.log 2)]
  have hhalf : r ≤ 1 / 2 := by
    refine hre.trans ?_
    calc
      _ ≤ Real.exp (-Real.log 2) := by
        apply Real.exp_le_exp.mpr
        change 2 * max (Real.log 81) (Real.log 2) ≤ A at hAβ
        linarith [le_max_right (Real.log 81) (Real.log 2)]
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hcount (m : ℕ) :
      (((T.filter (fun p => mass p ≠ 0)).filter (fun p => p.card = m)).card : ℝ) ≤
        (81 : ℝ) ^ m := by
    exact_mod_cast interfacePrimitiveRootedPatterns_card_le M x m _ (fun P hP => by
      obtain ⟨hm, hsize⟩ := Finset.mem_filter.mp hP
      obtain ⟨hP', _, hx, hc⟩ := hT P (Finset.mem_filter.mp hm).1
      exact ⟨hP', hsize, hx, hc⟩)
  have hsum : ∑ P ∈ T, mass P ≤ r ^ s / (1 - r) :=
    TiltedIsing.Impl.RG.markedSize_sum_le_of_fiberBounds T Finset.card mass s 81 q
      (by norm_num) hq (show r < 1 by linarith) (fun P hP _ => (hT P hP).2.1)
      (fun P _ => le_of_eq (by dsimp [mass, q]; rw [← Real.exp_nat_mul]; ring_nf)) hcount
  have hend : r ^ s / (1 - r) ≤ 2 * Real.exp (-(A / 2) * s) := by
    apply (div_le_iff₀ (by linarith)).mpr
    calc
      r ^ s ≤ Real.exp (-(A / 2)) ^ s := pow_le_pow_left₀ hr hre _
      _ = Real.exp (-(A / 2) * s) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-(A / 2) * s) * (2 * (1 - r)) := by
        exact (mul_one _).symm.trans_le
          (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _))
      _ = _ := by ring
  calc
    _ ≤ ∑ P ∈ T, μ (interfacePrimitiveThinAtPattern U β M P) :=
      (measure_mono hcover).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ P ∈ T, ENNReal.ofReal (mass P) :=
      Finset.sum_le_sum fun P hP => by
        have he : -(1 / 32 : ℝ) * β ^ (2 / 5 : ℝ) * P.card = -A * P.card := by
          dsimp [A]
          ring
        simpa only [mass, he] using hpattern hn M P (hT P hP).1
    _ = ENNReal.ofReal (∑ P ∈ T, mass P) :=
      (ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.exp_nonneg _)).symm
    _ ≤ _ := by
      have he : -(A / 2) * s = -(1 / 64 : ℝ) * β ^ (2 / 5 : ℝ) * s := by
        dsimp [A]
        ring
      exact ENNReal.ofReal_le_ofReal (hsum.trans (he ▸ hend))

end TiltedIsing.Impl.Transfer
end
