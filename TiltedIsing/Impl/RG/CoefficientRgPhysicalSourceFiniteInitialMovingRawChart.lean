-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingRawMass
public import TiltedIsing.Impl.RG.CoefficientRgSourceFirstStepTie
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialAreaWeight

/-! # The initial defect as an element of the running weighted ℓ¹ space -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge
open scoped ENNReal

/-- The centered, weighted zero-jet lift of a physical first-step
support coefficient. Only the original one-source remainder weight
is used (Lemma 5.30 [`lem:source-endpoints-localization`]). -/
@[expose] noncomputable def torusFirstTrees_sourceRootedRawCoordinate
    [LinearOrder FieldOccurrence]
    (E : TorusFirstTreesPlanarSourceEdge) (K : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ)
    (κ ρ s : ℝ) (i : SourceRGRawSourceIndex) : ℂ :=
  (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
    coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel K p) (2*i.1+2) i.2.1
      (fun j => i.2.2 j + (-(firstTreePlanarOccurrence E.val.1).2))

/-- Adding jet coordinates preserves the absolute mass of the initial
zero-jet kernel. The nonzero jet coordinates contribute zero
(§5.5.1 [`sec:bulk-sources`]). -/
theorem torusFirstTrees_sourceRootedRawCoordinate_mass_eq
    [LinearOrder FieldOccurrence]
    (E : TorusFirstTreesPlanarSourceEdge) (K : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ)
    {κ ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : 0 ≤ s) :
    (∑' i : SourceRGRawSourceIndex,
      ENNReal.ofReal ‖torusFirstTrees_sourceRootedRawCoordinate E K p κ ρ s i‖) =
        torusFirstTrees_sourceRootedRawMass E K p κ ρ s := by
  let valid (i : SourceRGRawSourceIndex) := ∀ j, (i.2.1 j).2 = JetMultiIndex.zero
  let W := torusFirstTrees_sourceRootedRawCoordinate E K p κ ρ s
  let charge (i : SourceRGRawSourceIndex) := ENNReal.ofReal ‖W i‖
  have hzero (i : SourceRGRawSourceIndex) (hi : ¬valid i) : charge i = 0 := by
    have h : ¬ (2 ≤ 2*i.1+2 ∧ ∀ j, (i.2.1 j).2 = JetMultiIndex.zero) :=
      fun H => hi H.2
    simp only [charge, W, torusFirstTrees_sourceRootedRawCoordinate, coefficientRgZeroJetRaw,
      ite_eq_right h, mul_zero, norm_zero, ENNReal.ofReal_zero]
  let I := Σ k : ℕ, (Fin (2*k+2) → Fin 4) × (Fin (2*k+2) → ℤ × ℤ)
  let map (z : I) : SourceRGRawSourceIndex := ⟨z.1, (fun j => (z.2.1 j, JetMultiIndex.zero)), z.2.2⟩
  let e : I ≃ {i : SourceRGRawSourceIndex // valid i} :=
    { toFun := fun z => ⟨map z, fun _ => rfl⟩
      invFun := fun i => ⟨i.val.1, (fun j => (i.val.2.1 j).1), i.val.2.2⟩
      left_inv := by rintro ⟨k, a, x⟩; rfl
      right_inv := by
        rintro ⟨⟨k, a, x⟩, ha⟩
        apply Subtype.ext
        change (⟨k, (fun j => ((a j).1, JetMultiIndex.zero)), x⟩ : SourceRGRawSourceIndex) = ⟨k,a,x⟩
        have he : (fun j => ((a j).1, JetMultiIndex.zero)) = a :=
          funext fun j => Prod.ext rfl (ha j).symm
        rw [he] }
  calc
    _ = ∑' i : SourceRGRawSourceIndex, (Set.ofPred valid).indicator charge i := by
      apply tsum_congr
      intro i
      change charge i = (Set.ofPred valid).indicator charge i
      by_cases hi : valid i
      · rw [Set.indicator_of_mem (show i ∈ Set.ofPred valid from hi)]
      · rw [Set.indicator_of_notMem (show i ∉ Set.ofPred valid from hi), hzero i hi]
    _ = ∑' i : {i : SourceRGRawSourceIndex // valid i}, charge i.val :=
      (tsum_subtype (Set.ofPred valid) charge).symm
    _ = ∑' z : I, charge (map z) :=
      (e.tsum_eq (fun i => charge i.val)).symm
    _ = _ := by
      unfold torusFirstTrees_sourceRootedRawMass
      rw [ENNReal.tsum_sigma']
      simp only [ENNReal.tsum_prod']
      refine tsum_congr fun k => tsum_congr fun α => ?_
      conv_rhs => rw [← (Equiv.neg (Fin (2*k+2) → ℤ × ℤ)).tsum_eq]
      refine tsum_congr fun x => ?_
      have hw : 0 ≤ sourceRGRawAnchoredRemainderWeight 0 κ ρ s (map ⟨k, α, x⟩) := by
        unfold sourceRGRawAnchoredRemainderWeight sourceRGRawRemainderWeight
          sourceRGRawSourceWeight jetPositionWeight
        apply mul_nonneg _ (Real.exp_pos _).le
        apply mul_nonneg (by positivity)
        split_ifs <;> positivity
      have h : 2 ≤ 2*k+2 := by omega
      simp only [charge, W, map, torusFirstTrees_sourceRootedRawCoordinate, coefficientRgZeroJetRaw,
        h, true_and, forall_const, ite_true, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw, Equiv.neg_apply]
      congr 1
      have hweight : sourceRGRawAnchoredRemainderWeight 0 κ ρ s (map ⟨k, α, -x⟩) =
          sourceRGRawAnchoredRemainderWeight 0 κ ρ s (map ⟨k, α, x⟩) := by
        have hcons : Fin.cons (0 : ℤ × ℤ) (-x) = fun j => -((Fin.cons (α := fun _ => ℤ × ℤ) 0 x) j) := by
          funext j
          refine Fin.cases ?_ (fun l => ?_) j <;> simp
        unfold sourceRGRawAnchoredRemainderWeight sourceRGRawRemainderWeight sourceRGRawSourceWeight
        simp only [map, Pi.neg_apply, hcons, jetPositionWeight_reflect]
        have hnorm (z : ℤ × ℤ) :
            ‖rgIntegerDisplacement (-z)‖ = ‖rgIntegerDisplacement z‖ := by
          rw [show rgIntegerDisplacement (-z) = -rgIntegerDisplacement z by simp [rgIntegerDisplacement],
            norm_neg]
        rw [show jetPositionWeight 0 s (-x) = jetPositionWeight 0 s x from jetPositionWeight_reflect 0 s x]
        simp only [hnorm]
      have hphase : ‖coefficientRgTorusFirstStepOrderedBulkKernel K p (2*k+2) α
            (fun j => x j + (-(firstTreePlanarOccurrence E.val.1).2))‖ =
          ‖initialEndpoint_fermiKernel K p (2*k+2) α
            (fun j => (-x) j + (firstTreePlanarOccurrence E.val.1).2)‖ := by
        simp only [coefficientRgTorusFirstStepOrderedBulkKernel, initialEndpoint_fermiKernel,
          norm_mul, infraredFermiPhase_norm, mul_one, Pi.neg_apply, neg_add_rev, neg_neg, add_comm]
      rw [hweight, hphase]

/-- A finite support-rooted mass gives a genuine element of the fixed
one-source sequence space and the exact mass of its norm
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem torusFirstTrees_sourceRootedRawCoordinate_memLp_of_mass
    [LinearOrder FieldOccurrence]
    (E : TorusFirstTreesPlanarSourceEdge) (K : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ)
    {κ ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : 0 ≤ s)
    (hK : torusFirstTrees_sourceRootedRawMass E K p κ ρ s ≠ ⊤) :
    ∃ L : SourceRGRawSourceSpace, (∀ i, L i = torusFirstTrees_sourceRootedRawCoordinate E K p κ ρ s i) ∧
      ENNReal.ofReal ‖L‖ = torusFirstTrees_sourceRootedRawMass E K p κ ρ s := by
  let W := torusFirstTrees_sourceRootedRawCoordinate E K p κ ρ s
  have hm := torusFirstTrees_sourceRootedRawCoordinate_mass_eq E K p hρ hs (κ := κ)
  have hSum : Summable (fun i => ‖W i‖) := by
    have hz := ENNReal.summable_toReal (ne_top_of_le_ne_top hK hm.le)
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using hz
  let L : SourceRGRawSourceSpace := ⟨W, by
    apply memℓp_gen
    simpa only [ENNReal.toReal_one, Real.rpow_one] using hSum⟩
  refine ⟨L, fun _ => rfl, ?_⟩
  rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]
  simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun i => norm_nonneg (W i)) hSum).trans hm

end TiltedIsing.Impl.RG
