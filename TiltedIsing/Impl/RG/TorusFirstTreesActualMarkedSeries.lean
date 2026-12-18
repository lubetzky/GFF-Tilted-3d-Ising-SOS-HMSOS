-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesActualCombinedTuples
public import TiltedIsing.Impl.RG.TorusFirstTreesMarkedTaylorTuple
public import TiltedIsing.Impl.RG.TorusFirstTreesMarkedSummation
import Mathlib.Tactic

/-! # Rooted summation of the original torus spatial Taylor coefficients -/

public section
open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG

open Lozenge Dimers Grassmann

/-- Source-free physical connected coefficient of one labelled tuple.
The source-free scalar here omits only the explicit source multiplier. -/
@[expose] noncomputable def torusFirstTreesBaseSiteTupleCoefficient
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)} {r d : ℕ}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ)
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin r → TorusFirstTreesInput T F) (base : TorusFirstTreesInput T F → ℂ)
    (U : Finset (Fin (2*d))) : ℂ :=
  (monomialBasis d).coord U (gaussianCovarianceJointCumulant (torusFirstTreesPhysicalSiteCovariance T cut.cutoff y)
    (fun v => torusFirstTreesPhysicalSiteInput cut y (c/Real.sqrt cut.cutoff.d.1)
      (c*Real.sqrt cut.cutoff.d.1) out (torusFirstTreesInputPattern (p v)) (base (p v))))

/-- The source factors multiply the actual connected spatial coefficient
once per input label, with all repeated input labels retained. -/
theorem torusFirstTrees_actualSiteTupleCoefficient_eq
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)} {r d : ℕ}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ)
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin r → TorusFirstTreesInput T F) (base : TorusFirstTreesInput T F → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) (U : Finset (Fin (2*d))) :
    torusFirstTreesActualSiteTupleCoefficient cut y c out p base A U =
      (∏ v, torusFirstTreesInputSourceFactor A (p v)) *
        torusFirstTreesBaseSiteTupleCoefficient cut y c out p base U := by
  unfold torusFirstTreesActualSiteTupleCoefficient torusFirstTreesBaseSiteTupleCoefficient
  let X v := torusFirstTreesPhysicalSiteInput cut y (c/Real.sqrt cut.cutoff.d.1)
    (c*Real.sqrt cut.cutoff.d.1) out (torusFirstTreesInputPattern (p v)) (base (p v))
  have he : (fun v => torusFirstTreesPhysicalSiteInput cut y (c/Real.sqrt cut.cutoff.d.1)
      (c*Real.sqrt cut.cutoff.d.1) out (torusFirstTreesInputPattern (p v))
      (base (p v) * torusFirstTreesInputSourceFactor A (p v))) =
      fun v => (torusFirstTreesInputSourceFactor A (p v)) • X v := by
    funext v
    simp only [X, torusFirstTreesPhysicalSiteInput, smul_smul]
    exact congrArg (fun z : ℂ => z • _) (mul_comm _ _)
  rw [he, firstTreeCovarianceCumulant_smul_inputs, map_smul, smul_eq_mul]

/-- Absolute marked Taylor mass of the actual connected series, with
the logarithmic order factorial and each physical source multiplicity. -/
@[expose] noncomputable def torusFirstTreesActualMarkedTaylorMass
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)} {d : ℕ}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c a ρ : ℝ)
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (base : TorusFirstTreesInput T F → ℂ)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) : ℝ≥0∞ :=
  ∑' i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F),
    (∑' m : RGTorusEdgeOrbit T →₀ ℕ, ∑ U : Finset (Fin (2*d)),
      let footprint := rgTorusEdgeFamilySupport m.support ∪ U.image out
      if root ∈ footprint then ENNReal.ofReal (torusFirstTreesSourceCoefficient i.2 m *
        ρ^(m.sum (fun _ k => k)) *
        ‖torusFirstTreesBaseSiteTupleCoefficient cut y c out i.2 base U‖ *
        Real.exp (a * torusFirstTreesQuotientTreeLength (rgPeriodLattice T.basis) Prod.fst footprint))
      else 0) / ((i.1+1).factorial : ℝ≥0∞)

/-- The absolute scalar Taylor sum at the source radius equals the scalar
absolute cumulant sum evaluated at saturated nonnegative real sources. -/
theorem torusFirstTrees_constantTaylorMass_eq
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)} {d : ℕ}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c ρ : ℝ) (hρ : 0 ≤ ρ)
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (base : TorusFirstTreesInput T F → ℂ) :
    (∑' i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F),
      (∑' m : RGTorusEdgeOrbit T →₀ ℕ, ENNReal.ofReal
        (torusFirstTreesSourceCoefficient i.2 m * ρ^(m.sum (fun _ k => k)) *
          ‖torusFirstTreesBaseSiteTupleCoefficient cut y c out i.2 base ∅‖)) /
        ((i.1+1).factorial : ℝ≥0∞)) =
    ∑' i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F),
      ENNReal.ofReal ‖torusFirstTreesActualSiteTupleCoefficient cut y c out i.2 base
        (fun _ => (ρ : ℂ)) ∅ / ((i.1+1).factorial : ℂ)‖ := by
  apply tsum_congr
  intro i
  let b := ‖torusFirstTreesBaseSiteTupleCoefficient cut y c out i.2 base ∅‖
  rw [norm_div, Complex.norm_natCast,
    ENNReal.ofReal_div_of_pos (show (0 : ℝ) < (i.1+1).factorial by positivity),
    ENNReal.ofReal_natCast]
  apply congrArg (fun z : ℝ≥0∞ => z / ((i.1+1).factorial : ℝ≥0∞))
  have hs := (torusFirstTrees_sourceCoefficient_sat_hasSum i.2 ρ hρ).mul_right b
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg
    (mul_nonneg (torusFirstTrees_sourceCoefficient_nonneg _ _) (pow_nonneg hρ _))
    (norm_nonneg _)) hs.summable, hs.tsum_eq, torusFirstTrees_actualSiteTupleCoefficient_eq,
    norm_mul, norm_prod]

/-- Convert the actual grouped Taylor norm to the rooted support-tree
series once the saturated full-footprint tuple bounds are known. -/
theorem torusFirstTrees_actualMarkedTaylorMass_le_of_tupleBound
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)} {d : ℕ}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c a ε ρ : ℝ)
    (ha : 0 ≤ a) (hρ : 0 ≤ ρ)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (base : TorusFirstTreesInput T F → ℂ)
    (activity : TorusFirstTreesInput T F → ℝ≥0∞)
    (k : QuotientHexVertex (rgPeriodLattice T.basis) → QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (hk : ∀ x y, k x y = k y x)
    (δ L : ℝ≥0∞) (hδ : δ ≠ ⊤) (hL : L ≠ ⊤)
    (hrooted : ∀ x, firstTreePatternSeries (torusFirstTreesInputSupport (F := F)) activity k x ≤ δ)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) :
    let Γ := rgPeriodLattice T.basis
    let profile (x : QuotientHexVertex Γ) := Real.exp (-ε * torusFirstTreesQuotientEdgeCost Γ x.1 root.1)
    (∑' x, ENNReal.ofReal (profile x)) ≤ L →
    (∀ (r : ℕ) (p : Fin (r+1) → TorusFirstTreesInput T F),
      let sites := Finset.univ.biUnion (fun i => torusFirstTreesInputSupport (p i))
      let wt (U : Finset (Fin (2*d))) := ‖torusFirstTreesActualSiteTupleCoefficient cut y c out p base
          (fun _ => (ρ : ℂ)) U‖ *
        Real.exp (2*a*torusFirstTreesQuotientTreeLength Γ Prod.fst (sites ∪ U.image out))
      let K := firstTreePatternTupleWeight torusFirstTreesInputSupport activity k p
      (∑ U, ENNReal.ofReal (wt U)) ≤ K ∧
        (∑ U, if out.symm root ∈ U then ENNReal.ofReal (wt U) else 0) ≤
          K * ENNReal.ofReal (2 * ∑ v, ∑ x ∈ torusFirstTreesInputSupport (p v), profile x)) →
    torusFirstTreesActualMarkedTaylorMass cut y c a ρ out base root ≤ δ * (1 + 2*L) ∧
      torusFirstTreesActualMarkedTaylorMass cut y c a ρ out base root ≠ ⊤ := by
  intro Γ profile hprofile htuple
  let leg (x : QuotientHexVertex Γ) := (if x = root then 1 else 0) + 2 * ENNReal.ofReal (profile x)
  have hleg : (∑' x, leg x) ≤ 1 + 2*L := by
    unfold leg
    simp only [ENNReal.tsum_add, ENNReal.tsum_mul_left, tsum_ite_eq]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hprofile bot_le)
  let mass (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F)) :=
    ∑' m : RGTorusEdgeOrbit T →₀ ℕ, ∑ U : Finset (Fin (2*d)),
      let footprint := rgTorusEdgeFamilySupport m.support ∪ U.image out
      if root ∈ footprint then ENNReal.ofReal (torusFirstTreesSourceCoefficient i.2 m *
        ρ^(m.sum (fun _ k => k)) *
        ‖torusFirstTreesBaseSiteTupleCoefficient cut y c out i.2 base U‖ *
        Real.exp (a * torusFirstTreesQuotientTreeLength Γ Prod.fst footprint)) else 0
  have hbound (r : ℕ) (p : Fin (r+1) → TorusFirstTreesInput T F) :
      mass ⟨r,p⟩ ≤ firstTreePatternTupleWeight torusFirstTreesInputSupport activity k p *
        ∑ i, ∑ x ∈ torusFirstTreesInputSupport (p i), leg x := by
    let sites := Finset.univ.biUnion (fun i => torusFirstTreesInputSupport (p i))
    let q U := ‖torusFirstTreesActualSiteTupleCoefficient cut y c out p base
          (fun _ => (ρ : ℂ)) U‖ *
        Real.exp (2*a*torusFirstTreesQuotientTreeLength Γ Prod.fst (sites ∪ U.image out))
    let K := firstTreePatternTupleWeight torusFirstTreesInputSupport activity k p
    let f U := ‖torusFirstTreesBaseSiteTupleCoefficient cut y c out p base U‖
    let S := ∏ i, ‖torusFirstTreesInputSourceFactor (fun _ => (ρ : ℂ)) (p i)‖
    have hS : 0 ≤ S := Finset.prod_nonneg fun _ _ => norm_nonneg _
    have hq U :
        ENNReal.ofReal S * ENNReal.ofReal (f U *
          Real.exp (2*a*torusFirstTreesQuotientTreeLength Γ Prod.fst (sites ∪ U.image out))) =
          ENNReal.ofReal (q U) := by
      rw [← ENNReal.ofReal_mul hS]
      dsimp only [q]
      rw [torusFirstTrees_actualSiteTupleCoefficient_eq, norm_mul, norm_prod]
      exact congrArg ENNReal.ofReal (mul_assoc S (f U) _).symm
    have hTaylor := torusFirstTrees_markedTaylorTuple_le_saturated p out root f (fun _ => norm_nonneg _) a ρ ha hρ
    dsimp only at hTaylor
    have hT : mass ⟨r,p⟩ ≤
        (if root ∈ sites then ∑ U, ENNReal.ofReal (q U) else 0) +
          ∑ U, if out.symm root ∈ U then ENNReal.ofReal (q U) else 0 := by
      refine hTaylor.trans_eq ?_
      change ENNReal.ofReal S * ((if root ∈ sites then _ else 0) + _) = _
      rw [mul_add]
      congr 1
      · split_ifs
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun U _ => hq U
        · exact mul_zero _
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro U _
        split_ifs
        · exact hq U
        · exact mul_zero _
    obtain ⟨hAll, hOutput⟩ := htuple r p
    dsimp only at hAll hOutput
    apply hT.trans
    have hsite : (if root ∈ sites then (1 : ℝ≥0∞) else 0) ≤
        ∑ i, ∑ x ∈ torusFirstTreesInputSupport (p i), if x = root then 1 else 0 := by
      split_ifs with h
      · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp h
        calc
          (1 : ℝ≥0∞) ≤ ∑ x ∈ torusFirstTreesInputSupport (p i),
            if x = root then (1 : ℝ≥0∞) else 0 := by simp [hi]
          _ ≤ _ := Finset.single_le_sum (f := fun j : Fin (r+1) =>
            ∑ x ∈ torusFirstTreesInputSupport (p j), if x = root then (1 : ℝ≥0∞) else 0)
            (fun _ _ => bot_le) (Finset.mem_univ i)
      · exact bot_le
    have hA : (if root ∈ sites then ∑ U, ENNReal.ofReal (q U) else 0) ≤
        K * ∑ i, ∑ x ∈ torusFirstTreesInputSupport (p i), if x = root then 1 else 0 := by
      by_cases h : root ∈ sites
      · rw [if_pos h] at hsite ⊢
        apply hAll.trans
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hsite (bot_le : 0 ≤ K)
      · simp [h]
    have hP : ENNReal.ofReal (2 * ∑ i, ∑ x ∈ torusFirstTreesInputSupport (p i), profile x) =
        ∑ i, ∑ x ∈ torusFirstTreesInputSupport (p i), 2 * ENNReal.ofReal (profile x) := by
      rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
      rw [ENNReal.ofReal_ofNat, ENNReal.ofReal_sum_of_nonneg
        (fun i _ => Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le), Finset.mul_sum]
    rw [hP] at hOutput
    have hsum := add_le_add hA hOutput
    rw [← mul_add, ← Finset.sum_add_distrib] at hsum
    simp only [← Finset.sum_add_distrib] at hsum
    exact hsum
  exact torusFirstTrees_absoluteMarkedMassSeries_le_of_tupleBound activity k hk leg δ (1+2*L) hδ
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top (by simp) hL⟩)
    hleg hrooted mass hbound

end TiltedIsing.Impl.RG
