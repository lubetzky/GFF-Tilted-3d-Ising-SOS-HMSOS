-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageTorusMass
public import TiltedIsing.Impl.RG.TorusFirstTreesChartSeries
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses
import TiltedIsing.Impl.RG.FirstSourcesFiniteSubseries
import Mathlib.Tactic

/-! # The fully contracted ultraviolet cumulants with a spatial root -/

public section
open Classical
open scoped ENNReal
namespace TiltedIsing.Impl.Transfer
open RG Lozenge Grassmann

private theorem vacuumInputSupport_nonempty {T : RGTorusShape}
    (p : TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))) :
    (torusFirstTreesInputSupport p).Nonempty := by
  cases p with
  | inl P =>
    obtain ⟨e, he⟩ := P.property.1
    exact ⟨e.1.val, Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_insert_self _ _⟩⟩
  | inr e => exact (Finset.notMem_empty e.val e.property).elim

/-- Base cells in the union of the input supports of a vacuum tuple.
There is no output support for a fully contracted tuple. -/
@[expose] noncomputable def witnessFirstStepVacuumCells {T : RGTorusShape}
    (p : FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)))) :
    Finset (HexCoord ⧸ rgPeriodLattice T.basis) :=
  (Finset.univ.biUnion fun i => torusFirstTreesInputSupport (p.2 i)).image Prod.fst

private theorem vacuumCells_nonempty {T : RGTorusShape}
    (p : FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)))) :
    (witnessFirstStepVacuumCells p).Nonempty := by
  obtain ⟨v, hv⟩ := vacuumInputSupport_nonempty (p.2 0)
  exact ⟨v.1, Finset.mem_image.mpr ⟨v, Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, hv⟩, rfl⟩⟩

/-- The actual first-step vacuum in the proof of Proposition 5.37 [`prop:last-mode-source-formula`] is the signed sum of the
empty exterior coordinate of the physical tuples, with one factorial
per tuple. Its exact decomposition into cell roots apportions each
tuple equally among the cells in its input footprint. The absolute
scalar budget is the one from `torusFirstTrees_chartSeries_le_of_rootedRates`. -/
theorem witnessFirstStepVacuum_eq_rootedTupleSum_of_constantMass
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : ℂ) (V : Algebra (torusFirstStepSlowCount T D.cutoff y))
    (hslow : TorusFirstStepSlowOutputClauses F β ξ hT D.cutoff y 0
      (torusFirstStepImageTorusTerms F β ξ hT D y) C V)
    (hmass : torusFirstTreesActualConstantTaylorMass D y 1 0 (torusFirstStepImageSiteEquiv T)
      (torusFirstStepImageTorusBase F β ξ hT D.cutoff.weights y
        (E := (∅ : Finset (RGTorusEdgeOrbit T)))) ≠ ⊤) :
    let I := FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)))
    let term (p : I) := torusFirstStepImageTupleCoefficient F β ξ hT D y p ∅
    let rooted (x : HexCoord ⧸ rgPeriodLattice T.basis) (p : I) :=
      if x ∈ witnessFirstStepVacuumCells p then term p / ((witnessFirstStepVacuumCells p).card : ℂ) else 0
    Summable (fun p => ‖term p‖) ∧
      (∀ x, Summable (fun p => ‖rooted x p‖)) ∧
      HasSum term C ∧ C = ∑ x, ∑' p, rooted x p := by
  intro I term rooted
  have h := torusFirstTrees_constantTaylorMass_eq D y 1 0 (by norm_num : (0 : ℝ) ≤ 0)
    (torusFirstStepImageSiteEquiv T)
    (torusFirstStepImageTorusBase F β ξ hT D.cutoff.weights y
      (E := (∅ : Finset (RGTorusEdgeOrbit T))))
  change torusFirstTreesActualConstantTaylorMass D y 1 0 (torusFirstStepImageSiteEquiv T)
    (torusFirstStepImageTorusBase F β ξ hT D.cutoff.weights y
      (E := (∅ : Finset (RGTorusEdgeOrbit T)))) = ∑' p, ENNReal.ofReal ‖term p‖ at h
  have hfin : (∑' p, ENNReal.ofReal ‖term p‖) ≠ ⊤ := h ▸ hmass
  have hsum := (torusFirstStep_summable_of_ofReal_le (fun p => norm_nonneg (term p)) hfin le_rfl).1
  let E : Finset (RGTorusEdgeOrbit T) := ∅
  let out := torusFirstStepImageSiteEquiv T
  let base := torusFirstStepImageTorusBase F β ξ hT D.cutoff.weights y (E := E)
  let X (p : TorusFirstTreesInput T E) := torusFirstTreesPhysicalSiteInput D y
    (1 / Real.sqrt D.cutoff.d.1) (1 * Real.sqrt D.cutoff.d.1) out
    (torusFirstTreesInputPattern p) (base p * torusFirstTreesInputSourceFactor 0 p)
  let G := torusFirstTreesPhysicalSiteCovariance T D.cutoff y
  let Z := torusFirstStepImageTorusTerms F β ξ hT D y
  let scalar := grassmannScalarPart (torusFirstStepSiteCount T)
  have horder (r : ℕ) : scalar (Z (r + 1)) = ∑ p : Fin (r + 1) → TorusFirstTreesInput T E,
      term ⟨r, p⟩ := by
    have he := congrArg scalar (firstSourceGaussianTupleCumulant_log_coefficient (m := r + 1) G X)
    simp only [map_sum, map_smul, smul_eq_mul] at he
    change _ = scalar (Z (r + 1)) at he
    rw [← he]
    apply Finset.sum_congr rfl
    intro p _
    dsimp only [term, torusFirstStepImageTupleCoefficient, torusFirstTreesActualSiteTupleCoefficient,
      scalar, grassmannScalarPart, X, base, out, G]
    simp only [div_eq_mul_inv, mul_comm ((↑(r + 1).factorial : ℂ)⁻¹)]
  have hZ : HasSum (fun r => scalar (Z r)) C := by
    have hslow₀ := hslow.2.2.1 ∅
    change HasSum (fun r => grassmannScalarPart _ (torusFirstStepRestrictSlow T D.cutoff y (Z r)))
      (grassmannScalarPart _ (C • 1 + V)) at hslow₀
    have hscalar : grassmannScalarPart _ (C • 1 + V) = C := by
      rw [map_add, map_smul, hslow.2.2.2.1]
      simp [grassmannScalarPart, ← monomialBasis_empty]
    rw [hscalar] at hslow₀
    unfold torusFirstStepRestrictSlow at hslow₀
    simpa only [grassmannScalarPart_exteriorMap] using hslow₀
  have hterm : HasSum term C := by
    have hzero : Z 0 = 0 := by simp [Z, torusFirstStepImageTorusTerms, firstSourceOrdinaryLogCoefficient]
    have hsplit := hZ.summable.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one, hzero, map_zero, zero_add, hZ.tsum_eq] at hsplit
    have hsigma := hsum.of_norm.tsum_sigma
    simp only [tsum_fintype] at hsigma
    have he : (∑' p, term p) = C := by
      rw [hsigma, ← hsplit]
      exact tsum_congr fun r => (horder r).symm
    exact he ▸ hsum.of_norm.hasSum
  have hrooted (x : HexCoord ⧸ rgPeriodLattice T.basis) : Summable (fun p => ‖rooted x p‖) := by
    apply hsum.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro p
    have hc : 1 ≤ ((witnessFirstStepVacuumCells p).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (vacuumCells_nonempty p)
    unfold rooted
    split_ifs
    · rw [norm_div, Complex.norm_natCast]
      exact div_le_self (norm_nonneg _) hc
    · simpa only [norm_zero] using norm_nonneg (term p)
  refine ⟨hsum, hrooted, hterm, ?_⟩
  have hroots (p : I) : (∑ x, rooted x p) = term p := by
    let S := witnessFirstStepVacuumCells p
    change (∑ x, if x ∈ S then term p / (S.card : ℂ) else 0) = term p
    rw [← Finset.sum_filter, show Finset.univ.filter (· ∈ S) = S by ext x; simp]
    have hc : (S.card : ℂ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr (vacuumCells_nonempty p)).ne'
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [mul_comm]
    exact div_mul_cancel₀ _ hc
  rw [← hterm.tsum_eq, ← Summable.tsum_finsetSum (fun x _ => (hrooted x).of_norm)]
  exact tsum_congr fun p => (hroots p).symm

end TiltedIsing.Impl.Transfer
