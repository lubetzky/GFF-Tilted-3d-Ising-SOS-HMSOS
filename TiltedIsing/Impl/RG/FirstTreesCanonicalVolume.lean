-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesInputWindowRoot
public import TiltedIsing.Impl.RG.FirstTreesCanonicalUnmarked
public import TiltedIsing.Impl.RG.FirstTreesCanonicalSeries
import Mathlib.Tactic

/-! # Per-volume bound for the actual complex series, including constants

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Root the first input in its finite window. The other
input patterns and every actual contraction still range over the plane.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Lozenge Grassmann

/-- Every actual canonical input has a nonempty original support. -/
theorem firstTreeCanonicalInputSupport_nonempty (p : FirstTreeCanonicalInput) :
    ((rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv).Nonempty := by
  have hcard := rgPlanarPatternSupportFinset_card p.1
  have hsize : 0 < rgPlanarPatternSize p.1 := by
    unfold rgPlanarPatternSize
    exact Set.ncard_pos p.1.property.1 |>.mpr p.1.nonempty
  apply Finset.Nonempty.image
  exact Finset.card_pos.mp (by omega)

/-- Windowed actual logarithmic summand. The restriction on the first
input is weaker than restricting every input to the volume. -/
noncomputable def firstTreeCanonicalWindowTerm
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    {d : ℕ} (site : Fin d → ℤ × ℤ) (window : Finset HexVertex)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) : Algebra d :=
  if (rgPlanarPatternSupportFinset (i.2 0).1).image firstTreePatchVertexEquiv ⊆ window then
    firstTreeCanonicalSeriesTerm Q L T D twist ζ radius c site i else 0

/-- The constant term and every other external coefficient have one
volume factor, uniformly in the output window. This applies to the actual
Berezin summands, rather than just their positive tree majorant. -/
theorem firstTreeCanonicalWindow_absolute_bound_of_rooted_bound
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ)
    (radius b a c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : Summable (fun z => firstIntegrationSpatialWeight b z*
      ‖firstIntegrationExternalKernel D.weights ζ (2*radius) 0 z‖))
    {d : ℕ} (site : Fin d → ℤ × ℤ) (hinj : Function.Injective site)
    (Cg u₀ : ℝ) (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : CorrectGramRepresentation D Cg u₀ W B)
    (window : Finset HexVertex) (δ : ℝ≥0∞)
    (hrooted : ∀ x, firstTreePatternSeries
      (fun p : FirstTreeCanonicalInput =>
        (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv)
      (firstTreeCanonicalNodeActivity Q L T D twist ζ radius b a c W B)
      (firstTreeFastEndpointEdges D (2*a)) x ≤ δ) :
    (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
      ∑ U : Finset (Fin (2*d)), ENNReal.ofReal
        ‖(monomialBasis d).coord U
          (firstTreeCanonicalWindowTerm Q L T D twist ζ radius c site window i)‖) ≤
      (window.card : ℝ≥0∞)*δ := by
  let support := fun p : FirstTreeCanonicalInput =>
    (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv
  let activity := firstTreeCanonicalNodeActivity Q L T D twist ζ radius b a c W B
  let k := firstTreeFastEndpointEdges D (2*a)
  rw [ENNReal.tsum_sigma']
  calc
    _ ≤ ∑' r : ℕ, ∑' p : Fin (r+1) → FirstTreeCanonicalInput,
        if support (p 0) ⊆ window then
          firstTreePatternTupleWeight support activity k p / (r.factorial : ℝ≥0∞) else 0 := by
      apply ENNReal.tsum_le_tsum
      intro r
      apply ENNReal.tsum_le_tsum
      intro p
      by_cases hw : support (p 0) ⊆ window
      · simp only [firstTreeCanonicalWindowTerm,hw,ite_true,support]
        have he := firstTreeCumulant_factorial_bound
          (firstTreeCanonicalCumulant Q L T D twist ζ radius c site p) r
        have hbnd := firstTreeCanonicalCumulant_unmarked_bound Q L T D twist ζ
          radius b a c ha hb hc hs site hinj Cg u₀ W B hgram p
        apply le_trans _ (he.trans (ENNReal.div_le_div_right hbnd _))
        apply le_of_eq
        apply Finset.sum_congr rfl
        intro U hU
        congr 2
        rw [firstTreeCanonicalSeriesTerm,map_smul,smul_eq_mul,div_eq_mul_inv,mul_comm]
      · simp [firstTreeCanonicalWindowTerm,show ¬ (rgPlanarPatternSupportFinset (p 0).1).image
          firstTreePatchVertexEquiv ⊆ window from hw,support,hw]
    _ ≤ ∑ x ∈ window, firstTreePatternSeries support activity k x :=
      by simpa only using (firstTreePatternTupleWeight_window_le
        support activity k window firstTreeCanonicalInputSupport_nonempty)
    _ ≤ _ := by
      simpa only [Finset.sum_const,nsmul_eq_mul] using
        Finset.sum_le_sum (s := window) (fun x _ => hrooted x)

end TiltedIsing.Impl.RG
