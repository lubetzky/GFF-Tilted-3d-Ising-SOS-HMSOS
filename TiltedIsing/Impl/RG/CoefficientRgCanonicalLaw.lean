-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgStatementsSectorLaw
public import TiltedIsing.External.Defs.LiquidHoneycombWeights

/-!
# Canonical finite-volume coefficient-RG matching law

This is the positive canonical completion at liquid edge weights. Its
unnormalized mass is the exact disjoint-pattern completion from
`RGAdmissible`, times the three positive edge weights, §5 [`sec:rg`] and
the canonical-law convention in sec:rg.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge
open scoped BigOperators Classical

noncomputable section

local instance coefficientRgCanonicalVerticesFintype (T : RGTorusShape) :
    Fintype (QuotientHexVertex (rgPeriodLattice T.basis)) := by
  letI : Finite (QuotientHexVertex (rgPeriodLattice T.basis)) := T.quotient_finite
  exact Fintype.ofFinite _

local instance coefficientRgCanonicalMatchingFintype (T : RGTorusShape) :
    Fintype (RGTorusPerfectEdgeMatching T) := Fintype.ofFinite _

/-- The positive edge weight selected by an orientation, in the source's
frozen physical convention: orientations `0,1,2` carry `c,b,a`, §5.1 [`sec:fat-determinant`]. -/
@[expose] def coefficientRgLiquidEdgeWeight (w : LiquidHoneycombWeights)
    (i : Fin 3) : ℝ :=
  if i = 0 then w.c else if i = 1 then w.b else w.a

/-- The unnormalized canonical matching mass: the positive liquid-edge
Boltzmann product times the exact RG completion weight. -/
@[expose] def coefficientRgCanonicalWeight {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : Ξ} (hξ : ξ ∈ F.parameterRange) (T : RGTorusShape)
    (hT : T ∈ F.tori) (w : LiquidHoneycombWeights)
    (M : RGTorusPerfectEdgeMatching T) : ENNReal :=
  ENNReal.ofReal (rgTorusPatternCompletion
    (F.torusCoefficient β ξ T hT) M.1) *
    ∏ e ∈ M.1, ENNReal.ofReal (coefficientRgLiquidEdgeWeight w e.2)

/-- The canonical finite-volume law at positive liquid edge weights. A
nonempty matching witness is needed only to type the finite normalization;
on every supported matching the unnormalized mass is the source mass. -/
@[expose] def coefficientRgCanonicalLaw {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : Ξ} (hξ : ξ ∈ F.parameterRange) (T : RGTorusShape)
    (hT : T ∈ F.tori) (w : LiquidHoneycombWeights)
    (hne : Nonempty (RGTorusPerfectEdgeMatching T)) :
    PMF (RGTorusPerfectEdgeMatching T) := by
  classical
  let mass : RGTorusPerfectEdgeMatching T → ENNReal :=
    coefficientRgCanonicalWeight F hβ hξ T hT w
  have hsum_pos : (0 : ENNReal) <
      ∑ M : RGTorusPerfectEdgeMatching T, mass M := by
    obtain ⟨M₀⟩ := hne
    have hMpos : 0 < mass M₀ := by
      dsimp [mass, coefficientRgCanonicalWeight]
      apply ENNReal.mul_pos
      · exact (ENNReal.ofReal_pos.mpr
          (F.torusWeight_positive β hβ ξ hξ T hT M₀)).ne'
      · apply Finset.prod_ne_zero_iff.mpr
        intro e he
        have hweight : 0 < coefficientRgLiquidEdgeWeight w e.2 := by
          unfold coefficientRgLiquidEdgeWeight
          by_cases h0 : e.2 = 0
          · simp [h0, w.c_pos]
          · by_cases h1 : e.2 = 1
            · simp [h0, h1, w.b_pos]
            · simp [h0, h1, w.a_pos]
        exact (ENNReal.ofReal_pos.mpr hweight).ne'
    exact hMpos.trans_le (Finset.single_le_sum (fun M _ => bot_le)
      (Finset.mem_univ M₀))
  have hsum_top : (∑' M : RGTorusPerfectEdgeMatching T, mass M) ≠ ⊤ := by
    rw [tsum_fintype]
    apply ENNReal.sum_ne_top.mpr
    intro M hM
    exact ENNReal.mul_ne_top (by simp) (by
      apply ENNReal.prod_ne_top
      intro e he
      simp)
  exact PMF.normalize mass
    (by rw [tsum_fintype]; exact ne_of_gt hsum_pos) hsum_top

/-- Pointwise normalized-mass formula for the canonical law. -/
theorem coefficientRgCanonicalLaw_apply {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : Ξ} (hξ : ξ ∈ F.parameterRange) (T : RGTorusShape)
    (hT : T ∈ F.tori) (w : LiquidHoneycombWeights)
    (hne : Nonempty (RGTorusPerfectEdgeMatching T))
    (M : RGTorusPerfectEdgeMatching T) :
    coefficientRgCanonicalLaw F hβ hξ T hT w hne M =
      coefficientRgCanonicalWeight F hβ hξ T hT w M *
        (∑ M' : RGTorusPerfectEdgeMatching T,
          coefficientRgCanonicalWeight F hβ hξ T hT w M')⁻¹ := by
  classical
  rw [coefficientRgCanonicalLaw, PMF.normalize_apply]
  rw [tsum_fintype]

end

end TiltedIsing.Impl.RG

end
