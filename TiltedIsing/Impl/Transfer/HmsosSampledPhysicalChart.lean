-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledTuningChart

/-! # Physical charts at a shared sampled first step -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge

/-- The first-step chart data used by the endpoint and history estimates
(Lemma 5.27 [`lem:moving-first-integration`]). The index may specify a fixed weight or a density. -/
structure HmsosI103SampledPhysicalChartAt (I : Type)
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound) where
  weight : I × DressedSourceParameter S.s.val S.b.val → W
  parameter : ∀ t, DressedSourceParameter (S.exactZero (weight t)).s₀.val
    (S.exactZero (weight t)).bStar
  parameter_eq : ∀ t, (parameter t).val = t.2.val
  cutoff : I × DressedSourceParameter S.s.val S.b.val → AdaptedInfraredCutoffData
  physical_chart : ∀ t, S2PhysicalChart (S.exactZero (weight t)).toFast (parameter t) (cutoff t)

/-- The physical chart underlying the fixed-zero chart. -/
@[expose] def HmsosI103SampledTuningChartAt.physical
    {Q : Set OpenDensitySimplex} {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    {S : HmsosSampledNormalizationFirstStep W cap extExponent extBound}
    (A : HmsosI103SampledTuningChartAt Q S) : HmsosI103SampledPhysicalChartAt Q S :=
  ⟨A.weight, A.parameter, A.parameter_eq, A.cutoff, A.physical_chart⟩

/-- Read each fixed-weight fibre of the chosen cutoff on the common
quadratic-parameter ball. -/
@[expose] def HmsosI103SampledPhysicalChartAt.ofFixedWeights
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound)
    (D : ∀ w : W, DressedSourceParameter (S.exactZero w).s₀.val (S.exactZero w).bStar →
      AdaptedInfraredCutoffData)
    (hD : ∀ w y, S2PhysicalChart (S.exactZero w).toFast y (D w y)) :
    HmsosI103SampledPhysicalChartAt W S where
  weight := Prod.fst
  parameter t := ⟨t.2.val, by simpa only [S.s_eq t.1, S.b_eq t.1] using t.2.property⟩
  parameter_eq _ := rfl
  cutoff t := D t.1 ⟨t.2.val, by simpa only [S.s_eq t.1, S.b_eq t.1] using t.2.property⟩
  physical_chart t := hD t.1 _

/-- The common outer scale of the chart points. -/
theorem HmsosI103SampledPhysicalChartAt.scale_eq
    {I : Type} {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    {S : HmsosSampledNormalizationFirstStep W cap extExponent extBound}
    (A : HmsosI103SampledPhysicalChartAt I S) (v : I × DressedSourceParameter S.s.val S.b.val) :
    (A.cutoff v).shell.dStar = S.s :=
  (A.physical_chart v).1.trans (S.s_eq (A.weight v))

end TiltedIsing.Impl.Transfer
