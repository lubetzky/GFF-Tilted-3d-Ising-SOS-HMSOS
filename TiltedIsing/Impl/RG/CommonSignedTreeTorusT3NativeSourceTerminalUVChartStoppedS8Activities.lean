-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Data
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSelectedBudgets
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionMassAssemblyJointMember
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMemberActivities
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMemberOuter
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Transfer Weak51
open scoped ENNReal Topology

local instance stoppedS8ActivitiesOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

private theorem selectedShellBudgets_shrinkSpatialExponent
    {O : AdaptedInfraredCutoffData} {κ κ' Ci Cg Cp Ci' Cg' Cp' : ℝ}
    (h : VacuumPlanarSelectedShellBudgets O κ Ci Cg Cp Ci' Cg' Cp')
    (hκ' : 0 ≤ κ') (hle : κ' ≤ κ) :
    VacuumPlanarSelectedShellBudgets O κ' Ci Cg Cp Ci' Cg' Cp' := by
  rcases h with ⟨⟨gc⟩, ⟨g⟩, hc, hn⟩
  have hWeight (s : ℝ) (z : Pt) :
      jetKernelOneStepLineWeight κ' s z ≤ jetKernelOneStepLineWeight κ s z :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _))
  exact ⟨⟨gc.shrinkSpatialExponent hκ' hle⟩, ⟨g.shrinkSpatialExponent hκ' hle⟩,
    fun l r => (mul_le_mul_of_nonneg_left (hWeight _ _) (norm_nonneg _)).trans (hc l r),
    fun l r => (mul_le_mul_of_nonneg_left (hWeight _ _) (norm_nonneg _)).trans (hn l r)⟩

/-- The selected scale and outer pressure produce the initial activities at
every source anchor on the same receiving point, with one choice of constants
before temperature. The pointwise shell bounds use the activity exponent. -/
theorem s8Stopped_outerActivities_of_selection
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W)
    (hW : Nonempty W.weights)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput) :
    ∃ (a : {x : ℝ // 0 < x}) (κ ρ δ Ci Cg Cp Ci' Cg' Cp' : ℝ)
      (ρm : NNReal) (B : ℝ≥0∞) (R dOrd : ℝ),
      0 < κ ∧ 0 < ρ ∧ 0 < δ ∧ 0 < ρm ∧ B < ⊤ ∧ 0 < R ∧
      S.s.val ≤ 1 ∧ κ * Real.sqrt S.s.val ≤ a.val ∧
      VacuumPlanarSelectedNumericalBudgets S.s.val S.markDegree.val ρ δ Ci Cg Ci' Cg' Cp' ∧
      (∀ i y, VacuumPlanarSelectedShellBudgets (S.P.O i y) κ Ci Cg Cp Ci' Cg' Cp') ∧
      ∀ᶠ β : ℝ in atTop, ∀ {Nseed : ℕ} (p : S8SelectorPoint S Nseed β) (e : CoefficientRgEdge),
        VacuumPlanarSelectedActivitiesAt p.cert (S.P.K p.i) S.P.packingSize
          (S.P.packing p.i) p.sites p.y (S.P.O p.i p.y) a S.markDegree
          κ ρ ρm B R dOrd δ p.T e := by
  let εbase : ConditionalRGDegreeParameter := ⟨1/2, by norm_num, by norm_num⟩
  let hBase := vacuumPlanar_memberScaleCaps_of_supportBound εbase S.support.val
    S.support.property 1 one_pos
  obtain ⟨K, ρ, δ, Ci, Cg, Cp, Ci', Cg', Cp', hCapPos, _, hK, hρ, hδ, _, _, _, _, _, hCp',
    hCapsFor, hShellFor⟩ := hBase.choose_spec
  have hSelected : S.s.val ≤ hBase.choose / 4 :=
    S.scaleCap.trans (min_le_left _ _)
  have hScale : S.s.val ≤ hBase.choose := hSelected.trans (by linarith)
  have hCaps := vacuumPlanarMemberScaleCaps_of_halfParameter S.ε S.half
    (hCapsFor S.s.val S.b S.s.property hScale S.star)
  have hShell (i : W.weights) (y : DressedSourceParameter S.s.val S.b) :=
    hShellFor i.val (S.P.fast i) rfl (S.P.support_eq i).le hScale y (S.P.O i y)
      (S.P.chart i y)
  have hc : 1 ≤ S.markDegree.val := by
    change 1 ≤ 16 / S.ε.val
    rw [le_div_iff₀ S.ε.property.1, one_mul]
    linarith [S.half]
  obtain ⟨a, ρm, B, R, hρm, hB, hR, hOuter⟩ :=
    vacuumPlanar_memberOuterBudgets_of_outerCap S.P.K F.D hL hP S.markDegree hc
      S.pressure.floor S.pressure.positive S.pressure.pressure (S.pressure.margin hW)
  let κ := min K (a.val / 8)
  let dOrd := vacuumPlanarMemberOrdinaryBudget S.s.val a.val δ
  have hκ : 0 < κ := lt_min hK (by positivity [a.property])
  have hκK : κ ≤ K := min_le_left _ _
  have hSpace : κ * Real.sqrt S.s.val ≤ a.val := by
    have hsqrt : Real.sqrt S.s.val ≤ 1 := by simpa using Real.sqrt_le_sqrt hCaps.scale
    calc
      κ * Real.sqrt S.s.val ≤ κ * 1 := mul_le_mul_of_nonneg_left hsqrt hκ.le
      _ = κ := mul_one _
      _ ≤ a.val / 8 := min_le_right _ _
      _ ≤ a.val := by linarith [a.property]
  have hdOrd : 0 < dOrd := vacuumPlanarMemberOrdinaryBudget_pos S.s.property a.property hδ
  refine ⟨a, κ, ρ, δ, Ci, Cg, Cp, Ci', Cg', Cp', ρm, B, R, dOrd,
    hκ, hρ, hδ, hρm, hB, hR, hCaps.scale, hSpace, hCaps.activities,
    fun i y => selectedShellBudgets_shrinkSpatialExponent (hShell i y) hκ.le hκK, ?_⟩
  filter_upwards [hOuter dOrd hdOrd] with β hOuter
  intro Nseed p e
  let O := S.P.O p.i p.y
  have hξ := coefficientRgSlopeMemSlice F.range p.ξ.property β
  obtain ⟨hOrd, hMarked, hSum⟩ :=
    hOuter p.hβ p.ξ.val hξ p.cert p.i p.y S.P.packingSize (S.P.packing p.i) p.sites a le_rfl
  have hLo : 0 < (p.T.scale : ℝ) * (infraredScale O.shell 0 / 2) :=
    mul_pos (by exact_mod_cast p.T.scale.property)
      (half_pos (div_pos O.shell.dStar.property (by positivity)))
  exact vacuumPlanar_memberActivitiesAt_of_caps p.cert (S.P.fast p.i) p.y O
    (S.P.chart p.i p.y) (S.P.K p.i) S.P.packingSize (S.P.packing p.i) p.sites
    S.ε a hK hρ hδ hCp'.le hCaps (hShell p.i p.y) ρm B R hρm hB hOrd hMarked hSum
    p.T S.H.val _ S.H.property hLo p.shape le_rfl e

end TiltedIsing.Impl.RG.Packet3
