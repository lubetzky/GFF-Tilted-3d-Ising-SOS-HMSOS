-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalPhysicalPatch
import TiltedIsing.Impl.RG.FirstIntegrationFastBoundary
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitLong
import Mathlib.Tactic

/-! # Geometric guards for the selected principal patch price -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Lozenge Transfer Weak51

/-- The original cutoff guard puts both of the expanded principal
patch discs inside the Brillouin square. -/
theorem uvPrincipalPatch_inside_on_member
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {x : ℝ // 0 < x}} (P : VacuumPacketOneMember W support s b) (i : W.weights) :
    ∀ v : Fin 2,
      ‖Complex.equivRealProd ((P.fast i).source.chart.p v)‖ +
        2 * (firstStepFamilyMovingSupportConstant (P.fast i).source * (P.fast i).s₀.val) <
        Real.pi := by
  have hChart : (P.fast i).source.chart = kasteleynFamilyChart i.val := rfl
  have hRate : firstStepFamilyMovingSupportConstant (P.fast i).source * (P.fast i).s₀.val = P.d := by
    change firstStepFamilyMovingSupportConstant (kasteleynDressedDispersionSourceWith i.val (P.Wt i)) *
      s.val = P.d
    rw [P.support_eq i, P.d_eq]
  have hPos := P.d_pos
  have hSmall := P.small i
  unfold firstIntegrationBoundaryScale at hSmall
  obtain ⟨hp, hm⟩ := firstIntegration_liquidRoot_norm i.val
  intro v
  rw [hRate, hChart]
  fin_cases v
  · change ‖Complex.equivRealProd (kasteleynFamilyPoint i.val 0)‖ + 2 * P.d < Real.pi
    simpa [kasteleynFamilyPoint, physicalPlaneToComplex, Complex.equivRealProd, hp] using
      (show max (liquidRootAngle₁ i.val) (liquidRootAngle₂ i.val) + 2 * P.d < Real.pi by linarith)
  · change ‖Complex.equivRealProd (kasteleynFamilyPoint i.val 1)‖ + 2 * P.d < Real.pi
    simpa [kasteleynFamilyPoint, physicalPlaneToComplex, Complex.equivRealProd, hm] using
      (show max (liquidRootAngle₁ i.val) (liquidRootAngle₂ i.val) + 2 * P.d < Real.pi by linarith)

/-- A common torus-size floor puts all three honeycomb offsets below half
the actual systole on every allowed torus of bounded shape. -/
theorem uvPrincipalPatch_systole_of_shape
    (H : ℝ) (hH : 0 < H) :
    ∃ N : ℕ, ∀ {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
      (hShape : D.shapeConstant ≤ H) {T : RGTorusShape} (hT : T ∈ D.tori),
      N ≤ T.scale → ∀ i : Fin 3,
        momentumNorm (rgIntegerDisplacement (honeycombOffset i)) < vacuumTreeSystole T / 2 := by
  let z := ∑ i : Fin 3, momentumNorm (rgIntegerDisplacement (honeycombOffset i))
  obtain ⟨N, hN⟩ := exists_nat_gt (12 * H * z)
  refine ⟨N, ?_⟩
  intro Ξ _ D hShape T hT hTN i
  have hz : momentumNorm (rgIntegerDisplacement (honeycombOffset i)) ≤ z :=
    Finset.single_le_sum (fun j _ => momentumNorm_nonneg (rgIntegerDisplacement (honeycombOffset j)))
      (Finset.mem_univ i)
  have hsys := vacuumTreeSystole_quarter_ge D hT hShape
  have hsize : 12 * H * z < (T.scale : ℝ) :=
    hN.trans_le (by exact_mod_cast hTN)
  have hdiv : z < (T.scale : ℝ) / (12 * H) :=
    (lt_div_iff₀ (by positivity)).mpr (by linarith only [hsize])
  exact hz.trans_lt (hdiv.trans_le (by linarith only [hsys, show
    (T.scale : ℝ) / (12 * H) = 2 * ((T.scale : ℝ) / (24 * H)) by ring]))

end TiltedIsing.Impl.RG.Packet3
