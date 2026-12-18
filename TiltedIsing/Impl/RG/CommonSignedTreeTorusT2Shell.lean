-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitMovingPressure
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVReassembly
public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalBounds

/-! # Physical shell bounds on the supplied member -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51

/-- The supplied cutoff keeps the outer profile. The running shell uses the
native half-scale chart and its primitive complex-history bounds, with the field
conversion and the old cumulative normalization of curvature (§5.4.2 [`sec:critical-flow`]). -/
theorem physicalT2Shell_of_member (support : ℝ) (hsupport : 0 < support) :
    ∃ I S η κ c₁ cΓ : ℝ,
      0 < I ∧ 0 < S ∧ 0 < η ∧ η ≤ 1/2 ∧ 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b)
          (j : ℕ) (h : Hist j), (∀ k, ‖(h k).2‖ ≤ η) →
          let A := movingNativeChart (P.O i y)
          let D := physicalNativeShellChart A
          let C := physicalKernelChart A false
          (P.cut i).profile = firstParametersProfile ∧ D.shell.dStar.val = s.val / 2 ∧
          ‖jetAdaptedMomentumInverse D‖ ≤ 2 * I ∧
          ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell j) < Real.pi ∧
          SourceRGShellBounds D j κ c₁ cΓ (C.mult j h) ∧
          ∀ w q,
            let z := KernelChart.z h
            let Z := criticalComplexCumulativeNormalization (physicalShellRatio h) (j-1)
            let L := linearDispersion A.shell w q
            let Ecurv := localDispersion A.shell w q - L
            C.mult j h w q =
              (1+z) * ((nativeAdaptedInfraredShell A j q : ℂ) /
                ((1+z*(nativeAdaptedInfraredCutoff A j q : ℂ))*L + Ecurv/Z)) := by
  obtain ⟨I,S,η,κ,c₁,cΓ,hI,hS,hη,hκ,hc₁,hcΓ,hbound⟩ :=
    physicalNativeRunningShells_of_supportBound support hsupport
  refine ⟨I,S,min η (1/2),κ,c₁,cΓ,hI,hS,lt_min hη (by norm_num),
    min_le_right _ _,hκ,hc₁,hcΓ,?_⟩
  intro W s b P hs i y j h hh A D C
  have hy := P.chart i y
  have houter : (P.O i y).shell.dStar = s := hy.1
  have hb := hbound i.val (P.fast i) rfl (P.support_eq i).le hs y (P.O i y) hy j h
    (fun k => (hh k).trans (min_le_left _ _))
  refine ⟨P.profile_eq i, ?_, hb.1, hb.2.1, hb.2.2, ?_⟩
  · change (P.O i y).shell.dStar.val / 2 = s.val / 2
    rw [houter]
  · intro w q
    exact physicalTreeData_multiplier A (fun _ : Unit => fun _ _ _ => 0) j h w q

end TiltedIsing.Impl.RG.Packet3
