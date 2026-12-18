-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2Endpoint
import TiltedIsing.Impl.RG.CoefficientRgPhysicalS2Symmetry
import TiltedIsing.Impl.RG.CoefficientRgUniformSmallOuterComplexShell
import TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey
import Mathlib.Tactic

/-! # Reference slope in the physical kinetic direction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51
open TiltedIsing.Impl.Reference.GMT17NativeShell (unitProfile)

/-- Both flavor slopes of the pure-quartic reference action are given
by the same causal scalar on the supplied prefix. The proof uses the
rotation and flavor reflection of the convergent reference series. -/
theorem physicalT2_referenceCommonSlope_of_shellBounds {κ₀ c₁ cΓ : ℝ}
    (hκ₀ : 0 < κ₀) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) :
    ∃ r > 0, ∀ (A : AdaptedInfraredCutoffData) (j : ℕ)
      (quartic ratio : Fin (j+1) → ℂ) (ε : ℝ), 0 ≤ ε → ε ≤ r →
      (∀ k, ‖quartic k‖ ≤ ε) → (∀ k, ‖ratio k‖ ≤ 1/96) →
      let D := physicalNativeShellChart A
      let z := physicalT2ExtendPrefix ratio
      let l := physicalT2ExtendPrefix quartic
      let U := criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory l)
        (.zero D.shell.p) z true j
      (∀ k ≤ j, SourceRGShellBounds D k κ₀ c₁ cΓ (criticalComplexShells D z true k)) →
      ∀ w a, (U.localReadout (infraredScale D.shell (j+1))).slope w a =
        physicalT2ReferenceScalar A j quartic ratio * linearDispersion A.shell w (jetMomentumBasis a)
    := by
  obtain ⟨κ,ρ,r,hκ,hρ,hr,hPhase⟩ :=
    criticalComplexCanonicalUnrescaled_referenceSymbolPhases hκ₀ hc₁ hcΓ
  refine ⟨r,hr,?_⟩
  intro A j quartic ratio ε hε hεr hQ hR D z l U hS
  have hq (k : ℕ) (hk : k ≤ j) : ‖l k‖ ≤ ε := by
    simpa only [l, physicalT2ExtendPrefix, dif_pos hk] using hQ ⟨k,Nat.lt_succ_of_le hk⟩
  have hz (k : ℕ) (hk : k ≤ j) : ‖z k‖ ≤ 1/96 := by
    simpa only [z, physicalT2ExtendPrefix, dif_pos hk] using hR ⟨k,Nat.lt_succ_of_le hk⟩
  obtain ⟨hf,hrot,hreflect⟩ := hPhase D l z j ε hε hεr hq hz hS
  obtain ⟨c,hc⟩ := hf.referenceCommonSlope_of_symbolPhases hκ hρ hrot hreflect
  have hunit : linearDispersion A.shell 0 (jetMomentumBasis 0) ≠ 0 := (physicalSlopeUnit A).ne_zero
  have hc' : physicalT2ReferenceScalar A j quartic ratio = c := by
    change (U.localReadout (infraredScale D.shell (j+1))).slope 0 0 /
      linearDispersion A.shell 0 (jetMomentumBasis 0) = c
    have hs : (U.localReadout (infraredScale D.shell (j+1))).slope 0 0 =
        c * linearDispersion A.shell 0 (jetMomentumBasis 0) := hc 0 0
    rw [hs, mul_div_cancel_right₀ _ hunit]
  intro w a
  rw [hc']
  exact hc w a

/-- The linear reference uses the same native profile and the same
incoming ratios, with curvature removed at the propagator. The
uniform complex-history estimate supplies the reference branch. -/
theorem physicalT2_referenceShell_of_member (support : ℝ) (hsupport : 0 < support) :
    ∃ S η κ c₁ cΓ : ℝ, 0 < S ∧ 0 < η ∧ 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
          ∀ (i : W.weights) (y : DressedSourceParameter s.val b) (j : ℕ) (h : Hist j),
            (∀ k, ‖(h k).2‖ ≤ η) →
            let A := movingNativeChart (P.O i y)
            let D := physicalNativeShellChart A
            SourceRGShellBounds D j κ c₁ cΓ ((physicalKernelChart A true).mult j h)
    := by
  obtain ⟨I,M,S,_,_,E,Q,hI,hM,hS,_,_,hE,hQ,hjets⟩ :=
    movingNativeCorrection_physicalJets_of_supportBound support hsupport
  let Index := {x : (w : LiquidHoneycombWeights) × (F : DressedDispersionSourceFastFamily) ×
      DressedSourceParameter F.s₀.val F.bStar × AdaptedInfraredCutoffData //
    x.2.1.source.chart = kasteleynFamilyChart x.1 ∧
    firstStepFamilyMovingSupportConstant x.2.1.source ≤ support ∧ x.2.1.s₀.val ≤ S ∧
    S2PhysicalChart x.2.1 x.2.2.1 x.2.2.2}
  let O (i : Index) := i.val.2.2.2
  let D (i : Index) := physicalNativeShellChart (movingNativeChart (O i))
  have hchart (i : Index) := hjets i.val.1 i.val.2.1 i.property.1 i.property.2.1
    i.property.2.2.1 i.val.2.2.1 (O i) i.property.2.2.2
  have hScale (i : Index) : (D i).shell.dStar.val = (O i).shell.dStar.val / 2 := rfl
  have hDisp (i : Index) (n : ℕ) (q : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ (n+2) (D i).shell.D q‖ ≤
        E * (Q / (D i).shell.dStar.val)^n * (Nat.factorial (n+2) : ℝ)^2 := by
    have hs := (O i).shell.dStar.property
    refine ((hchart i).2.2.1 n q).trans ?_
    rw [hScale]
    gcongr
    linarith
  obtain ⟨η,S₁,κ,c₁,cΓ,_,hη,hS₁,hκ,hc₁,hcΓ,_,hb⟩ :=
    coefficientRgSmallOuterComplexShells_uniform_of_scaledHigherDerivatives D unitProfile
      TiltedIsing.Impl.Reference.GMT17Native.unitProfile_gevrey (fun _ => rfl)
      hM hI hE hQ (fun i => (hchart i).2.1) (fun i => (hchart i).1) hDisp
  refine ⟨min S S₁,η,κ,c₁,cΓ,lt_min hS hS₁,hη,hκ,hc₁,hcΓ,?_⟩
  intro W s b P hs i y j h hh A D'
  let t : Index := ⟨⟨i.val,P.fast i,y,P.O i y⟩,rfl,(P.support_eq i).le,
    hs.trans (min_le_left _ _), P.chart i y⟩
  have houter : (O t).shell.dStar.val = s.val := congrArg Subtype.val (P.chart i y).1
  have hscale : (D t).shell.dStar.val ≤ S₁ := by
    rw [hScale,houter]
    exact (show s.val/2 ≤ s.val by linarith [s.property]).trans (hs.trans (min_le_right _ _))
  have hratio (k : ℕ) : ‖physicalShellRatio h k‖ ≤ η := by
    by_cases hk : k ≤ j
    · simpa only [physicalShellRatio, dif_pos hk] using hh ⟨k, Nat.lt_succ_of_le hk⟩
    · simp [physicalShellRatio,hk,hη.le]
  exact (hb t hscale _ hratio j).2.1

end TiltedIsing.Impl.RG.Packet3
