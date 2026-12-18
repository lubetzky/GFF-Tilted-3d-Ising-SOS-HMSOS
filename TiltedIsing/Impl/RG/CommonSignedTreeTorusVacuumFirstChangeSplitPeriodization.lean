-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumWeightedNativeRows
import Mathlib.Tactic

/-! # Periodization on the common moving vacuum charts -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped ContDiff

/-- At a common sufficiently small outer scale, every lifted pair
has an absolutely convergent image series equal to the original
absorbed covariance entry. The statement includes every representative
of each site, with its original twist phases. -/
theorem physicalVacuumNativeSiteImage_hasSum_of_supportBound
    (B : ℝ) (hB : 0 < B) :
    ∃ cap > 0,
    ∀ (s : {x : ℝ // 0 < x}), s.val ≤ cap →
    ∀ {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
      (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
      (w : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
      (hangle : d ≤ liquidRootAngle₁ w / 4),
      S.family.source.chart = kasteleynFamilyChart w →
      firstStepFamilyMovingSupportConstant S.family.source ≤ B →
      S.family.s₀ = s → S2PhysicalChart S.family S.member O →
      firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ d →
      d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi →
      ∀ (cut : TorusFirstStepCutoff), cut.cutoff = firstParametersCutoff w d hd hangle →
      6*d < ‖liquidRootPlus w - liquidRootMinus w‖ →
      ∀ (r : ℝ), r ≠ 0 → ∀ (j : Fin 2)
        (i k : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) (x z : HexCoord),
      (x : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T i →
      (z : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T k →
      Summable (fun γ => ‖physicalVacuumNativeSiteImage S O j x z γ‖) ∧
        HasSum (physicalVacuumNativeSiteImage S O j x z)
          (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j i k) := by
  obtain ⟨I, M₁, S, _, _, E, Q, hI, hM₁, hS, _, _, hE, hQ, hcharts⟩ :=
    movingNativeCorrection_physicalJets_of_supportBound B hB
  let capD := (1/8 : ℝ) / ((4*E)*(2*I)^2)
  let capJ := (1/16 : ℝ) / (1+4*I)
  let cap := min (min S 1) (min capD capJ)
  have hcap : 0 < cap := lt_min (lt_min hS one_pos) (lt_min (by dsimp [capD]; positivity)
    (by dsimp [capJ]; positivity))
  refine ⟨cap,hcap,?_⟩
  intro s hs
  let X := {x : (w : LiquidHoneycombWeights) ×
      (F : DressedDispersionSourceFastFamily) ×
      DressedSourceParameter F.s₀.val F.bStar × AdaptedInfraredCutoffData //
      x.2.1.source.chart = kasteleynFamilyChart x.1 ∧
      firstStepFamilyMovingSupportConstant x.2.1.source ≤ B ∧
      x.2.1.s₀ = s ∧ S2PhysicalChart x.2.1 x.2.2.1 x.2.2.2}
  let O (i : X) := i.val.2.2.2
  let P (i : X) := sourceFastSetup i.val.2.1 i.val.2.2.1
  have hO (i : X) : S2PhysicalChart i.val.2.1 i.val.2.2.1 (O i) := i.property.2.2.2
  have hscale (i : X) : (O i).shell.dStar = s := (hO i).1.trans i.property.2.2.1
  have hscale' (i : X) : infraredScale (O i).shell 0 = s.val := by
    simp [infraredScale,hscale i]
  have hbase (i : X) := hcharts i.val.1 i.val.2.1 i.property.1 i.property.2.1
    (by rw [i.property.2.2.1]; exact hs.trans ((min_le_left _ _).trans (min_le_left _ _)))
    i.val.2.2.1 (O i) (hO i)
  have hi (i : X) : ‖(O i).A.symm.toContinuousLinearMap‖ ≤ I := (hbase i).1
  have hm (i : X) : ‖(O i).A.toContinuousLinearMap‖ ≤ M₁ := (hbase i).2.1
  have hD (i : X) (n : ℕ) (q : ℝ × ℝ) := (hbase i).2.2.1 n q
  have h2 (i : X) (q : ℝ × ℝ) : ‖iteratedFDeriv ℝ 2 (O i).shell.D q‖ ≤ 4*E := by
    have h := hD i 0 q
    norm_num at h ⊢
    linarith
  have hsmall (i : X) : (O i).shell.dStar.val ≤ 1 ∧
      (4*E) * (2*I)^2 * (O i).shell.dStar.val ≤ 1/8 ∧
      (1+4*I) * (O i).shell.dStar.val ≤ 1/16 := by
    rw [hscale i]
    refine ⟨hs.trans ((min_le_left _ _).trans (min_le_right _ _)), ?_, ?_⟩
    · exact (le_div_iff₀' (by positivity : 0 < (4*E)*(2*I)^2)).mp
        (hs.trans ((min_le_right _ _).trans (min_le_left _ _)))
    · exact (le_div_iff₀' (by positivity : 0 < 1+4*I)).mp
        (hs.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hP (i : X) : (P i).s0 = (O i).shell.dStar := (hO i).1.symm
  have hy (i : X) : physicalChartParameterNorm (P i).y ≤ (O i).shell.dStar.val := by
    rw [congrArg Subtype.val (hO i).1]
    exact i.val.2.2.1.property.trans (mul_le_of_le_one_left i.val.2.1.s₀.property.le
      (i.val.2.1.bStar_small.trans (dressedSourceFastScale_spec i.val.2.1.source).2.2.2.2))
  have hχ (i : X) : (O i).shell.chi = honeycombShellCutoff := by
    rw [funext (hO i).2.2.2.2.2]
    change i.val.2.1.source.chart.chi = _
    rw [i.property.1]
    rfl
  have hseam (i : X) : Real.sqrt 2 * (infraredScale (O i).shell 0 * (2*I)) < Real.pi := by
    rw [hscale', ← hscale i]
    have hsq : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    have hnn : 0 ≤ (O i).shell.dStar.val * (2*I) :=
      mul_nonneg (O i).shell.dStar.property.le (mul_nonneg (by norm_num) hI.le)
    have hq := mul_le_mul_of_nonneg_right hsq hnn
    nlinarith [Real.pi_gt_three, (hsmall i).2.2, (O i).shell.dStar.property]
  have hctrl (i : X) (j w : Fin 2) :=
    physicalTorusUVLocalCorrection_control_of_chartBounds (P i) (O i) (hP i) (hy i)
      I (4*E) hI (by positivity) (hi i) (h2 i) (hsmall i).2.1 (hsmall i).2.2 j w
  have hloc (j : Fin 2) : ∀ i w,
      let R := Real.sqrt 2 * (infraredScale (O i).shell 0 * (2*I))
      let g := physicalTorusUVLocalCorrection (P i) (O i) j w
      R < Real.pi ∧ Continuous g ∧ (∀ q, R < momentumNorm q → g q = 0) ∧
        Summable (fun x : HexCoord => ‖shellInverseFourierInterpolation g (x.1,x.2)‖) := by
    obtain ⟨A,R,hA,hR,hjet⟩ :=
      physicalTorusUVLocalCorrection_uniformJets_of_scaledHigherDerivatives O P honeycombShellCutoff
        honeycombShellCutoff_gevreyTwo hχ honeycombShellCutoff_zero hI hM₁ hE hQ hi hm hP hy hsmall hD j
    obtain ⟨L,a,hL,ha,hlattice⟩ :=
      physicalVacuumLocalCorrection_latticeData_of_rescaledJets O P j I A R hI hA hR hi
        (fun i => by simpa [infraredScale] using (hsmall i).1) hseam
        (fun i w => ⟨(hctrl i j w).1, fun q hq => by
          simpa only [hscale' i,hscale i] using ((hctrl i j w).2.1 hq).2⟩) hjet
    intro i w R₀ g
    have h := hlattice i w
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  intro T G S O' w d hd hangle hW hB' hFs hO' hd₀ hinside cut hcut hsep r hr j i k x z hx hz
  let t : X := ⟨⟨w,S.family,S.member,O'⟩,hW,hB',hFs,hO'⟩
  exact physicalVacuumNativeSiteImage_hasSum_of_localDecay G S O' w d hd hangle hW hd₀ hO'
    hinside cut hcut hsep r hr j (hseam t) i k x z hx hz (fun w => (hloc j t w).2.1)
    (fun w => (hloc j t w).2.2.1) (fun w => (hloc j t w).2.2.2)

end TiltedIsing.Impl.RG.Packet3

