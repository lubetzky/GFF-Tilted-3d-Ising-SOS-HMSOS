-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSelectedPoint
public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalShell
public import TiltedIsing.Impl.RG.GeneralFamilyMovingChartPhysicalJets
import TiltedIsing.Impl.RG.CoefficientRgSmallOuterComplexShellJets
import TiltedIsing.Impl.RG.CoefficientRgScaledRemainderJets
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRescaledGram
import TiltedIsing.Impl.RG.InfraredAdaptedCutoffRemainderBounds
import TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey
import Mathlib.Tactic

/-! # One correction and first-shell reserve before choosing the outer scale -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Weak51
open TiltedIsing.Impl.Reference.GMT17NativeShell (unitProfile)
open scoped ContDiff

private theorem selectedShell_zero_ratio (D : AdaptedInfraredCutoffData) (w : Fin 2) (q : ℝ × ℝ) :
    criticalComplexShells D 0 false 0 w q = adaptedInfraredShellMultiplier D 0 w q := by
  simp only [criticalComplexShells, Pi.zero_apply, Nat.zero_sub,
    criticalComplexCumulativeNormalization, jetWickAdaptedRunningMultiplier, zero_mul, add_zero,
    div_one, one_mul, Bool.false_eq_true, ite_false, add_sub_cancel]
  unfold adaptedInfraredShellMultiplier
  split_ifs with h
  · rfl
  · rw [not_ne_iff.mp h, div_zero]

private theorem selectedShell_contDiff {g : ℝ × ℝ → ℂ} {s : ℝ} (hs : 0 < s)
    (h : ContDiff ℝ ∞ (shellRescaledMultiplier g s)) : ContDiff ℝ ∞ g := by
  have he : g = fun q => (s : ℂ)⁻¹ * shellRescaledMultiplier g s (s⁻¹ • q) := by
    funext q
    simp [shellRescaledMultiplier, smul_smul, hs.ne']
  rw [he]
  exact contDiff_const.mul (h.comp (contDiff_id.const_smul _))

/-- The actual first correction and native shell have positive common
line, point and Gram reserves on every chart below the same outer cap.
All seven numerical constants precede the chosen chart and its scale. -/
theorem vacuumPlanar_selectedShells_of_supportBound (B : ℝ) (hB : 0 < B) :
    ∃ cap κ Cint Cgram Cpoint Cint' Cgram' Cpoint' : ℝ,
      0 < cap ∧ 0 < κ ∧ 0 < Cint ∧ 0 < Cgram ∧ 0 < Cpoint ∧
      0 < Cint' ∧ 0 < Cgram' ∧ 0 < Cpoint' ∧
      ∀ (w : LiquidHoneycombWeights) (F : DressedDispersionSourceFastFamily),
        F.source.chart = kasteleynFamilyChart w →
        firstStepFamilyMovingSupportConstant F.source ≤ B → F.s₀.val ≤ cap →
        ∀ (z : DressedSourceParameter F.s₀.val F.bStar) (O : AdaptedInfraredCutoffData),
          S2PhysicalChart F z O →
          let s := infraredScale O.shell 0
          let N := movingNativeChart O
          let gc := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
          let g := sourceRGShellPairing N (adaptedInfraredShellMultiplier (physicalNativeShellChart N) 0)
          Nonempty (JetKernelTreeShellControl gc κ s Cint Cgram) ∧
          Nonempty (JetKernelTreeShellControl g κ (s/2) Cint' Cgram') ∧
          (∀ l m : JetLeg × (ℤ × ℤ), ‖gc.value l m‖ * jetKernelOneStepLineWeight κ s (l.2-m.2) ≤
            Cpoint * s ^ (1+(l.1.2.order+m.1.2.order))) ∧
          (∀ l m : JetLeg × (ℤ × ℤ), ‖g.value l m‖ * jetKernelOneStepLineWeight κ (s/2) (l.2-m.2) ≤
            Cpoint' * (s/2) ^ (1+(l.1.2.order+m.1.2.order))) := by
  obtain ⟨I, M, S, A, R, E, Q, hI, hM, hS, hA, hR, hE, hQ, hphysical⟩ :=
    movingNativeCorrection_physicalJets_of_supportBound B hB
  let Index := {j : (w : LiquidHoneycombWeights) ×
      (F : DressedDispersionSourceFastFamily) ×
      DressedSourceParameter F.s₀.val F.bStar × AdaptedInfraredCutoffData //
    j.2.1.source.chart = kasteleynFamilyChart j.1 ∧
    firstStepFamilyMovingSupportConstant j.2.1.source ≤ B ∧ j.2.1.s₀.val ≤ S ∧
    S2PhysicalChart j.2.1 j.2.2.1 j.2.2.2}
  let O (i : Index) := i.val.2.2.2
  let D (i : Index) := physicalNativeShellChart (movingNativeChart (O i))
  have hchart (i : Index) := hphysical i.val.1 i.val.2.1 i.property.1 i.property.2.1
    i.property.2.2.1 i.val.2.2.1 (O i) i.property.2.2.2
  have hs₀ (i : Index) : infraredScale (O i).shell 0 = i.val.2.1.s₀.val := by
    simp only [infraredScale, pow_zero, div_one]
    exact congrArg Subtype.val i.property.2.2.2.1
  have hs₁ (i : Index) : infraredScale (D i).shell 0 = infraredScale (O i).shell 0 / 2 := by
    simp [infraredScale, D, physicalNativeShellChart, movingNativeChart, movingNativeScale]
  have hDisp (i : Index) (n : ℕ) (q : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ (n+2) (D i).shell.D q‖ ≤
        E * (Q / (D i).shell.dStar.val)^n * (Nat.factorial (n+2) : ℝ)^2 := by
    have hs := (O i).shell.dStar.property
    refine ((hchart i).2.2.1 n q).trans ?_
    change E * (Q / (O i).shell.dStar.val)^n * (Nat.factorial (n+2) : ℝ)^2 ≤
      E * (Q / ((O i).shell.dStar.val / 2))^n * (Nat.factorial (n+2) : ℝ)^2
    gcongr
    linarith
  obtain ⟨E',Q',hE',hQ',hRem⟩ := coefficientRgRescaledRemainder_uniform_of_scaledHigherDerivatives
    (fun i => (D i).shell) hE hQ (by positivity : 0 ≤ 2*max I 1) hDisp
  obtain ⟨η,t,A',R',hη,_,ht,hA',hR',hNative⟩ :=
    coefficientRgSmallOuterComplexShell_uniformJets D unitProfile
      TiltedIsing.Impl.Reference.GMT17Native.unitProfile_gevrey (fun _ => rfl)
      hM hI hE' hQ' (fun i => (hchart i).2.1) (fun i => (hchart i).1) hRem
  obtain ⟨κc,Cint,Cgram,hκc,hCi,hCg,hc⟩ :=
    coefficientRgShellPairing_uniform_of_rescaledJets I S A R hI hS hA hR
  obtain ⟨κn,Cint',Cgram',hκn,hNi,hNg,hn⟩ :=
    coefficientRgShellPairing_uniform_of_rescaledJets I S A' R' hI hS hA' hR'
  obtain ⟨κcp,Cpoint,hκcp,hCp,hcp⟩ := vacuumPlanar_selectedPoint_of_rescaledJets I A R hI hA hR
  obtain ⟨κnp,Cpoint',hκnp,hNp,hnp⟩ := vacuumPlanar_selectedPoint_of_rescaledJets I A' R' hI hA' hR'
  let κ := min (min κc κn) (min κcp κnp)
  have hκ : 0 < κ := lt_min (lt_min hκc hκn) (lt_min hκcp hκnp)
  refine ⟨min S t, κ, Cint,Cgram,Cpoint,Cint',Cgram',Cpoint', lt_min hS ht, hκ,
    hCi,hCg,hCp,hNi,hNg,hNp,?_⟩
  intro w F hw hsupport hsize z O' hO s N gc g
  let i : Index := ⟨⟨w,F,z,O'⟩,hw,hsupport,hsize.trans (min_le_left _ _),hO⟩
  let G := movingNativeCorrectionSymbol (O i)
  let G' := adaptedInfraredShellMultiplier (D i) 0
  have hs : 0 < s := div_pos O'.shell.dStar.property (by positivity)
  have hsize' : infraredScale (D i).shell 0 ≤ S := by
    rw [hs₁ i, hs₀ i]
    exact (half_le_self F.s₀.property.le).trans i.property.2.2.1
  have hμ : ‖(infraredScale (D i).shell 0 : ℂ)‖ ≤ t := by
    have hpos : 0 < infraredScale (D i).shell 0 :=
      div_pos (D i).shell.dStar.property (by positivity)
    rw [Complex.norm_real, Real.norm_of_nonneg hpos.le, hs₁ i, hs₀ i]
    exact (half_le_self F.s₀.property.le).trans (hsize.trans (min_le_right _ _))
  have hNativeJets (w : Fin 2) :
      ContDiff ℝ ∞ (shellRescaledMultiplier (G' w) (infraredScale (D i).shell 0)) ∧
      ShellRescaledGevreyJets (G' w) (infraredScale (D i).shell 0) A' R' := by
    have he : shellRescaledMultiplier (G' w) (infraredScale (D i).shell 0) =
        coefficientRgComplexRescaledRunningShell (D i) 0 w 0 (infraredScale (D i).shell 0 : ℂ) := by
      change shellRescaledMultiplier (adaptedInfraredShellMultiplier (D i) 0 w)
        (infraredScale (D i).shell 0) = _
      rw [← funext (selectedShell_zero_ratio (D i) w)]
      simpa only [Bool.false_eq_true, ite_false, Pi.zero_apply,
        Nat.zero_sub, criticalComplexCumulativeNormalization, div_one] using
        coefficientRgComplexShells_rescaled (D i) 0 false 0 w
    exact ⟨he.symm ▸ (hNative i 0 w 0 _ (by simpa using hη.le) hμ).1.1,
      by unfold ShellRescaledGevreyJets; rw [he]
         exact (hNative i 0 w 0 _ (by simpa using hη.le) hμ).1.2⟩
  have hG' (w : Fin 2) : ContDiff ℝ ∞ (G' w) :=
    selectedShell_contDiff (div_pos (D i).shell.dStar.property (by positivity)) (hNativeJets w).1
  have hsup' (w : Fin 2) : Function.support (G' w) ⊆ adaptedInfraredMomentumAnnulus (D i) 0 :=
    fun q hq => by
      by_contra hn
      exact hq (adaptedInfraredShellMultiplier_eq_zero_of_not_mem_annulus (D i) 0 w q hn)
  have hInv := (hchart i).1
  have hGc (w : Fin 2) := (movingNativeCorrection_regular (O i) w)
  obtain ⟨Gc⟩ := hc (O i) 0 G hInv ((hs₀ i).trans_le i.property.2.2.1)
    (fun w => (hGc w).1) (fun w => (hGc w).2) (hchart i).2.2.2
  obtain ⟨Gn⟩ := hn (D i) 0 G' hInv hsize' hG' hsup' (fun w => (hNativeJets w).2)
  have hGn : JetKernelTreeShellControl g κn (s/2) Cint' Cgram' := by
    rw [← hs₁ i]
    exact Gn
  refine ⟨⟨Gc.shrinkSpatialExponent hκ.le ((min_le_left _ _).trans (min_le_left _ _))⟩,
    ⟨hGn.shrinkSpatialExponent hκ.le ((min_le_left _ _).trans (min_le_right _ _))⟩, ?_, ?_⟩
  · intro l m
    refine le_trans ?_ (hcp (O i) 0 G hInv (fun w => (hGc w).1) (fun w => (hGc w).2)
      (hchart i).2.2.2 l m)
    unfold jetKernelOneStepLineWeight
    gcongr
    exact (min_le_right _ _).trans (min_le_left _ _)
  · intro l m
    have h := hnp (D i) 0 G' hInv hG' hsup' (fun w => (hNativeJets w).2) l m
    rw [hs₁ i] at h
    change ‖g.value l m‖ * jetKernelOneStepLineWeight κnp (s/2) (l.2-m.2) ≤ _ at h
    have hk : κ ≤ κnp := (min_le_right _ _).trans (min_le_right _ _)
    have hw : jetKernelOneStepLineWeight κ (s/2) (l.2-m.2) ≤
        jetKernelOneStepLineWeight κnp (s/2) (l.2-m.2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg _))
    exact (mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans h

end TiltedIsing.Impl.RG.Packet3

