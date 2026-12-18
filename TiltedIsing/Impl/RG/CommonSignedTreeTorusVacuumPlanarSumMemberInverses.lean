-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMemberScale
import Mathlib.Tactic

/-! # Spatial inverse reserves on both cutoffs of a supplied member -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Lozenge Transfer Weak51
open scoped Matrix

/-- The reduced row bound, determinant and entry estimates at both cutoffs,
with the same Fourier band as the exterior-kernel calculation. -/
@[expose] def VacuumPlanarMemberInverseReserves
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) (Mline : ℝ) : Prop :=
  ∀ j w : Fin 2,
    let C := vacuumPlanarSectionDiagonal O j w
    let G := physicalTorusUVLocalCorrection P O j w
    let f (x : Pt) := shellInverseFourierInterpolation
      (fun q => C q * vacuumPlanarSectionJet P w q) (rgIntegerDisplacement x)
    let c (x : Pt) := shellInverseFourierInterpolation C (rgIntegerDisplacement x)
    (∀ q, 1 + C q * vacuumPlanarSectionJet P w q ≠ 0) ∧
    (∀ q, G q ≠ 0 → ‖O.shell.p w‖ + ‖q‖ < Real.pi) ∧
    Summable (fun x => ‖f x‖) ∧ (∑' x, ‖f x‖) ≤ 1/2 ∧
    (∀ x, ‖c x‖ ≤ Mline) ∧
    (∀ x : Pt, ‖shellInverseFourierInterpolation G (rgIntegerDisplacement x)‖ ≤ Mline) ∧
    ∀ V : Finset Pt,
      (1 + Matrix.of (fun x y : V => f (x.val-y.val))).det ≠ 0 ∧
      ∀ x y : V, ‖((1 + Matrix.of (fun x y : V => f (x.val-y.val)))⁻¹ *ᵥ
        (fun k : V => c (k.val-y.val))) x‖ ≤ 2*Mline

/-- The additional scale cap needed for Fourier nonvanishing and the
absorbed entries is chosen from the common support and a positive pressure
bound. It can be intersected with the activity scale cap before selection. -/
theorem vacuumPlanar_memberInverseReserves_of_supportBound
    (support p : ℝ) (hSupport : 0 < support) (hp : 0 < p) :
    ∃ cap > (0 : ℝ), ∀ (D : FirstStepFamilyConstants) (s : {x : ℝ // 0 < x}), s.val ≤ cap →
      ∀ (w : LiquidHoneycombWeights) (F : DressedDispersionSourceFastFamily)
        (z : DressedSourceParameter F.s₀.val F.bStar) (O : AdaptedInfraredCutoffData)
        (K : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) D) (d : ℝ),
        F.source.chart = kasteleynFamilyChart w →
        firstStepFamilyMovingSupportConstant F.source ≤ support →
        firstStepFamilyMovingSupportConstant F.source * F.s₀.val ≤ d →
        d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi →
        F.s₀ = s → S2PhysicalChart F z O →
        (∀ x, K.covariance.kernel z x = dressedSourceFastSpatialMatrixElement F z x) →
        ∀ (ε : ConditionalRGDegreeParameter) (κ ρ δ Ci Cg Cp Ci' Cg' Cp' : ℝ),
          0 ≤ κ → 0 ≤ Cp → 0 ≤ Cp' →
          VacuumPlanarMemberScaleCaps ε s.val F.bStar ρ δ Ci Cg Ci' Cg' Cp' →
          VacuumPlanarSelectedShellBudgets O κ Ci Cg Cp Ci' Cg' Cp' →
          VacuumPlanarMemberInverseReserves (sourceFastSetup F z) O (Cp+Cp'+p/320) := by
  obtain ⟨capM, hcapM, hM⟩ := vacuumPlanarAbsorbedChartMass_of_supportBound support p hSupport hp
  obtain ⟨capF, _, hcapF, _, hF⟩ := physicalVacuumPlanarSection_uniform_of_supportBound support hSupport
  refine ⟨min capM capF, lt_min hcapM hcapF, ?_⟩
  intro D s hs w F z O K d hchart hsup hscale hband hFs hO hK ε κ ρ δ Ci Cg Cp Ci' Cg' Cp' hκ
    hCp hCp' hCaps hShell j v
  obtain ⟨m, _, hm, hm', _, hM'⟩ := hM D s (hs.trans (min_le_left _ _))
  have hmass := (hM' w F z O K hchart hsup hFs hO hK).2.1 j v
  have hOuter : O.shell.dStar.val = s.val := congrArg Subtype.val (hO.1.trans hFs)
  have hInfrared : infraredScale O.shell 0 = s.val := by
    simpa only [infraredScale, pow_zero, div_one] using hOuter
  have hP : (sourceFastSetup F z).s0.val = s.val := congrArg Subtype.val hFs
  have hy : ‖(sourceFastSetup F z).y‖ ≤ s.val := by
    change ‖z.val‖ ≤ s.val
    rw [← hFs]
    exact (vacuumPlanar_memberParameter_norm_le z.val).trans
      (z.property.trans (mul_le_of_le_one_left F.s₀.property.le hCaps.parameter))
  obtain ⟨⟨Gc⟩, ⟨Gn⟩, hc, hn⟩ := hShell
  rw [hInfrared] at Gc Gn hc hn
  obtain ⟨hrow, hrowmass, hdet⟩ := vacuumPlanar_selectedInverseRows_of_controls
    (sourceFastSetup F z) O s.val κ Ci Cg Ci' Cg' hP hy Gc Gn hCaps.inverseRows j v
  obtain ⟨hb, hentries⟩ := vacuumPlanar_selectedInverseEntries_of_controls
    (sourceFastSetup F z) O hκ s.property hCaps.scale hCp hCp' hc hn j v hrow hrowmass
  have hFsize : F.s₀.val ≤ capF := by rw [hFs]; exact hs.trans (min_le_right _ _)
  have hne := (hF w F hchart hsup hFsize z O hO).1 j v
  have hadd : Cp + Cp' ≤ Cp + Cp' + p/320 :=
    le_add_of_nonneg_right (div_nonneg hp.le (by norm_num))
  refine ⟨hne, vacuumPlanar_selectedExteriorBand F z O hO w d hchart hscale hband j v,
    hrow, hrowmass, fun x => (hb x).trans hadd, ?_, fun V => ⟨hdet V, ?_⟩⟩
  · intro x
    exact (vacuumPlanar_selectedAbsorbedEntries_le_of_fourierMass F z O j v
      hmass (rgIntegerDisplacement x)).trans
        (hm'.trans (le_add_of_nonneg_left (add_nonneg hCp hCp')))
  · intro x y
    exact (hentries V x y).trans (mul_le_mul_of_nonneg_left hadd (by norm_num))

end TiltedIsing.Impl.RG.Packet3

