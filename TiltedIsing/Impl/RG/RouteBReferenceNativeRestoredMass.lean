-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeContactSuccessor
public import TiltedIsing.Impl.Reference.PlaneShiftBoundaryLabels
public import TiltedIsing.Impl.Reference.NativeSeedTrimmedMass
import TiltedIsing.Impl.Reference.PositionContactVariation

/-! # Comparison mass after restoring the local native source -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

universe u

private theorem nativePositionSum_familyMassAt
    {I J : Fin 2 → Type u} {A : NativePositionWordLabels I} {B : NativePositionWordLabels J}
    (m : Fin 2) (T κ ρ R : ℝ)
    (U V : NativePositionWords A) (X Y : NativePositionWords B) :
    let L := nativePositionSumWordLabels A B
    nativeJetFamilyMassAt (L.degree m) T κ ρ R R (L.directions m)
      (nativePositionSumWords U X m - nativePositionSumWords V Y m) =
      nativeJetFamilyMassAt (A.degree m) T κ ρ R R (A.directions m) (U m - V m) +
      nativeJetFamilyMassAt (B.degree m) T κ ρ R R (B.directions m) (X m - Y m) := by
  intro L
  by_cases hT : 0 < R*T
  · simp only [nativeJetFamilyMassAt, dite_eq_left hT, nativeJetFamilyMass]
    rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
    rfl
  · simp only [nativeJetFamilyMassAt, dite_eq_right hT, add_zero]

private theorem nativePositionSum_planeMass_lt_top
    {I J : Fin 2 → Type u} {A : NativePositionWordLabels I} {B : NativePositionWordLabels J}
    (m : Fin 2) (κ ρ R : ℝ) (U : NativePositionWords A) (V : NativePositionWords B)
    (hU : nativeJetPlaneFamilyMass (A.degree m) κ ρ R R (A.directions m) (U m) < ⊤)
    (hV : nativeJetPlaneFamilyMass (B.degree m) κ ρ R R (B.directions m) (V m) < ⊤) :
    let L := nativePositionSumWordLabels A B
    nativeJetPlaneFamilyMass (L.degree m) κ ρ R R (L.directions m)
      (nativePositionSumWords U V m) < ⊤ := by
  intro L
  unfold nativeJetPlaneFamilyMass at *
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
  exact ENNReal.add_lt_top.mpr ⟨hU, hV⟩

private theorem nativeMarkedSeedAtom_massAt_tendsto
    {I : Fin 2 → Type u} (A : NativePositionWordLabels I) (χ : Bool)
    (T : ℝ → ℝ) (κ ρ R : ℝ) (a : ℝ → ℂ) (b : ℂ) (h : Tendsto a atTop (𝓝 b)) :
    let L := nativeSeedLabels A χ
    let V (d : ℂ) := nativeSeedWords A χ 0 d
    Tendsto (fun t => nativeJetFamilyMassAt (L.degree 1) (T t) κ ρ R R (L.directions 1)
      (V (a t) 1 - V b 1)) atTop (𝓝 0) := by
  intro L V
  let w := ENNReal.ofReal (nativeJetContactWeight 1 ρ R (fun _ : Fin 2 => []))
  have hBound : Tendsto (fun t => w * ‖a t - b‖ₑ) atTop (𝓝 0) := by
    have hh := (h.sub_const b).enorm
    simpa only [sub_self, enorm_zero, mul_zero] using
      ENNReal.Tendsto.const_mul hh (Or.inr (ENNReal.ofReal_ne_top (r := _)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBound
    (fun _ => bot_le) fun t => ?_
  by_cases hT : 0 < R*T t
  · rw [nativeJetFamilyMassAt, dite_eq_left hT]
    letI : Fact (0 < R*T t) := ⟨hT⟩
    have hmass := nativePositionContactAtoms_torus_differenceMass_eq L 1 (T t) κ ρ R
      (fun _ _ => a t) (fun _ _ => b)
    change nativeJetFamilyMass (L.degree 1) (T t) κ ρ R R (L.directions 1)
      (V (a t) 1 - V b 1) = _ at hmass
    rw [hmass]
    letI : Unique (nativeSeedIndex (I 0) 1) := inferInstanceAs (Unique PUnit)
    rw [tsum_fintype, Finset.sum_eq_single (default : nativeSeedIndex (I 0) 1)]
    · exact le_rfl
    · intro i _ hi
      exact (hi (Subsingleton.elim _ _)).elim
    · simp
  · rw [nativeJetFamilyMassAt, dite_eq_right hT]
    exact bot_le

/-- The centered comparison and the outgoing density limit give the
weighted comparison of the full native marked successor. -/
theorem routeB_nativeRestoredMass_of_centered_and_density
    {I : Fin 2 → Type u} (A : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ)
    (κ ρ R : ℝ) (U : ℝ → NativePositionWords A) (V : NativePositionWords A)
    (hV : nativeJetPlaneFamilyMass (A.degree 1) κ ρ R R (A.directions 1) (V 1) < ⊤)
    (h : Tendsto (fun t => nativeJetFamilyMassAt (A.degree 1) (packet7InitialRadius D/2*t)
      κ ρ R R (A.directions 1) (U t 1 - V 1)) atTop (𝓝 0))
    (hDensity : Tendsto (fun t : ℝ => nativeFiniteDensity D g w t (j+1)) atTop
      (𝓝 (packet7C3ComplexDensity D g (j+1) w))) :
    let χ := decide (w = 1)
    let B := nativeSeedLabels A χ
    let L := nativePositionSumWordLabels A B
    let atom (d : ℂ) := nativeSeedWords A χ 0 (d * nativeSourceUnitAtomAmplitude D g (j+1))
    let X (t : ℝ) := nativePositionSumWords (U t) (atom (nativeFiniteDensity D g w t (j+1)))
    let Y := nativePositionSumWords V (atom (packet7C3ComplexDensity D g (j+1) w))
    nativeJetPlaneFamilyMass (L.degree 1) κ ρ R R (L.directions 1) (Y 1) < ⊤ ∧
    Tendsto (fun t => nativeJetFamilyMassAt (L.degree 1) (packet7InitialRadius D/2*t)
      κ ρ R R (L.directions 1) (X t 1 - Y 1)) atTop (𝓝 0) := by
  intro χ B L atom X Y
  have hAtom := nativeMarkedSeedAtom_massAt_tendsto A χ (fun t => packet7InitialRadius D/2*t)
    κ ρ R _ _ (hDensity.mul_const (nativeSourceUnitAtomAmplitude D g (j+1)))
  letI : Unique (nativeSeedIndex (I 0) 1) := inferInstanceAs (Unique PUnit)
  refine ⟨nativePositionSum_planeMass_lt_top 1 κ ρ R V _ hV ?_, ?_⟩
  · exact nativePositionContactAtoms_plane_mass_lt_top B (fun _ _ =>
      packet7C3ComplexDensity D g (j+1) w * nativeSourceUnitAtomAmplitude D g (j+1)) 1 κ ρ R
  · have hBoth := h.add hAtom
    rw [add_zero] at hBoth
    refine hBoth.congr fun t => ?_
    exact (nativePositionSum_familyMassAt 1 (packet7InitialRadius D/2*t) κ ρ R (U t) V _ _).symm

end TiltedIsing.Impl.Reference.Packet7R1
