-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceivingSampledContacts
import TiltedIsing.Impl.RG.RouteBReferenceReceivingSizes
import TiltedIsing.Impl.Reference.W4MarkedPlaneSize
import TiltedIsing.Impl.Reference.PlaneTrimMassFromSource

/-! # Size and variation on the incoming native probe words -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

/-- At the common native price, the ordinary and restored marked tracks
supply the size, neutrality and spatial clauses of the signed probes. -/
theorem routeB_receivingProbeData_of_comparedTracks
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (κ ρ B : ℝ) (c : Fin 2 → ℂ)
    (hκ : 0 ≤ κ) (hρ : 2 ≤ ρ) (hq : ∀ u : ℤˣ, packet7C3ComplexOutgoingDensity D g 0 u ≠ 0)
    (ordT : ℝ → NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (ordP : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (hOrd : routeB_nativeOrdinaryTrackAt D g κ ρ B ordT ordP j)
    (hMark : ∀ u : ℤˣ, routeB_nativeRestoredTrackAt D g u κ ρ ordP j) :
    let R := ((2 : ℝ)^j)⁻¹
    let σ := infraredScale D.shell j
    let base := nativePositionOrdinaryTrackSeedLabels
    let O := (nativePositionTrackLabels base j).2
    let M (u : ℤˣ) := (routeB_nativeRestoredTrackLabels D u j).2
    let Q (u : ℤˣ) := (packet7C3ComplexOutgoingDensity D g 0 u) •
      routeB_nativeRestoredPlaneTrack D g u ordP j
    let H := nativePositionSumWordLabels (M (-1)) (M 1)
    let L := nativeColumnLabels O H
    let U := nativeColumnWords O H (nativePositionPlaneTrack base D g 1 0 ordP j 0)
      (nativePositionSumWords (Q (-1)) (Q 1) 1)
    let x (u : ℤˣ) := -c (referenceLatticeOrientedFlavor D (if u = 1 then 0 else 1)) /
      packet9InitialDensity D g u
    let a (l : (routeB_nativeRestoredTrackLabels D (-1) j).1 1 ⊕
        (routeB_nativeRestoredTrackLabels D 1 j).1 1) : ℂ := l.elim (fun _ => x (-1)) (fun _ => x 1)
    let Y (l : _) := (a l * (nativeDivisor D g j)⁻¹ ^ (H.degree 1 l / 2)) •
      markedPush (H.degree 1) (U 1) l
    (∀ u l, PlaneFlavourNeutral D ((M u).colors 1 l) ∨
      routeB_nativeRestoredPlaneTrack D g u ordP j 1 l = 0) →
    PlaneLabelSizeData D (H.degree 1) (H.directions 1) Y (2 * σ) ∧
    PlaneLabelSizeData D (O.degree 0) (O.directions 0) (U 0) (2 * σ) ∧
    (∀ l, PlaneFlavourNeutral D (H.colors 1 l) ∨ Y l = 0) ∧
    (∀ m l k, (L.directions m l k).length ≤ 2) ∧
    (∀ m l, (∫⁻ u, referencePlanar_steinerWeight κ (R • u) ∂(U m l).variation) < ⊤) := by
  intro R σ base O M Q H L U x a Y hNeu
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hσ : 0 ≤ 2 * σ := mul_nonneg (by norm_num) (div_nonneg D.shell.dStar.property.le (by positivity))
  have hρ₁ : 1 ≤ ρ := by linarith
  have hρ₀ := zero_lt_one.trans_le hρ₁
  have hCal := routeB_receivingTrack_carry_eq_calibrated D g c j ordP hq
  let weight (w : ℤˣ) := -c (referenceLatticeOrientedFlavor D (if w = 1 then 0 else 1))
  let V (w : ℤˣ) := weight w • routeB_nativeRestoredPlaneTrack D g w ordP j
  let Z := nativePositionSumWords (V (-1)) (V 1)
  have hY : Y = fun l => (nativeDivisor D g j)⁻¹ ^ (H.degree 1 l / 2) •
      markedPush (H.degree 1) (Z 1) l := hCal
  have hOrdMass := hOrd.2.1.trans_lt ENNReal.ofReal_lt_top
  have hMarkMass := routeB_receivingTrack_columnPair_mass_of_tracks D g j κ ρ
    (fun w => packet7C3ComplexOutgoingDensity D g 0 w) ordP hMark
  have hDirs (u : ℤˣ) : ∀ l k, ((M u).directions 1 l k).length ≤ 2 := by
    obtain ⟨_, hDir, _⟩ := hMark u
    exact hDir
  have hOrdDirs : ∀ l k, (O.directions 0 l k).length ≤ 2 :=
    nativePositionTrackLabels_directions_length_le_two base (fun _ _ _ => Nat.zero_le _) j 0
  refine ⟨hY.symm ▸ routeB_receivingTrack_columnPair_size_of_tracks D g j κ ρ weight ordP
    hκ hρ hOrd.1 hMark hσ, routeB_ordinaryReceivingSize_of_mass D (O.degree 0) (O.directions 0) (U 0)
      hκ hρ₁ hR hσ (O.positive 0) hOrdDirs hOrdMass, ?_, ?_, ?_⟩
  · intro l
    rw [hY]
    rcases l with l | l
    · rcases hNeu (-1) l with h | h
      · exact Or.inl h
      · right
        change (nativeDivisor D g j)⁻¹ ^ ((M (-1)).degree 1 l / 2) •
          (weight (-1) • routeB_nativeRestoredPlaneTrack D g (-1) ordP j 1 l).map
          (fermionRestrict ((M (-1)).degree 1 l) 1) = 0
        rw [h, smul_zero, VectorMeasure.map_zero, smul_zero]
    · rcases hNeu 1 l with h | h
      · exact Or.inl h
      · right
        change (nativeDivisor D g j)⁻¹ ^ ((M 1).degree 1 l / 2) •
          (weight 1 • routeB_nativeRestoredPlaneTrack D g 1 ordP j 1 l).map
          (fermionRestrict ((M 1).degree 1 l) 1) = 0
        rw [h, smul_zero, VectorMeasure.map_zero, smul_zero]
  · intro m
    fin_cases m
    · exact hOrdDirs
    · rintro (l | l) k
      · exact hDirs (-1) l k
      · exact hDirs 1 l k
  · intro m
    fin_cases m
    · exact scaledSteinerMass_lt_top_of_planeFamilyMass (O.degree 0) (O.directions 0)
        (U 0) κ ρ R R hκ hρ₀ hR (O.positive 0) hOrdMass.ne
    · exact markedFamilyMass_steiner_lt_top (H.degree 1) κ ρ R R hρ₀ hR (H.directions 1)
        (U 1) hMarkMass.ne

end TiltedIsing.Impl.Reference.Packet7R1
