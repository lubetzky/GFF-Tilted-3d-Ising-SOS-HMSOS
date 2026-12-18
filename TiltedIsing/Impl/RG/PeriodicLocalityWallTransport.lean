-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityTubePeriods

/-! # Transport of the actual wall-cover pieces

See the proof of Lemma 4.10 [`lem:periodic-locality`]: arbitrary chosen transverse representatives may differ
by a period. The row is translated by that period, so its length and
projected tube are unaffected.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
attribute [local instance] Classical.propDecidable
local instance g101PeriodicLocalityWallTransportEq1 (n Θ₁ Θ₂ : ℕ+) : DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _

/-- The active-wall test is intrinsic to quotient endpoints. -/
theorem footprintWallActive_quotient {n Θ₁ Θ₂ : ℕ+}
    (S : Finset (TransverseTorus n Θ₁ Θ₂)) (v : TransverseTorus n Θ₁ Θ₂) (d : Fin 2) :
    footprintWallActive S v d ↔
      v + QuotientAddGroup.mk (if d = 0 then (1, 0) else (0, 1)) ∈ S := by
  unfold footprintWallActive
  have hn : sortingNeighbor (footprintSquareLift v) d =
      footprintSquareLift v + (if d = 0 then (1, 0) else (0, 1)) := by
    fin_cases d <;> rfl
  rw [hn, QuotientAddGroup.mk_add, footprintSquareLift_mk]

/-- Active walls are preserved by the common quotient-column translation. -/
theorem footprintWallActive_intrinsicShift {n Θ₁ Θ₂ : ℕ+} (K : ℤ)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (v : TransverseTorus n Θ₁ Θ₂) (d : Fin 2) :
    footprintWallActive
        (periodicFootprintNeighborhood n Θ₁ Θ₂ (periodicLocalitySupportTranslation K D))
        (periodicLocalityColumnTranslation K v) d ↔
      footprintWallActive (periodicFootprintNeighborhood n Θ₁ Θ₂ D) v d := by
  rw [footprintWallActive_quotient, footprintWallActive_quotient,
    periodicFootprintNeighborhood_translate]
  rw [← periodicLocalityColumnTranslation_add]
  constructor
  · intro hh
    obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hh
    have hwe := (periodicLocalityColumnTranslation K).injective he
    simpa only [hwe] using hw
  · intro hh
    exact Finset.mem_image.mpr ⟨_, hh, rfl⟩

/-- Chosen representatives of translated columns differ from the intrinsic
representative by a prescribed transverse period. -/
theorem footprintSquareLift_intrinsicShift_period {n Θ₁ Θ₂ : ℕ+}
    (K : ℤ) (v : TransverseTorus n Θ₁ Θ₂) :
    ∃ p : HexCoord,
      footprintSquareLift (periodicLocalityColumnTranslation K v) =
        (footprintSquareLift v + (K, K)) + transversePeriods n Θ₁ Θ₂ p := by
  let x := footprintSquareLift v
  let y := footprintSquareLift (periodicLocalityColumnTranslation K v)
  have hq : QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂) y =
      QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂) (x + (K, K)) := by
    rw [QuotientAddGroup.mk_add]
    simp only [x, y, footprintSquareLift_mk]
    rfl
  obtain ⟨p, hp⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hq
  refine ⟨p, ?_⟩
  change y = (x + (K, K)) + transversePeriods n Θ₁ Θ₂ p
  rw [hp]
  abel

/-- Local height recovery transports every active complete wall, with exactly
one possible physical period caused by the chosen transverse representative. -/
theorem periodicReference_wallRow_chosenLift {n Θ₁ Θ₂ : ℕ+}
    (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂) (K : ℤ)
    (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (hheight : ∀ x,
      QuotientAddGroup.mk x ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D →
      ψ.height (x + (K, K)) = φ.height x + K)
    (v : TransverseTorus n Θ₁ Θ₂)
    (hv : v ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D) (d : Fin 2)
    (ha : footprintWallActive (periodicFootprintNeighborhood n Θ₁ Θ₂ D) v d) :
    ∃ p : HexCoord,
      ψ.wallRow (footprintSquareLift (periodicLocalityColumnTranslation K v)) d =
        translatedRow (diagonalPeriods n Θ₁ Θ₂ p) (φ.wallRow (footprintSquareLift v) d) := by
  obtain ⟨p, hp⟩ := footprintSquareLift_intrinsicShift_period K v
  refine ⟨p, ?_⟩
  rw [hp, periodicReference_wallRow_period]
  congr 1
  apply periodicReference_wallRow_intrinsicShift
  · apply hheight
    simpa only [footprintSquareLift_mk] using hv
  · exact hheight _ ha

/-- The chosen-lift wall correspondence preserves its actual projected tube. -/
theorem periodicReference_wallTube_chosenLift {n Θ₁ Θ₂ : ℕ+}
    (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂) (K : ℤ)
    (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (hheight : ∀ x,
      QuotientAddGroup.mk x ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D →
      ψ.height (x + (K, K)) = φ.height x + K)
    (v : TransverseTorus n Θ₁ Θ₂)
    (hv : v ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D) (d : Fin 2)
    (ha : footprintWallActive (periodicFootprintNeighborhood n Θ₁ Θ₂ D) v d) (R : ℝ) :
    projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage ψ.spin)
        (ψ.wallRow (footprintSquareLift (periodicLocalityColumnTranslation K v)) d) R =
      projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage ψ.spin)
        (φ.wallRow (footprintSquareLift v) d) R := by
  obtain ⟨p, hp⟩ := periodicReference_wallRow_chosenLift φ ψ K D hheight v hv d ha
  rw [hp, projectedTube_translatePeriod]

end
end TiltedIsing.Impl.RG
