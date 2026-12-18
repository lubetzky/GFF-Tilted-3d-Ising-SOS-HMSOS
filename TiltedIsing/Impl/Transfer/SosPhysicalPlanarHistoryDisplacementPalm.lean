-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalLocalLimitComponentSize
public import TiltedIsing.Impl.Transfer.SosPhysicalHistoryLaw
public import TiltedIsing.Impl.Transfer.SosPhysicalLocalLimitPalm
public import TiltedIsing.Impl.Transfer.SosPhysicalLocalLimitMoments
import TiltedIsing.Impl.Lozenge.GeometryPeriodicConnectivity
import TiltedIsing.Impl.Sos.PlanarHistoryShiftGraph

/-! # The SOS physical displacement event on the diagonal Gibbs atoms -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Interface
open scoped Classical ENNReal
noncomputable section

/-- The physical displacement event at the Palm origin is contained in
the component event at its fixed diagonal triangle (§6.4 [`sec:sos-physical-limit`]).
The quotient history may use a different diagonal translate of the
common physical root. -/
theorem sosPhysicalDisplacementTail_event_le_component
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (β : ℝ), 0 < β → ∃ N : ℕ,
      ∀ (n a b : ℕ+), N ≤ (n : ℕ) →
      ((a : ℝ) / (n : ℝ), (b : ℝ) / (n : ℝ)) ∈ K →
      ∀ (B : SosEnlargedCoefficientScales n a b β) (r s : ℕ),
        1 ≤ r → r ≤ (n : ℕ) → (s : ℝ) ≤ max 1 (δ * r) →
        sosPhysicalTripleMeasure β n a b (sosPhysicalDisplacementTailEvent 0 r) ≤
          (ENNReal.ofReal (physicalSosPalmProbability β n a b))⁻¹ *
            ENNReal.ofReal (sosPhysicalComponentTailProbability B
              (sosLocalityFacePeriodicTile n a b (((0,0,-1), 2), true)).1 s) := by
  obtain ⟨δ, hδ, hsize⟩ := sosPhysicalDisplacement_requiresLargeComponent K hK
  refine ⟨δ, hδ, ?_⟩
  intro β hβ
  obtain ⟨N, hN⟩ := hsize β
  refine ⟨N, ?_⟩
  intro n a b hn hsl B r s hr hrn hs
  let x := (sosLocalityFacePeriodicTile n a b (((0,0,-1), 2), true)).1
  let e := sosPhysicalDiagonalHistoryEquiv n a b
  let obs (q : PhysicalSosDiagonalOrbit n a b) :=
    decide (sosPhysicalComponentTailEvent B (e.symm q).2 x s)
  let E := sosPhysicalDisplacementTailEvent 0 r
  let D : Set (PhysicalPalmDiagonalData Bool) := {u | u.2 = true}
  have hE : MeasurableSet E :=
    sosPhysicalDisplacementMagnitude_measurable 0 (measurableSet_Ici (a := r))
  have hD : MeasurableSet D := measurable_snd (measurableSet_singleton true)
  letI := sosPhysicalDiagonalMeasure_isProbabilityMeasure β hβ obs
  have hprob : ENNReal.ofReal (sosPhysicalComponentTailProbability B x s) =
      sosPhysicalDiagonalMeasure β obs D := by
    rw [sosPhysicalComponentTailProbability_eq_diagonalMeasure hβ]
    change ENNReal.ofReal ((sosPhysicalDiagonalMeasure β obs D).toReal) = _
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  change _ ≤ _ * ENNReal.ofReal (sosPhysicalComponentTailProbability B x s)
  rw [hprob]
  apply sosPhysicalTripleMeasure_event_le_of_palm β hβ obs E hE D hD
  intro S hS
  let P := (physicalSosPalmCommonRoot S).1
  let q : PhysicalSosDiagonalOrbit n a b := Quotient.mk _ P
  let p := e.symm q
  let H := (sosPhysicalMatchingFiberOfHistory p.1 p.2).1
  let φ := sosPhysicalImageReference p.1
  have he : (Quotient.mk _ H : PhysicalSosDiagonalOrbit n a b) = Quotient.mk _ P :=
    e.apply_symm_apply q
  obtain ⟨d, hd⟩ := Quotient.exact he
  let z : ℤ × ℤ := (-d,-d)
  have hP : P.1 = physicalHmsosTranslate (d,d,d) H.1 :=
    congrArg (fun f : PhysicalSosHeightClass n a b => f.1) hd
  have hheight (j : Fin 3) :
      sosPhysicalTripleOfAtom S j 0 = physicalSosHistoryHeights H.1 j z + d := by
    change physicalSosHistoryHeights P.1 j 0 = _
    rw [hP, physicalSosHistoryHeights_translate n a b H.1 H.2]
    simp [physicalHmsosTranslate, z]
  have href : occupiedCubeConfiguration (physicalSosFinalHeight H.1) = φ.1 := by
    change occupiedCubeConfiguration
      (physicalSosFinalHeight (sosPhysicalMatchingFiberOfHistory p.1 p.2).1.1) = _
    rw [(sosPhysicalMatchingFiberOfHistory p.1 p.2).2]
    exact (diagonalTilingVolumeLift_t1_fixed n a b p.1.1 p.1.2).symm
  have hφ : TiltedIsing.columnHeight φ.1 z = physicalSosHistoryHeights H.1 2 z := by
    change TiltedIsing.columnHeight φ.1 z = physicalSosFinalHeight H.1 z
    rw [← href, physicalHmsos_columnHeight_occupied]
  have hsp := sosPhysicalMatchingFiberOfHistory_spins p.1 p.2
  have hH : TiltedIsing.columnHeight p.2.intermediate z = physicalSosHistoryHeights H.1 1 z := by
    rw [← hsp.2, physicalHmsos_columnHeight_occupied]
    simp [physicalSosHistoryHeights, H]
  have hF : TiltedIsing.columnHeight p.2.finalSurface z = physicalSosHistoryHeights H.1 0 z := by
    rw [← hsp.1, physicalHmsos_columnHeight_occupied]
    rfl
  change r ≤ (sosPhysicalTripleOfAtom S 1 0 - sosPhysicalTripleOfAtom S 2 0).natAbs +
    (sosPhysicalTripleOfAtom S 0 0 - sosPhysicalTripleOfAtom S 1 0).natAbs at hS
  simp only [hheight, add_sub_add_right_eq_sub, ← hφ, ← hH, ← hF] at hS
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hrn' : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
  have hlarge : (r : ℝ) ≤ (|sosPhysicalDisplacement₁ φ.1 p.2.intermediate z| : ℝ) +
      |sosPhysicalDisplacement₂ p.2.intermediate p.2.finalSurface z| := by
    unfold sosPhysicalDisplacement₁ sosPhysicalDisplacement₂
    have hcast : (r : ℝ) ≤
        (((TiltedIsing.columnHeight p.2.intermediate z -
            TiltedIsing.columnHeight φ.1 z).natAbs +
          (TiltedIsing.columnHeight p.2.finalSurface z -
            TiltedIsing.columnHeight p.2.intermediate z).natAbs : ℕ) : ℝ) := by
      exact_mod_cast hS
    simpa only [Nat.cast_add, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub] using hcast
  obtain ⟨A, hA, hcard⟩ := hN n a b hn hsl B p.2 z r hrpos hrn' hlarge
  have hz : TiltedIsing.columnHeight φ.1 z = -d := by
    have hz0 : sosPhysicalTripleOfAtom S 2 0 = 0 := (physicalSosPalmCommonRoot S).2
    rw [hheight, ← hφ] at hz0
    omega
  have htile : sosLocalityFacePeriodicTile n a b (columnReferenceFace φ.1 z) =
      sosLocalityFacePeriodicTile n a b (((0,0,-1), 2), true) := by
    unfold columnReferenceFace
    rw [hz]
    change projectPeriodicTile n a b (SosFinitePlanarHistory.faceTile
      (((-d,-d,-d-1), 2), true)) = _
    rw [show (((-d,-d,-d-1), 2), true) =
      sosLocalityFaceShift (-d,-d,-d) (((0,0,-1), 2), true) by
        simp [sosLocalityFaceShift, Prod.add_def]; omega]
    rw [planarHistory_faceTile_diagonalShift]
    rfl
  rw [htile] at hA
  change obs q = true
  apply decide_eq_true_eq.mpr
  have hcardpos : 0 < (sosReconstructionPattern B p.2 A).card := by
    exact Finset.card_pos.mpr ⟨_, hA⟩
  have hcardone : (1 : ℝ) ≤ (sosReconstructionPattern B p.2 A).card := by
    exact_mod_cast hcardpos
  exact ⟨A, (mem_periodicPatternSupport_iff n a b _ x).mpr ⟨_, hA, Or.inl rfl⟩,
    by exact_mod_cast hs.trans (max_le hcardone hcard)⟩

end
end TiltedIsing.Impl.Transfer
end
