-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryStationarity
public import TiltedIsing.Impl.Sos.SmallLocalityHistoryTranslation
import TiltedIsing.Impl.Sos.SmallLocalityHistoryUniqueness
import TiltedIsing.Impl.Lozenge.GeometryLatticePattern
import TiltedIsing.Impl.Transfer.RootingUniqueLiftBijection

/-! # Complete SOS histories under the physical Gibbs atom translation -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private theorem occupiedCubeConfiguration_translate (v : Cube) (S : Square → ℤ) :
    occupiedCubeConfiguration (physicalHmsosTranslate (-v) S) =
      sosLocalitySpinShift v (occupiedCubeConfiguration S) := by
  funext c
  rcases c with ⟨x,y,k⟩
  simp only [occupiedCubeConfiguration, physicalHmsosTranslate, sosLocalitySpinShift,
    Prod.fst_neg, Prod.snd_neg, Prod.add_def, sub_neg_eq_add]
  apply Bool.decide_congr
  omega

private theorem historyRebase_states {n a b : ℕ+} {φ ψ : PeriodicTorusSurface n a b}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1} (e : φ = ψ)
    (h : twoStepHistory n a b φ hφ) :
    (sosLocalityHistoryRebase (hψ := hψ) e h).intermediate = h.intermediate ∧
      (sosLocalityHistoryRebase (hψ := hψ) e h).finalSurface = h.finalSurface := by
  cases e
  exact ⟨rfl, rfl⟩

/-- Translating an actual diagonal Gibbs atom translates both complete
periodic sorting stages. The single extra diagonal offset is exactly the
change of representative made by the volume's reference normalization. -/
theorem sosPhysicalDiagonalHistory_spatialShift {n a b : ℕ+} (v : Cube)
    (p : SosPhysicalDiagonalHistory n a b) :
    let e := sosPhysicalDiagonalHistoryEquiv n a b
    let p' := e.symm (physicalSosDiagonalTranslate (-v) (e p))
    ∃ k : ℤ, let u := v - (k,k,k)
      ∃ hφ : sosLocalitySurfaceShift u (sosPhysicalImageReference p.1) =
          sosPhysicalImageReference p'.1,
        sosLocalityHistoryRebase hφ (sosLocalityHistoryShift u p.2) = p'.2 := by
  intro e p'
  let S := (sosPhysicalMatchingFiberOfHistory p.1 p.2).1
  let S' := (sosPhysicalMatchingFiberOfHistory p'.1 p'.2).1
  have hq : (Quotient.mk _ (physicalSosHeightAction (-v) S) : PhysicalSosDiagonalOrbit n a b) =
      Quotient.mk _ S' := (e.apply_symm_apply (physicalSosDiagonalTranslate (-v) (e p))).symm
  obtain ⟨k, hk⟩ := Quotient.exact hq
  let u : Cube := v - (k,k,k)
  have hs : S'.1 = physicalHmsosTranslate (-u) S.1 := by
    have h := congrArg (fun H : PhysicalSosHeightClass n a b => H.1)
      (hk.trans (physicalSosHeightAction_comp (k,k,k) (-v) S))
    have huv : (k,k,k) + -v = -u := by dsimp [u]; abel
    rw [huv] at h
    exact h
  have hstage (i : Fin 3) :
      occupiedCubeConfiguration (physicalSosHistoryHeights S'.1 i) =
        sosLocalitySpinShift u (occupiedCubeConfiguration (physicalSosHistoryHeights S.1 i)) := by
    rw [hs, physicalSosHistoryHeights_translate n a b S.1 S.2]
    exact occupiedCubeConfiguration_translate u _
  have hS := sosPhysicalMatchingFiberOfHistory_spins p.1 p.2
  have hS' := sosPhysicalMatchingFiberOfHistory_spins p'.1 p'.2
  have hφ : sosLocalitySurfaceShift u (sosPhysicalImageReference p.1) =
      sosPhysicalImageReference p'.1 := by
    apply Subtype.ext
    have hbase : occupiedCubeConfiguration (physicalSosHistoryHeights S.1 2) =
        (sosPhysicalImageReference p.1).1 := by
      change occupiedCubeConfiguration (physicalSosFinalHeight S.1) = _
      rw [(sosPhysicalMatchingFiberOfHistory p.1 p.2).property]
      exact (diagonalTilingVolumeLift_t1_fixed n a b p.1.1 p.1.2).symm
    have hbase' : occupiedCubeConfiguration (physicalSosHistoryHeights S'.1 2) =
        (sosPhysicalImageReference p'.1).1 := by
      change occupiedCubeConfiguration (physicalSosFinalHeight S'.1) = _
      rw [(sosPhysicalMatchingFiberOfHistory p'.1 p'.2).property]
      exact (diagonalTilingVolumeLift_t1_fixed n a b p'.1.1 p'.1.2).symm
    exact ((congrArg (sosLocalitySpinShift u) hbase.symm).trans ((hstage 2).symm.trans hbase'))
  refine ⟨k, hφ, ?_⟩
  apply sosSmallLocality_history_eq_of_surfaces_eq
  · rw [(historyRebase_states hφ (sosLocalityHistoryShift u p.2)).1]
    exact (congrArg (sosLocalitySpinShift u) hS.2.symm).trans ((hstage 1).symm.trans hS'.2)
  · rw [(historyRebase_states hφ (sosLocalityHistoryShift u p.2)).2]
    exact (congrArg (sosLocalitySpinShift u) hS.1.symm).trans ((hstage 0).symm.trans hS'.1)

/-- The reference coordinate of the diagonal Gibbs atom is covariant
with the projected translation, independently of the height representative. -/
theorem sosPhysicalDiagonalObservation_reference_shift
    {n a b : ℕ+} {D E : Type*} (f : PhysicalSosDiagonalOrbit n a b → D)
    (g : PhysicalSosDiagonalOrbit n a b → E) (v : Cube)
    (q : PhysicalSosDiagonalOrbit n a b) (e : HexVertex × HexVertex) :
    (sosPhysicalDiagonalObservation g (physicalSosDiagonalTranslate (-v) q)).1 e =
      (sosPhysicalDiagonalObservation f q).1 (translatedEdge (diagProj v) e) := by
  let S := q.out
  let T := (physicalSosDiagonalTranslate (-v) q).out
  have he : (Quotient.mk _ (physicalSosHeightAction (-v) S) :
      PhysicalSosDiagonalOrbit n a b) = Quotient.mk _ T := by
    rw [Quotient.out_eq]
    change (physicalSosDiagonalTranslate (-v) (Quotient.mk _ S)) = _
    rw [Quotient.out_eq]
  obtain ⟨k, hk⟩ := Quotient.exact he
  let w : Cube := v - (k,k,k)
  have hsum : (k,k,k) + -v = -w := by dsimp [w]; abel
  have ht : T.1 = physicalHmsosTranslate (-w) S.1 :=
    congrArg (fun H : PhysicalSosHeightClass n a b => H.1)
      (hk.trans ((physicalSosHeightAction_comp (k,k,k) (-v) S).trans
        (congrArg (fun u => physicalSosHeightAction u S) hsum)))
  have hH := (physicalSosFinalClass S).2
  have hm := rootingT1_surface_conditions n a b
    (physicalSosFinalHeight S.1) (fun z => ⟨(hH.1 z).1, (hH.1 z).2, hH.2 z⟩)
  rw [physicalSosFinal_fixed S] at hm
  let φ : PlanarFootprintReference :=
    ⟨occupiedCubeConfiguration (physicalSosFinalHeight S.1), hm.1, hm.2.1⟩
  have hφ : occupiedCubeConfiguration (physicalSosFinalHeight T.1) =
      (latticeShiftReference w φ).spin := by
    rw [ht, physicalSosFinal_translate S]
    exact occupiedCubeConfiguration_translate w _
  have hw : diagProj w = diagProj v := by
    apply Prod.ext <;> simp only [w, diagProj, Prod.sub_def] <;> omega
  change decide (e ∈ surfacePlaquetteImage
      (occupiedCubeConfiguration (physicalSosFinalHeight T.1))) =
    decide (translatedEdge (diagProj v) e ∈ φ.tiling)
  rw [hφ]
  apply Bool.decide_congr
  have h := latticeShiftReference_tiling w φ (translatedEdge (diagProj v) e)
  rw [hw, translatedEdge_inverse] at h
  exact h

end
end TiltedIsing.Impl.Transfer
end
