-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialNativeIndex
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialVacuumColors
import Mathlib.Tactic

/-! # Reindex the original native vacuum degrees below a finite cutoff -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Transfer

/-- A canonical native datum with all complete input degrees at most
the indicated cutoff. -/
abbrev VacuumPlanarSpatialNativeBounded (r cut : ℕ) :=
  {d : SourceRGVacuumColorDatum (r+1) // ∀ i, d.degree i+2 ≤ 2*cut}

/-- The exact bounded native datum enumeration by the complete degrees
and balanced colours used in the finite coefficient. -/
@[expose] noncomputable def vacuumPlanarSpatial_nativeBoundedEquiv (r cut : ℕ) :
    (Σ F : Fin (r+1) → Fin cut,
      VacuumPlanarSpatialVacuumColors (fun i => vacuumPlanarSpatial_nativeDegree F i+2)) ≃
        VacuumPlanarSpatialNativeBounded r cut := by
  let S := {f : Fin (r+1) → ℕ // ∀ i, Even (f i+2)}
  let K (f : S) := VacuumPlanarSpatialVacuumColors (fun i => f.val i+2)
  let good (f : S) := ∀ i, f.val i+2 ≤ 2*cut
  let E : (Fin (r+1) → Fin cut) ≃ {f : S // good f} :=
    ((Equiv.piCongrRight fun _ => hmsosSampledShell_completeDegreeEquiv cut).trans
      Equiv.subtypePiEquivPi.symm).trans
      ((Equiv.subtypeEquivRight (fun f => forall_and)).trans
        (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm)
  let D := vacuumPlanarSpatialVacuumDatumEquiv r
  exact (Equiv.sigmaCongrLeft (β := fun f : {f : S // good f} => K f.val) E).trans
    ((Equiv.subtypeSigmaEquiv K good).symm.trans
      (Equiv.subtypeEquiv D.symm (fun x => by
        rcases x with ⟨⟨f,hf⟩,k⟩
        unfold D vacuumPlanarSpatialVacuumDatumEquiv good
        rfl)))

/-- This enumeration returns the same datum as the ordered polynomial. -/
theorem vacuumPlanarSpatial_nativeBoundedEquiv_apply {r cut : ℕ}
    (F : Fin (r+1) → Fin cut)
    (k : VacuumPlanarSpatialVacuumColors (fun i => vacuumPlanarSpatial_nativeDegree F i+2)) :
    (vacuumPlanarSpatial_nativeBoundedEquiv r cut ⟨F,k⟩).val =
      vacuumPlanarSpatial_nativeBoundedDatum F k := by
  unfold vacuumPlanarSpatial_nativeBoundedEquiv vacuumPlanarSpatial_nativeBoundedDatum
  rfl

/-- If a complete input degree lies above the cutoff, the original
signed row vanishes regardless of its history. -/
theorem vacuumPlanarSpatial_nativeRow_eq_zero_of_cutoff
    {r : ℕ} {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (U : SourceWord → Raw) (e : SourceWord) (cut : ℕ)
    (hU : ∀ w n (a : Fin n → JetLeg) (x : Fin n → Pt), n > 2*cut → U w n a x = 0)
    (d : SourceRGVacuumColorDatum (r+1)) (owner : Fin e.length → Fin (r+1))
    (z : BulkVacuumOccurrences d)
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
    (hd : ¬ ∀ i, d.degree i+2 ≤ 2*cut) :
    bulkVacuumBBFRow g U e ⟨r,d,owner,z,h⟩ = 0 := by
  classical
  obtain ⟨i, hi⟩ := not_forall.mp hd
  have hlen : 2*cut < (d.family.words i).length := (d.length i).symm ▸ Nat.lt_of_not_ge hi
  unfold bulkVacuumBBFRow
  dsimp only
  rw [show jetKernelOneStepInputProduct d.family
      (sourceRGRawMaskedInput d.family d.mask (fun i => U (subword e owner i)))
      (jetKernelOneStepOccurrences z (fun i => (Fin.cast d.vacuum i).elim0)
        (fun i => (Fin.cast d.vacuum i).elim0)) = 0 by
    unfold jetKernelOneStepInputProduct
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    unfold sourceRGRawMaskedInput
    split
    · exact hU _ _ _ _ hlen
    · rfl, zero_mul, mul_zero]

end TiltedIsing.Impl.RG.Packet3

