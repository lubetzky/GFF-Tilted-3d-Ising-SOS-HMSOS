-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarPinnedResidual
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldResidualSectionMatrix
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldIncident

/-! # Read a pinned compensator row on the original white grid column -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical Matrix

private theorem uvResidual_whiteColumn_zero
    (P : PhysicalDispersionSetup) (V : Finset Pt) {m : ℕ}
    (ix : Fin m ≃ JetLeg × V) (H : Matrix (Fin m) (Fin m) ℂ)
    (j : Fin m)
    (hj : ∀ (v : V) (w : Fin 2) (d : JetMultiIndex), ix j ≠ ((jetWhiteLabel w,d),v)) :
    let J := vacuumPlanarSpatial_windowCompensator P V ix
    ∀ k, (J - J * H * J) k j = 0 := by
  intro J k
  have hJ (u : Fin m) : J u j = 0 := by
    simp only [J, vacuumPlanarSpatial_windowCompensator, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun v _ => ?_
    rw [Matrix.single_apply, ite_eq_right]
    exact fun h => hj v w.1 (w.2.elim JetMultiIndex.zero JetMultiIndex.unit)
      (by rw [← h.2, Equiv.apply_symm_apply])
  simp only [Matrix.sub_apply, hJ, Matrix.mul_apply, mul_zero, Finset.sum_const_zero, sub_zero]

/-- With the black leg pinned at a specified site, summing the white
section positions and their original jet factors is exactly the
white-column matrix test of the pinned planar modal limit. -/
theorem physicalT3_uvResidualSection_blackPinned_whiteMode_eq_mulVec
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData) (P : PhysicalDispersionSetup)
    (V : Finset Pt) {m : ℕ} (ix : Fin m ≃ JetLeg × V) (u : V) (i : Fin G.modes)
    (H : Matrix (Fin m) (Fin m) ℂ) :
    let Γ := torusFirstStepModePeriodLattice T
    let q := finiteVolumeBBFGridMomentum Γ (G.flavorTwist O) (G.grid i)
    let w := (G.grid i).1
    let b := ix.symm ((jetBlackLabel w, JetMultiIndex.zero),u)
    let J := vacuumPlanarSpatial_windowCompensator P V ix
    let R := J - J * H * J
    let white (k : Fin m) :=
      (vacuumPlanarSpatial_gridEmit G O V ix (whiteVector k)) ⟨G.modes+i.val, by omega⟩
    (∑ v : V, ∑ d : JetMultiIndex,
      R b (ix.symm ((jetWhiteLabel w,d),v)) *
        (jetLegMultiplier (jetWhiteLabel w) d q *
          Complex.exp (Complex.I * (momentumPairing q (rgIntegerDisplacement (-v.val)) : ℂ)))) =
      (R *ᵥ white) b := by
  intro Γ q w b J R white
  let e : V × JetMultiIndex ↪ Fin m :=
    ⟨fun x => ix.symm ((jetWhiteLabel w,x.2),x.1), by
      intro x y h
      have he := ix.symm.injective h
      exact Prod.ext (congrArg Prod.snd he)
        (congrArg (fun j : JetLeg × V => j.1.2) he)⟩
  let f (j : Fin m) := R b j * white j
  have hOutside (j : Fin m) (hj : j ∉ Finset.univ.map e) : f j = 0 := by
    by_cases hW : ∃ (v : V) (a : Fin 2) (d : JetMultiIndex), ix j = ((jetWhiteLabel a,d),v)
    · obtain ⟨v,a,d,h⟩ := hW
      have hJi : j = ix.symm ((jetWhiteLabel a,d),v) := by rw [← h, Equiv.symm_apply_apply]
      have ha : a ≠ w := by
        intro ha
        apply hj
        subst a
        exact Finset.mem_map.mpr ⟨(v,d), Finset.mem_univ _, hJi.symm⟩
      have hValue := vacuumPlanarSpatial_gridEmit_white_jet G O V ix v a i d
      change white (ix.symm ((jetWhiteLabel a,d),v)) = (if a = w then _ else 0) at hValue
      rw [ite_eq_right ha] at hValue
      simp only [f, hJi, hValue, mul_zero]
    · have hZero : R b j = 0 := uvResidual_whiteColumn_zero P V ix H j
        (fun v a d h => hW ⟨v,a,d,h⟩) b
      exact mul_eq_zero.mpr (Or.inl hZero)
  have hRestrict : ∑ j ∈ Finset.univ.map e, f j = ∑ j, f j :=
    Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hOutside j hj)
  change _ = ∑ j, f j
  rw [← hRestrict, Finset.sum_map, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun d _ => ?_
  have hWhite := vacuumPlanarSpatial_gridEmit_white_jet G O V ix v w i d
  change white (ix.symm ((jetWhiteLabel w,d),v)) = (if w = w then _ else 0) at hWhite
  rw [ite_eq_left rfl] at hWhite
  exact congrArg (fun z => R b (ix.symm ((jetWhiteLabel w,d),v)) * z) hWhite.symm

end TiltedIsing.Impl.RG.Packet3
