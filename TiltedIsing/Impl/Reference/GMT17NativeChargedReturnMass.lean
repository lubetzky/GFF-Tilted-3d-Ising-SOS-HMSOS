-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeRootedTransport
public import TiltedIsing.Impl.Reference.GMT17NativeSpatialWeight
public import TiltedIsing.Impl.Reference.GMT17NativeChargedConnected
import all TiltedIsing.Impl.Reference.GMT17NativeMajoranaDoubling
import all TiltedIsing.Impl.Reference.GMT17NativeChargedWick
import all TiltedIsing.Impl.Reference.GMT17NativeChargedConnected
import Mathlib.Tactic

/-! # The native external projection followed by the next charged lift

One outgoing black coordinate gives two copies of the same native
site and flavor. The outgoing white coordinate is killed. Hence the
projection and re-lift cost two per leg with no change of spatial weight.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

private noncomputable def chargeReturn (n : ℕ) :
    GeneratorSpace (2 * pairCount n) →ₗ[ℂ] GeneratorSpace (2 * pairCount n) :=
  ((duplicateMajorana (2 * pairCount n)).comp (slowCoordinates (pairCount n))).comp
    (nativeChargedExternalReturn (pairCount n))

private theorem chargeReturn_single (n : ℕ) (i : Fin (2 * (2 * pairCount n))) :
    chargeReturn n (Pi.single i 1) =
      if genBlack i then blackVector (genSite i) + whiteVector (genSite i) else 0 := by
  rw [← fastVector_eq i]
  by_cases hi : genBlack i
  · rw [ite_eq_left hi, ite_eq_left hi]
    simp only [chargeReturn, nativeChargedExternalReturn, LinearMap.comp_apply,
      blackCoordinates_black]
    rw [← Pi.basisFun_apply, Module.Basis.constr_basis, slowCoordinates_slow, duplicateMajorana_single]
  · rw [ite_eq_right hi, ite_eq_right hi]
    simp only [chargeReturn, nativeChargedExternalReturn, LinearMap.comp_apply,
      blackCoordinates_white, map_zero]

/-- The black charged copy of a native site and flavor. -/
@[expose] def retainedChargedSlot {d : ℕ} (i : Fin d) : Fin (2 * d) := i.castLE (by omega)
private def whiteSlot {d : ℕ} (i : Fin d) : Fin (2 * d) := ⟨d + i.val, by omega⟩

private theorem genSite_retainedChargedSlot {d : ℕ} (i : Fin d) : genSite (retainedChargedSlot i) = i := by
  simp [genSite, retainedChargedSlot, i.isLt]

private theorem genSite_whiteSlot {d : ℕ} (i : Fin d) : genSite (whiteSlot i) = i := by
  apply Fin.ext
  simp [genSite, whiteSlot]

private theorem retainedChargedSlot_genSite {d : ℕ} (i : Fin (2 * d)) (hi : genBlack i) :
    retainedChargedSlot (genSite i) = i := by
  have h : i.val < d := of_decide_eq_true hi
  apply Fin.ext
  simp [genSite, retainedChargedSlot, h]

private theorem chargeReturn_entry_ne_zero (n : ℕ) {i j : Fin (2 * (2 * pairCount n))}
    (h : chargeReturn n (Pi.single i 1) j ≠ 0) :
    i = retainedChargedSlot (genSite j) := by
  classical
  by_cases hi : genBlack i
  · rw [chargeReturn_single, ite_eq_left hi] at h
    change ((Pi.single (retainedChargedSlot (genSite i)) 1 +
      Pi.single (whiteSlot (genSite i)) 1 : Fin (2 * (2 * pairCount n)) → ℂ) j) ≠ 0 at h
    have hs : genSite j = genSite i := by
      contrapose! h
      have hb : j ≠ retainedChargedSlot (genSite i) := fun hh => h (by rw [hh, genSite_retainedChargedSlot])
      have hw : j ≠ whiteSlot (genSite i) := fun hh => h (by rw [hh, genSite_whiteSlot])
      simp [hb, hw]
    rw [hs, retainedChargedSlot_genSite i hi]
  · exact (h (by simp [chargeReturn_single, hi])).elim

private theorem chargeReturn_column (n : ℕ) (i : Fin (2 * (2 * pairCount n))) :
    ∑ j, ‖chargeReturn n (Pi.single i 1) j‖ ≤ 2 := by
  by_cases hi : genBlack i
  · rw [chargeReturn_single, ite_eq_left hi]
    calc
      _ ≤ ∑ j, (‖blackVector (genSite i) j‖ + ‖whiteVector (genSite i) j‖) :=
        Finset.sum_le_sum fun j _ => norm_add_le _ _
      _ = _ := by
        norm_num [Finset.sum_add_distrib, blackVector, whiteVector, Pi.single_apply, apply_ite Norm.norm]
  · simp [chargeReturn_single, hi]

/-- The charged return and subsequent re-lift preserve the pinned spatial
moment, with the input degree weight doubled. The retained input anchor is
the black copy of the output anchor's site and native flavor. -/
theorem nativeChargedInput_return_mass_le (n : ℕ) {R : ℝ} (hR : 1 ≤ R)
    (g : Fin (2 * (2 * pairCount n))) (V : Algebra (2 * pairCount n)) :
    rootedSpatialMass (nativeGeneratorPosition n) g R
      (nativeChargedInput n (ExteriorAlgebra.map (nativeChargedExternalReturn (pairCount n)) V)) ≤
    rootedSpatialMass (nativeGeneratorPosition n) (retainedChargedSlot (genSite g)) (2 * R) V := by
  classical
  have hmap : nativeChargedInput n
      (ExteriorAlgebra.map (nativeChargedExternalReturn (pairCount n)) V) =
      ExteriorAlgebra.map (chargeReturn n) V :=
    AlgHom.congr_fun (ExteriorAlgebra.map_comp_map _ _) V
  rw [hmap]
  refine (rootedSpatialMass_map_le _ _ _ hR (by norm_num) (chargeReturn_column n)
    (fun i j hij => ?_) V).trans ?_
  · have h := chargeReturn_entry_ne_zero n hij
    simp only [nativeGeneratorPosition, h, genSite_retainedChargedSlot]
  · rw [Finset.sum_eq_single (retainedChargedSlot (genSite g))]
    · split_ifs
      · unfold rootedSpatialMass
        exact Finset.sum_nonneg fun S _ => by
          split_ifs
          · exact mul_nonneg (norm_nonneg _)
              (mul_nonneg (pow_nonneg (by positivity) _) (supportDiameterWeight_nonneg _ _))
          · exact le_rfl
      · exact le_rfl
    · intro i _ hi
      exact ite_eq_left (by
        by_contra h
        exact hi (chargeReturn_entry_ne_zero n h))
    · simp

end TiltedIsing.Impl.Reference.GMT17Native
