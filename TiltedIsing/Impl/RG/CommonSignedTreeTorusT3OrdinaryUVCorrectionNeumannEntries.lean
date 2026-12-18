-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionChainSupport
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTwoChainPhysical
import Mathlib.Tactic

/-! # The compensating kernel at an arbitrary reciprocal link -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Transfer

/-- In black–white order, each finite-section compensator entry agrees
with the original local degree-two child. The equality includes
offsite, off-flavour and unsupported jet entries. -/
theorem physicalT3_windowCompensator_apply_eq_localize
    {m : ℕ} (P : PhysicalDispersionSetup) (p : Fin 2 → ℝ × ℝ)
    (V : Finset Pt) (ix : Fin m ≃ JetLeg × V) (i j : Fin m)
    (hj : (ix j).1.1.val % 2 ≠ 0) :
    vacuumPlanarSpatial_windowCompensator P V ix i j =
      (JetKernel.localize p P.s0.val (coefficientRgCompensatingJet P.y)).value 2
        ![(ix i).1,(ix j).1] ![(ix i).2.val,(ix j).2.val] := by
  let J := vacuumPlanarSpatial_windowCompensator P V ix
  let localJet := JetKernel.localize p P.s0.val (coefficientRgCompensatingJet P.y)
  let b (w : Fin 2) (a : V) := ix.symm ((jetBlackLabel w,JetMultiIndex.zero),a)
  let w (ω : Fin 2) (t : Option (Fin 2)) (a : V) :=
    ix.symm ((jetWhiteLabel ω,t.elim JetMultiIndex.zero JetMultiIndex.unit),a)
  let supported := ∃ (ω : Fin 2) (t : Option (Fin 2)) (a : V), i = b ω a ∧ j = w ω t a
  change J i j = localJet.value 2 ![(ix i).1,(ix j).1] ![(ix i).2.val,(ix j).2.val]
  by_cases hs : supported
  · obtain ⟨ω,t,a,rfl,rfl⟩ := hs
    simpa only [J, b, w, localJet, Equiv.apply_symm_apply] using
      physicalT3_windowCompensator_apply_onsite P p V ix a ω t
  have hJ : J i j = 0 := by
    by_contra hJ
    simp only [J, vacuumPlanarSpatial_windowCompensator, Matrix.sum_apply] at hJ
    obtain ⟨s, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hJ
    obtain ⟨a, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [Matrix.single_apply] at h
    split_ifs at h with hmatch
    · exact hs ⟨s.1,s.2,a,hmatch.1.symm,hmatch.2.symm⟩
    · contradiction
  rw [hJ]
  symm
  by_contra hQ
  let α : Fin 2 → JetLeg := ![(ix i).1,(ix j).1]
  let x : Fin 2 → Pt := ![(ix i).2.val,(ix j).2.val]
  obtain ⟨hx, ω, t, π, hπ⟩ := physicalT3_compensatingJet_support P p α x hQ
  have hb : π 0 = 0 := by
    have h0 := congrFun hπ 0
    change α (π 0) = (jetBlackLabel ω,JetMultiIndex.zero) at h0
    generalize h : π 0 = k at h0 ⊢
    fin_cases k
    · rfl
    · exfalso
      change (ix j).1 = _ at h0
      apply hj
      rw [h0]
      change (2 * ω.val) % 2 = 0
      omega
  have hw : π 1 = 1 := by
    have hne : π 1 ≠ 0 := by
      intro h
      exact (by decide : (1 : Fin 2) ≠ 0) (π.injective (h.trans hb.symm))
    generalize h : π 1 = k at hne ⊢
    fin_cases k
    · exact (hne rfl).elim
    · rfl
  have h0 := congrFun hπ 0
  have h1 := congrFun hπ 1
  simp only [Function.comp_apply, hb] at h0
  simp only [Function.comp_apply, hw] at h1
  change (ix i).1 = (jetBlackLabel ω,JetMultiIndex.zero) at h0
  change (ix j).1 = (jetWhiteLabel ω,t.elim JetMultiIndex.zero JetMultiIndex.unit) at h1
  have hsite : (ix j).2 = (ix i).2 := Subtype.ext (hx 1 0)
  apply hs
  refine ⟨ω,t,(ix i).2,ix.injective ?_,ix.injective ?_⟩
  · change ix i = ix (ix.symm ((jetBlackLabel ω,JetMultiIndex.zero),(ix i).2))
    rw [Equiv.apply_symm_apply]
    exact Prod.ext h0 rfl
  · change ix j = ix (ix.symm ((jetWhiteLabel ω,t.elim JetMultiIndex.zero JetMultiIndex.unit),(ix i).2))
    rw [Equiv.apply_symm_apply]
    exact Prod.ext h1 hsite

end TiltedIsing.Impl.RG.Packet3
