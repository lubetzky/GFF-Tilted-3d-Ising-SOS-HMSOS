-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensitySelectedSeedMarkedRep
public import TiltedIsing.Impl.RG.DensityTransferUnit
import all TiltedIsing.Impl.Reference.FreeInsertion
import TiltedIsing.Impl.Reference.FreeRun
import all TiltedIsing.Impl.Reference.NativeUVPositiveRead
import TiltedIsing.Impl.RG.FirstSourcesRepeatedInputs
import TiltedIsing.Impl.RG.UVPhysicalPlaneWave
import Mathlib.Tactic

/-! # The free part of a moving UV density seed -/

public section

open Finset Metric
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock

private theorem wick_external_generators {m : ℕ} (C : Fin m → ℂ)
    (i k : Fin (4*m)) (hi : InPhiBlock i) (hk : InPhiBlock k) (hik : i ≠ k) :
    partialWick C (gen i * gen k) = gen i * gen k := by
  have hForward (a b : Fin (4*m)) (ha : InPhiBlock a) (hb : InPhiBlock b) (hab : a < b) :
      partialWick C (gen a * gen b) = gen a * gen b := by
    have hne (j : Fin m) (p : Bool) (u : Fin (4*m)) (hu : InPhiBlock u) : xiIdx j p ≠ u := by
      intro h
      subst u
      exact notInPhi j p hu
    have hc : XiPairClosed ({a,b} : Finset (Fin (4*m))) := by
      intro j
      simp [hne j false a ha, hne j false b hb, hne j true a ha, hne j true b hb]
    have hs : xiPairs ({a,b} : Finset (Fin (4*m))) = ∅ := by
      ext j
      simp [xiPairs, hne j false a ha, hne j false b hb]
    rw [← basis_pair hab, partialWick, Module.Basis.constr_basis, ite_eq_left hc, hs,
      prod_empty, one_smul, filter_eq_self.mpr]
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact ha
    · rw [mem_singleton.mp hu]
      exact hb
  rcases lt_or_gt_of_ne hik with h | h
  · exact hForward i k hi hk h
  · rw [gen_anticomm i k, map_neg, hForward k i hk hi h]

private theorem restrictedFreeInsertion_movingPair (b c L : ℝ) (C : Fin (irDim b L) → ℂ)
    (a d : ℤ × ℤ) (w : ℤˣ) (ha : a ∈ irModes b L) (hd : d ∈ irModes b L) :
    restrictedFreeInsertion b c L C (phiMode b L true a w * phiMode b L false d w) =
      phiMode c L true a w * phiMode c L false d w := by
  by_cases had : a = d
  · subst d
    exact restrictedFreeInsertion_phiMode b c L C a w ha
  let i := irEquiv b L (⟨a,ha⟩,w)
  let k := irEquiv b L (⟨d,hd⟩,w)
  have hik : i ≠ k := fun h =>
    had (congrArg (fun t : IRPair b L => t.1.val) ((irEquiv b L).injective h))
  have hmode₁ : phiMode b L true a w = phi true i := by rw [phiMode, dite_eq_left ha]
  have hmode₂ : phiMode b L false d w = phi false k := by rw [phiMode, dite_eq_left hd]
  have hExt : partialWick C (phi true i * phi false k) = phi true i * phi false k := by
    exact wick_external_generators C _ _ (inPhi i true) (inPhi k false) (by simp [phiIdx_inj])
  have hWick : partialWick C (substitute (phi true i * phi false k)) =
      phi true i * phi false k := by
    rw [map_mul, fieldAddition, fieldAddition, mul_add, add_mul, add_mul,
      map_add, map_add, map_add, hExt, wick_external_internal,
      show xi true i * phi false k = -(phi false k * xi true i) from gen_anticomm _ _,
      show xi true i * xi false k = -(xi false k * xi true i) from gen_anticomm _ _,
      map_neg, wick_external_internal, map_neg, partialWick_xi_pair, ite_eq_right hik.symm]
    simp
  simp only [restrictedFreeInsertion, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    logInsertionLinear_apply, hmode₁, hmode₂, hWick]
  rw [← hmode₁, ← hmode₂, map_mul, restrict_phiMode b c L a w true ha,
    restrict_phiMode b c L d w false hd, logInsertion_one]
  simp [scalarPart_mul, scalarPart_phiMode]

private theorem restrictedFreeInsertion_transferSum (b c L : ℝ)
    (C : Fin (irDim b L) → ℂ) (χ : (ℤ × ℤ) → ℝ) (w : ℤˣ) (n : ℤ × ℤ)
    (hsub : irModes c L ⊆ irModes b L) (hχ : ∀ a ∈ irModes c L, χ a = 1) :
    let Q := restrictedFreeInsertion b c L C
    (∑ a ∈ irModes b L, ∑ d ∈ irModes b L,
      Q (if d-a = n ∧ χ a ≠ 0 ∧ χ d ≠ 0 then phiMode b L true a w * phiMode b L false d w else 0)) =
      ∑ a ∈ irModes c L, phiMode c L true a w * phiMode c L false (a+n) w := by
  classical
  intro Q
  rw [← sum_subset hsub (f := fun a => ∑ d ∈ irModes b L,
    Q (if d-a = n ∧ χ a ≠ 0 ∧ χ d ≠ 0 then
        phiMode b L true a w * phiMode b L false d w else 0))]
  · apply sum_congr rfl
    intro a ha
    rw [← sum_subset hsub (f := fun d =>
      Q (if d-a = n ∧ χ a ≠ 0 ∧ χ d ≠ 0 then
        phiMode b L true a w * phiMode b L false d w else 0))]
    · by_cases hd : a+n ∈ irModes c L
      · rw [sum_eq_single_of_mem (a+n) hd]
        · rw [ite_eq_left ⟨by abel, by simp [hχ a ha], by simp [hχ (a+n) hd]⟩]
          exact restrictedFreeInsertion_movingPair b c L _ a (a+n) w (hsub ha) (hsub hd)
        · intro d _ hd'
          rw [ite_eq_right (fun h => hd' ((sub_eq_iff_eq_add.mp h.1).trans (add_comm n a))),
            map_zero]
      · have hz : phiMode c L false (a+n) w = 0 := by simp [phiMode, hd]
        rw [hz, mul_zero]
        apply sum_eq_zero
        intro d hd'
        have hne : ¬ (d-a = n ∧ χ a ≠ 0 ∧ χ d ≠ 0) := by
          intro h
          have he := (sub_eq_iff_eq_add.mp h.1).trans (add_comm n a)
          exact hd (he ▸ hd')
        rw [ite_eq_right hne, map_zero]
    · intro d hd hdc
      split_ifs
      · have hz : phiMode c L false d w = 0 := by simp [phiMode, hdc]
        rw [show Q _ = _ from restrictedFreeInsertion_movingPair b c L _ a d w (hsub ha) hd,
          hz, mul_zero]
      · exact map_zero _
  · intro a ha hac
    apply sum_eq_zero
    intro d hd
    split_ifs
    · have hz : phiMode c L true a w = 0 := by simp [phiMode, hac]
      rw [show Q _ = _ from restrictedFreeInsertion_movingPair b c L _ a d w ha hd, hz, zero_mul]
    · exact map_zero _

private theorem freeTransferInsertion_eq_restricted (D : AdaptedInfraredCutoffData)
    (w : ℤˣ) (L : ℝ) (N : ℤ) (n : ℤ × ℤ) :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    nativeUVCalibratedTransferInsertion D 0 w L N n =
      restrictedFreeInsertion (gmt20NativeUVRadius N) c L
        (gmt20NativeUVCovariance P packet7C3UVProfile c L N)
        (gmt20NativeProfileInsertion P packet7C3UVProfile L N
          (packet8UVPlaneWave L w (packet8UVTransfer D L n))) := by
  intro P c
  have hExp : expTrunc (substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian 0 L N)) =
      1 := by
    simp only [gmt20NativeUVVertex, zero_div, zero_smul, map_zero, expTrunc_zero]
  have hW : gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian 0 L N = 1 := by
    rw [gmt20NativeUVWeight, hExp, partialWick_one, map_one]
  unfold nativeUVCalibratedTransferInsertion
  dsimp only
  rw [packet7C3ComplexOutgoingDensity_zero_coupling, inv_one, one_smul, hW, hExp, one_mul]
  simp only [restrictedFreeInsertion, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    logInsertionLinear_apply, P, c]

private theorem freeTransferPlaneWave_modes (D : AdaptedInfraredCutoffData)
    (w : ℤˣ) {L : ℝ} (hL : 0 < L) (N : ℤ) (n : ℤ × ℤ) :
    let b := gmt20NativeUVRadius N
    let P := packet7C3Parameters D
    let χ := packet7C3UVProfile.cutoff P L N
    gmt20NativeProfileInsertion P packet7C3UVProfile L N
        (packet8UVPlaneWave L w (packet8UVTransfer D L n)) =
      ((L : ℂ)^2)⁻¹ • (∑ a ∈ irModes b L, ∑ d ∈ irModes b L,
        if d-a = n ∧ χ a ≠ 0 ∧ χ d ≠ 0 then phiMode b L true a w * phiMode b L false d w else 0) := by
  intro b P χ
  rw [packet9UV_planeWaveInsertion_eq_densityMode D hL, packet7C3_bareField_eq_one,
    Complex.ofReal_one, div_one, packet7C3WardDensityMode, smul_smul]
  have he : (L : ℂ)^2 * ((L : ℂ)^4)⁻¹ = ((L : ℂ)^2)⁻¹ := by
    have hL₀ : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    field_simp
  rw [he]

/-- Above the receiving cutoff, the free calibrated plane wave is the
native local unit at its actual transfer. -/
theorem nativeUVCalibratedTransferInsertion_free_eq_unit
    (D : AdaptedInfraredCutoffData) (w : ℤˣ) {L : ℝ} (hL : 0 < L)
    {N : ℤ} (hN : packet7InitialRadius D ≤ (2 : ℝ)^N) (n : ℤ × ℤ) :
    nativeUVCalibratedTransferInsertion D 0 w L N n = nativeSourceUnitAtTransfer D 0 w L 0 n := by
  classical
  let P := packet7C3Parameters D
  let b := gmt20NativeUVRadius N
  let c := packet7InitialRadius D
  let χ := packet7C3UVProfile.cutoff P L N
  let Q := restrictedFreeInsertion b c L (gmt20NativeUVCovariance P packet7C3UVProfile c L N)
  have hc : 0 < c := packet7InitialRadius_pos D
  have hsub : irModes c L ⊆ irModes b L := by
    intro a ha
    have hb : c ≤ b := by
      dsimp [b, gmt20NativeUVRadius]
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      linarith [lt_of_lt_of_le hc hN]
    by_contra hn
    exact (not_lt_of_ge (hb.trans (le_planeNorm_of_not_mem_irModes (hc.trans_le hb) hL hn)))
      (mem_filter.mp ha).2
  have hχ (a : ℤ × ℤ) (ha : a ∈ irModes c L) : χ a = 1 := by
    unfold χ GMT20NativeUVProfile.cutoff
    rw [modeMomentum, chartInv_chart]
    apply packet7C3UVProfile.eq_one
    rw [zpow_neg, inv_mul_le_iff₀ (by positivity : 0 < (2 : ℝ)^N), mul_one]
    exact (mem_filter.mp ha).2.le.trans hN
  rw [freeTransferInsertion_eq_restricted D w L N n, freeTransferPlaneWave_modes D w hL N n]
  change Q _ = _
  simp only [map_smul, map_sum]
  rw [restrictedFreeInsertion_transferSum b c L _ χ w n hsub hχ,
    nativeSourceUnitAtTransfer, nativeDivisor_zero_coupling, one_mul]

/-- The zeroth order removed from the calibrated series is the local free
transfer unit on every nonempty exterior coordinate. -/
theorem nativeUVRawOrder_zero_eq_transfer_unit
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {L : ℝ} (hL : 0 < L)
    {N : ℤ} (hN : packet7InitialRadius D ≤ (2 : ℝ)^N) (n : ℤ × ℤ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius D) L))) (hu : u.Nonempty) :
    nativeUVRawOrder D g L N 0 (fun _ : Fin 1 => w)
        (fun _ k => if k = n then 1 else 0) u =
      (basis _).coord u (nativeSourceUnitAtTransfer D 0 w L 0 n) := by
  let A (k : ℤ × ℤ) : ℂ := if k = n then 1 else 0
  have hFree (r : ℕ) : nativeUVRawOrder D 0 L N (r+1)
      (fun _ : Fin 1 => w) (fun _ => A) u = 0 := by
    unfold nativeUVRawOrder
    dsimp only
    rw [← firstSourceCumulantMultilinear_gaussian]
    rw [MultilinearMap.map_coord_zero _ ((0 : Fin (r+1)).castAdd 1)]
    · simp
    · simp only [Fin.addCases_left, gmt20NativeUVVertex, zero_div, zero_smul, map_zero]
  have hVac : ∀ t ∈ closedBall (0 : ℂ) (3/2 : ℝ),
      scalarPart (gmt20NativeUVWeight (packet7C3Parameters D) packet7C3UVProfile
        (packet7InitialRadius D) packet7Gaussian (t*0) L N) ≠ 0 := by
    intro t _
    simp [gmt20NativeUVWeight, gmt20NativeUVVertex, expTrunc_zero, partialWick_one, scalarPart_one]
  have h := nativeUVCalibratedTransferInsertion_coord_hasSum_orders_of_vacuum D 0 w hL N n u hu hVac
  have ht := (hasSum_nat_add_iff' 1).mpr h
  simp only [packet7C3ComplexOutgoingDensity_zero_coupling, inv_one, one_mul, Finset.range_one,
    Finset.sum_singleton, nativeUVCalibratedTransferInsertion_free_eq_unit D w hL hN] at ht
  have htail : (fun r : ℕ => nativeUVRawOrder D 0 L N (r+1)
      (fun _ : Fin 1 => w) (fun _ => A) u) = fun _ => 0 := funext hFree
  rw [htail] at ht
  rw [nativeUVRawOrder_zeroOrder D g L N w]
  exact (sub_eq_zero.mp (ht.unique hasSum_zero)).symm

end TiltedIsing.Impl.Reference.Packet7R1
