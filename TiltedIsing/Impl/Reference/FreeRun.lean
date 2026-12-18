-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ReceivingInteraction
import Mathlib.Tactic

/-! # The free ordinary trajectory of the native receiving recursion -/

public section

open Filter Finset
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG

private theorem nativeUVWeight_zero (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    (c : ℝ) (v : GMT20NativePotential) (L : ℝ) (N : ℤ) :
    gmt20NativeUVWeight P χ c v 0 L N = 1 := by
  simp [gmt20NativeUVWeight, gmt20NativeUVVertex, expTrunc_zero, partialWick_one]

private theorem nativeUVRestart_zero (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    (c : ℝ) (v : GMT20NativePotential) (L : ℝ) :
    gmt20NativeUVRestart P χ c v 0 L = 0 := by
  unfold gmt20NativeUVRestart
  simp only [nativeUVWeight_zero, logNormalized_one, map_zero, Finsupp.zero_apply,
    tendsto_const_nhds.limUnder_eq, zero_smul, sum_const_zero]

private theorem scalarRatio_zero_potential (P : GMT20Parameters) (c : ℝ) :
    P.scalarRatio (limitLocalValues c (fun _ => 0)) = 0 := by
  have h (L : ℝ) (n : ℤ × ℤ) (w : ℤˣ) : twoPointKernel c L 0 n w = 0 := by
    unfold twoPointKernel pairCoeff
    split_ifs <;> simp
  simp [scalarRatio, limitLocalValues, finiteLocalValues, h, tendsto_const_nhds.limUnder_eq]

private theorem nativeShellInput_free (P : GMT20Parameters) (c L : ℝ) :
    gmt20NativeShellInput P c L 0 0 = 0 := by
  simp [gmt20NativeShellInput, localQuadratic]

/-- Zero bare interaction yields zero ordinary potential on every depth
of the actual UV-removed reference trajectory. -/
theorem gmt20NativePotential_zero_coupling (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    (c : ℝ) (v : GMT20NativePotential) (j : ℕ) :
    gmt20NativePotential P χ c v 0 j = fun _ => 0 := by
  induction j with
  | zero => exact funext (nativeUVRestart_zero P χ c v)
  | succ j ih =>
    funext L
    simp only [gmt20NativePotential, ih, scalarRatio_zero_potential, nativeShellInput_free,
      map_zero, expTrunc_zero, partialWick_one, logNormalized_one]

theorem nativeDivisor_zero_coupling (D : AdaptedInfraredCutoffData) (j : ℕ) :
    nativeDivisor D 0 j = 1 := by
  simp only [nativeDivisor, gmt20NativePotential_zero_coupling, scalarRatio_zero_potential, add_zero]

theorem nativeCarry_zero_coupling (D : AdaptedInfraredCutoffData) (j : ℕ) :
    nativeCarry D j 0 = 1 := by
  simp only [nativeCarry, nativeDivisor_zero_coupling, inv_one]

private theorem nativeTransfer_unit_free (D : AdaptedInfraredCutoffData) (w : ℤˣ)
    (L : ℝ) (j : ℕ) :
    nativeReceivingTransfer D 0 L j (nativeSourceUnit D 0 w L j) =
      nativeSourceUnit D 0 w L (j + 1) := by
  have h := freeWick_nativeSourceUnit D 0 w L j (by simp [nativeDivisor_zero_coupling])
    (by simp [nativeDivisor_zero_coupling])
    ((packet7C3Parameters D).shellCovariance (packet7InitialRadius D) L j 0)
  simp only [nativeDivisor_zero_coupling, inv_one, nativeCarry_zero_coupling, one_smul] at h
  simp only [nativeReceivingTransfer, nativeSourceTransfer, gmt20NativePotential_zero_coupling,
    scalarRatio_zero_potential, nativeShellInput_free, map_zero, expTrunc_zero, partialWick_one,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, one_mul, AlgHom.toLinearMap_apply,
    logInsertionLinear_apply, add_zero, inv_one]
  exact h

/-- Every local birth column on the free trajectory vanishes, including
zero lag. The initial UV remainder is treated independently. -/
theorem nativeBirthColumn_zero_coupling (D : AdaptedInfraredCutoffData) (w : ℤˣ)
    {L : ℝ} (hL : 0 < L) (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (j t : ℕ) :
    nativeBirthColumn D 0 w L j t = 0 := by
  have hunit (k : ℕ) := nativeOutgoingProbe_unit (g := (0 : ℂ)) w hL hn k
    (by simp [nativeDivisor_zero_coupling])
  by_cases h : t = j
  · subst t
    simp only [nativeBirthColumn, ite_true, nativeTransfer_unit_free, hunit,
      nativeCarry_zero_coupling, sub_self]
  · have htrim : nativeReceivingRemainder D 0 w L t (nativeSourceUnit D 0 w L t) = 0 := by
      simp only [nativeReceivingRemainder, trimSourceTransfer, LinearMap.sub_apply,
        LinearMap.comp_apply, LinearMap.smulRight_apply, nativeTransfer_unit_free, hunit,
        one_smul, sub_self]
    simp only [nativeBirthColumn, ite_eq_right h, htrim, map_zero]

private theorem eventually_le_uvScale (c : ℝ) : ∀ᶠ N : ℤ in atTop, c ≤ (2 : ℝ) ^ N := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop c)
  filter_upwards [eventually_ge_atTop (n : ℤ)] with N hN
  apply (hn n le_rfl).trans
  rw [← zpow_natCast]
  exact zpow_le_zpow_right₀ (by norm_num) hN

private theorem nativeFreeUVWeight_insertion (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    {c L : ℝ} (hc : 0 < c) (hL : 0 < L) (w : ℤˣ) {N : ℤ} (hN : c ≤ (2 : ℝ) ^ N) :
    let b := gmt20NativeUVRadius N
    gmt20NativeLogInsertion 1 (gmt20NativeRestrictModes b c L
      (partialWick (gmt20NativeUVCovariance P χ c L N)
        (substitute (gmt20NativeUVInsertion P χ L N w w)))) =
    (P.Z : ℂ)⁻¹ • localQuadratic c L (fun v => if v = w then 1 else 0) (fun _ => (0, 0)) := by
  simpa only [restrictedFreeInsertion, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    logInsertionLinear_apply] using nativeUVFreeInsertion_eq_local P χ hc hL hN w

private theorem nativeSourceRestart_zero_coupling (P : GMT20Parameters)
    (χ : GMT20NativeUVProfile) {c L : ℝ} (v : GMT20NativePotential)
    (hc : 0 < c) (hL : 0 < L) (w : ℤˣ) :
    gmt20NativeSourcePotential P χ c v 0 w w 0 L =
      (P.Z : ℂ)⁻¹ • localQuadratic c L (fun v => if v = w then 1 else 0) (fun _ => (0, 0)) := by
  let B := (P.Z : ℂ)⁻¹ • localQuadratic c L (fun v => if v = w then 1 else 0) (fun _ => (0, 0))
  have hS (S : Finset (Fin (4 * irDim c L))) :
      (limUnder atTop fun N : ℤ =>
        let b := gmt20NativeUVRadius N
        (basis _).repr (gmt20NativeLogInsertion 1 (gmt20NativeRestrictModes b c L
          (partialWick (gmt20NativeUVCovariance P χ c L N)
            (substitute (gmt20NativeUVInsertion P χ L N w w))))) S) =
        (basis _).repr B S := by
    apply Tendsto.limUnder_eq
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_uvScale c] with N hN
    exact congrArg (fun A : Alg (irDim c L) => (basis (irDim c L)).repr A S)
      (nativeFreeUVWeight_insertion P χ hc hL w hN).symm
  simp only [gmt20NativeSourcePotential, gmt20NativeUVVertex, zero_div, zero_smul, map_zero,
    expTrunc_zero, one_mul, nativeUVWeight_zero]
  simp only [hS, Module.Basis.sum_repr, B]

private theorem packet7Radius_pos (D : AdaptedInfraredCutoffData) :
    0 < packet7InitialRadius D :=
  div_pos (mul_pos (by norm_num) D.shell.dStar.property)
    (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))

/-- The zero-transfer diagonal insertion at zero coupling is the local
source unit on the actual native run, including at the UV restart. -/
theorem packet7C3SourcePotential_zero_coupling (D : AdaptedInfraredCutoffData)
    (w : ℤˣ) {L : ℝ} (hL : 0 < L) (j : ℕ) :
    gmt20NativeSourcePotential (packet7C3Parameters D) packet7C3UVProfile
        (packet7InitialRadius D) packet7Gaussian 0 w w j L =
      nativeSourceUnit D 0 w L j := by
  induction j with
  | zero =>
    rw [nativeSourceRestart_zero_coupling _ _ _ (packet7Radius_pos D) hL,
      packet7C3_bareField_eq_one, Complex.ofReal_one, inv_one, one_smul,
      nativeSourceUnit, nativeDivisor_zero_coupling, one_smul]
  | succ j ih =>
    rw [nativeSourcePotential_succ_eq_transfer, ih]
    exact nativeTransfer_unit_free D w L j

private theorem eventually_zeroMode_mem (D : AdaptedInfraredCutoffData) :
    ∀ᶠ L : ℝ in atTop, ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L := by
  have h : Tendsto (fun L : ℝ => 2 * (Real.pi / L) ^ 2) atTop (𝓝 0) := by
    have hd : Tendsto (fun L : ℝ => Real.pi / L) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (hd.pow 2).const_mul 2
  filter_upwards [h.eventually (gt_mem_nhds (sq_pos_of_pos (packet7Radius_pos D))),
    eventually_gt_atTop (0 : ℝ)] with L hrs hL
  exact minimalModes_mem _ hL (packet7Radius_pos D) hrs _ (Or.inl rfl)

/-- The calibrated run is exactly one at zero coupling, obtained from the
actual large-volume source probe. -/
theorem packet7C3ComplexOutgoingDensity_zero_coupling (D : AdaptedInfraredCutoffData)
    (w : ℤˣ) (j : ℕ) : packet7C3ComplexOutgoingDensity D 0 j w = 1 := by
  have hp : Tendsto (fun L : ℝ => nativeSourceProbe (packet7InitialRadius D) L (0, 0) w w
      (gmt20NativeSourcePotential (packet7C3Parameters D) packet7C3UVProfile
        (packet7InitialRadius D) packet7Gaussian 0 w w j L)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_zeroMode_mem D] with L hL hn
    symm
    rw [packet7C3SourcePotential_zero_coupling D w hL j]
    have h := nativeOutgoingProbe_unit (g := (0 : ℂ)) w hL hn j
      (by rw [nativeDivisor_zero_coupling]; exact one_ne_zero)
    simpa only [nativeOutgoingProbe, nativeDivisor_zero_coupling, inv_one, one_smul] using h
  have hfield : gmt20NativeField (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) packet7Gaussian 0 j = 1 := by
    have hd (k : ℕ) := nativeDivisor_zero_coupling D k
    unfold nativeDivisor at hd
    simp [gmt20NativeField, hd, packet7C3_bareField_eq_one]
  rw [complexOutgoingDensity_eq_probe_divisor D 0 j w (by rw [hfield]; exact one_ne_zero),
    hp.limUnder_eq, nativeDivisor_zero_coupling, div_one]

theorem packet7C3ComplexDensity_zero_coupling (D : AdaptedInfraredCutoffData)
    (w : ℤˣ) (j : ℕ) : packet7C3ComplexDensity D 0 j w = 1 := by
  simp [packet7C3ComplexDensity, packet7C3ComplexOutgoingDensity_zero_coupling]

/-- The maximal-lag initial remainder vanishes exactly at zero coupling. -/
theorem nativeInitialColumn_zero_coupling (D : AdaptedInfraredCutoffData) (w : ℤˣ)
    {L : ℝ} (hL : 0 < L) (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (j : ℕ) : nativeInitialColumn D 0 w L j = 0 := by
  have hu : nativeCalibratedInsertion D 0 w L 0 = nativeSourceUnit D 0 w L 0 := by
    simp only [nativeCalibratedInsertion, packet7C3ComplexOutgoingDensity_zero_coupling,
      inv_one, one_smul, packet7C3SourcePotential_zero_coupling D w hL]
  have hq : nativeFiniteDensity D 0 w L 0 = 1 := by
    rw [nativeFiniteDensity, hu, nativeOutgoingProbe_unit w hL hn 0]
    rw [nativeDivisor_zero_coupling]
    exact one_ne_zero
  simp only [nativeInitialColumn, hu, hq, one_smul, sub_self, map_zero]

/-- The actual receiving limits exist at zero coupling, including the
maximal-lag contribution from the UV endpoint. -/
theorem nativeReceivingColumns_tendsto_zero_coupling (D : AdaptedInfraredCutoffData)
    (w : ℤˣ) :
    (∀ j t, Tendsto (fun L : ℝ => nativeBirthColumn D 0 w L j t) atTop (𝓝 0)) ∧
      ∀ j, Tendsto (fun L : ℝ => nativeInitialColumn D 0 w L j) atTop (𝓝 0) := by
  constructor
  · intro j t
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_zeroMode_mem D] with L hL hn
    exact (nativeBirthColumn_zero_coupling D w hL hn j t).symm
  · intro j
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_zeroMode_mem D] with L hL hn
    exact (nativeInitialColumn_zero_coupling D w hL hn j).symm

end TiltedIsing.Impl.Reference.Packet7R1
