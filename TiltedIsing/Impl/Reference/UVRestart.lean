-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.UVInsertion
import TiltedIsing.Impl.Reference.GMT17PureLocalImageIdentity
import Mathlib.Tactic

/-! # The signed interacting UV input to the native receiving rows -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG

/-- The finite-cutoff interacting part of the diagonal source insertion, in
the retained exterior algebra. Both terms use the native UV mode restriction. -/
@[expose] noncomputable def nativeUVInteractionInsertion
    (P : GMT20Parameters) (χ : GMT20NativeUVProfile) (v : GMT20NativePotential)
    (g : ℂ) (c L : ℝ) (w : ℤˣ) (N : ℤ) : Alg (irDim c L) :=
  let b := gmt20NativeUVRadius N
  let F := (gmt20NativeRestrictModes b c L).toLinearMap.comp
    (partialWick (gmt20NativeUVCovariance P χ c L N))
  let U := expTrunc (substitute (gmt20NativeUVVertex P χ v g L N))
  let J := substitute (gmt20NativeUVInsertion P χ L N w w)
  gmt20NativeLogInsertion (gmt20NativeUVWeight P χ c v g L N)
    (F ((U - 1) * J) - F (U - 1) * F J)

/-- A fixed-period signed limit of the actual UV interaction coefficients.
The vacuum condition concerns the same restricted weight as the coefficients. -/
structure NativeUVInteractionLimit
    (P : GMT20Parameters) (χ : GMT20NativeUVProfile) (v : GMT20NativePotential)
    (g : ℂ) (c L : ℝ) (w : ℤˣ) (H : Alg (irDim c L)) : Prop where
  vacuum : ∀ᶠ N in atTop, scalarPart (gmt20NativeUVWeight P χ c v g L N) ≠ 0
  coefficients : ∀ S, Tendsto
    (fun N => (basis _).repr (nativeUVInteractionInsertion P χ v g c L w N) S)
    atTop (𝓝 ((basis _).repr H S))

/-- The actual native restart is the free density plus the signed UV
interaction limit, in the incoming fields. -/
theorem nativeSourceRestart_eq_free_add_of_uvInteractionLimit
    (P : GMT20Parameters) (χ : GMT20NativeUVProfile) (v : GMT20NativePotential)
    (g : ℂ) {c L : ℝ} (hc : 0 < c) (hL : 0 < L) (w : ℤˣ) {H : Alg (irDim c L)}
    (hUV : NativeUVInteractionLimit P χ v g c L w H) :
    gmt20NativeSourcePotential P χ c v g w w 0 L =
      (P.Z : ℂ)⁻¹ • localQuadratic c L (fun a => if a = w then 1 else 0) (fun _ => (0, 0)) + H := by
  let B := (P.Z : ℂ)⁻¹ • localQuadratic c L (fun a => if a = w then 1 else 0) (fun _ => (0, 0))
  have hscale : ∀ᶠ N : ℤ in atTop, c ≤ (2 : ℝ) ^ N := by
    obtain ⟨n, hn⟩ := eventually_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop c)
    filter_upwards [eventually_ge_atTop (n : ℤ)] with N hN
    apply (hn n le_rfl).trans
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num) hN
  have hS (S : Finset (Fin (4 * irDim c L))) :
      Tendsto (fun N : ℤ =>
        let b := gmt20NativeUVRadius N
        let U := expTrunc (substitute (gmt20NativeUVVertex P χ v g L N))
        let J := substitute (gmt20NativeUVInsertion P χ L N w w)
        let dW := gmt20NativeRestrictModes b c L
          (partialWick (gmt20NativeUVCovariance P χ c L N) (U * J))
        (basis _).repr (gmt20NativeLogInsertion (gmt20NativeUVWeight P χ c v g L N) dW) S)
        atTop (𝓝 ((basis _).repr (B + H) S)) := by
    simp only [map_add, Finsupp.add_apply]
    refine (tendsto_const_nhds.add (hUV.coefficients S)).congr' ?_
    filter_upwards [hscale, hUV.vacuum] with N hN hW
    have hsplit := nativeUVInsertion_eq_local_add_interaction_of_vacuum P χ v g hc hL hN w hW
    dsimp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hsplit
    simpa only [B, map_add, Finsupp.add_apply, nativeUVInteractionInsertion, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply] using
      (congrArg (fun A : Alg (irDim c L) => (basis _).repr A S) hsplit).symm
  unfold gmt20NativeSourcePotential
  simp only [fun S => (hS S).limUnder_eq, Module.Basis.sum_repr, B]

/-- The maximal-lag UV column is fed only by the calibrated, locally
subtracted interacting restart. The free density cancels at the finite-period
probe, before applying any remainder transfer or taking the volume limit. -/
theorem nativeInitialColumn_eq_interaction_of_uvInteractionLimit
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {L : ℝ}
    (hL : 0 < L) (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (hdiv : nativeDivisor D g 0 ≠ 0) {H : Alg (irDim (packet7InitialRadius D) L)}
    (hUV : NativeUVInteractionLimit (packet7C3Parameters D) packet7C3UVProfile
      packet7Gaussian g (packet7InitialRadius D) L w H) (j : ℕ) :
    let X := H - nativeOutgoingProbe D g w L 0 H • nativeSourceUnit D g w L 0
    nativeInitialColumn D g w L j =
      (packet7C3ComplexOutgoingDensity D g 0 w)⁻¹ *
        nativeOutgoingProbe D g w L (j + 1) (nativeReceivingTransfer D g L j
          (sourceRemainderEvolution (nativeReceivingRemainder D g w L) 0 j X)) := by
  intro X
  let a := (packet7C3ComplexOutgoingDensity D g 0 w)⁻¹
  let U := nativeSourceUnit D g w L 0
  let p := nativeOutgoingProbe D g w L 0
  have hc : 0 < packet7InitialRadius D :=
    div_pos (mul_pos (by norm_num) D.shell.dStar.property)
      (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  have hfree : ((packet7C3Parameters D).Z : ℂ)⁻¹ •
      localQuadratic (packet7InitialRadius D) L (fun a => if a = w then 1 else 0) (fun _ => (0, 0)) =
      (nativeDivisor D g 0)⁻¹ • U := by
    simp only [packet7C3_bareField_eq_one, Complex.ofReal_one, inv_one, one_smul, U, nativeSourceUnit,
      smul_smul, inv_mul_cancel₀ hdiv]
  have hX : nativeCalibratedInsertion D g w L 0 - nativeFiniteDensity D g w L 0 • U = a • X := by
    have hp : p U = 1 := nativeOutgoingProbe_unit w hL hn 0 hdiv
    rw [nativeFiniteDensity, nativeCalibratedInsertion,
      nativeSourceRestart_eq_free_add_of_uvInteractionLimit _ _ _ _ hc hL w hUV, hfree]
    change a • ((nativeDivisor D g 0)⁻¹ • U + H) -
      p (a • ((nativeDivisor D g 0)⁻¹ • U + H)) • U = a • (H - p H • U)
    simp only [map_smul, map_add, smul_eq_mul, hp, mul_one, smul_add, smul_sub, smul_smul, add_smul]
    abel
  rw [nativeInitialColumn, hX]
  simp only [map_smul, smul_eq_mul, a]

/-- The calibration uses the interacting UV probe after the volume limit
and divides once by the outgoing field divisor. The bare field on this
native chart is one. -/
theorem nativeComplexOutgoingDensity_zero_eq_of_uvInteractionLimit
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ)
    (H : (L : ℝ) → Alg (irDim (packet7InitialRadius D) L))
    (hUV : ∀ᶠ L in atTop, NativeUVInteractionLimit (packet7C3Parameters D)
      packet7C3UVProfile packet7Gaussian g (packet7InitialRadius D) L w (H L))
    {p : ℂ} (hp : Tendsto (fun L : ℝ => nativeSourceProbe (packet7InitialRadius D) L (0, 0) w w
      (H L)) atTop (𝓝 p)) :
    packet7C3ComplexOutgoingDensity D g 0 w = (1 + p) / nativeDivisor D g 0 := by
  let c := packet7InitialRadius D
  have hc : 0 < c :=
    div_pos (mul_pos (by norm_num) D.shell.dStar.property)
      (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  have hsmall : Tendsto (fun L : ℝ => 2 * (Real.pi / L) ^ 2) atTop (𝓝 0) := by
    have hd : Tendsto (fun L : ℝ => Real.pi / L) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (hd.pow 2).const_mul 2
  have hlim : Tendsto (fun L : ℝ => nativeSourceProbe c L (0, 0) w w
      (gmt20NativeSourcePotential (packet7C3Parameters D) packet7C3UVProfile
        c packet7Gaussian g w w 0 L)) atTop (𝓝 (1 + p)) := by
    refine (tendsto_const_nhds.add hp).congr' ?_
    filter_upwards [hUV, eventually_gt_atTop (0 : ℝ),
      hsmall.eventually (gt_mem_nhds (sq_pos_of_pos hc))] with L hcut hL hs
    have hm := minimalModes_mem _ hL hc hs (0, 0) (Or.inl rfl)
    rw [nativeSourceRestart_eq_free_add_of_uvInteractionLimit _ _ _ _ hc hL w hcut,
      packet7C3_bareField_eq_one, Complex.ofReal_one, inv_one, one_smul, map_add]
    congr 1
    symm
    rw [nativeSourceProbe_eq_twoPointKernel, twoPointKernel_localQuadratic c hL _ _ hm w]
    simp
  have hfield : gmt20NativeField (packet7C3Parameters D) packet7C3UVProfile
      c packet7Gaussian g 0 ≠ 0 := by
    simp [gmt20NativeField, packet7C3_bareField_eq_one]
  rw [complexOutgoingDensity_eq_probe_divisor D g 0 w hfield, hlim.limUnder_eq]

/-- The signed UV local bound and the ordinary divisor bound give the
initial outgoing density bound used in the complex-disc theorem. -/
theorem nativeComplexOutgoingDensity_zero_close_of_uvInteractionLimit
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ)
    (H : (L : ℝ) → Alg (irDim (packet7InitialRadius D) L))
    (hUV : ∀ᶠ L in atTop, NativeUVInteractionLimit (packet7C3Parameters D)
      packet7C3UVProfile packet7Gaussian g (packet7InitialRadius D) L w (H L))
    {p : ℂ} (hp : Tendsto (fun L : ℝ => nativeSourceProbe (packet7InitialRadius D) L (0, 0) w w
      (H L)) atTop (𝓝 p))
    {A B : ℝ} (hUVBound : ‖p‖ ≤ A * ‖g‖)
    (hDivisorBound : ‖nativeDivisor D g 0 - 1‖ ≤ B * ‖g‖)
    (hsmall : B * ‖g‖ ≤ 1 / 2) :
    ‖packet7C3ComplexOutgoingDensity D g 0 w - 1‖ ≤ 2 * (A + B) * ‖g‖ := by
  let d := nativeDivisor D g 0
  have hd : (1 / 2 : ℝ) ≤ ‖d‖ := by
    have h := norm_add_le (1 - d) d
    rw [sub_add_cancel, norm_one, norm_sub_rev] at h
    linarith [hDivisorBound]
  have hpos : 0 < ‖d‖ := (by norm_num : 0 < (1 / 2 : ℝ)).trans_le hd
  have hne : d ≠ 0 := norm_pos_iff.mp hpos
  have hsum : ‖p‖ + ‖d - 1‖ ≤ (A + B) * ‖g‖ := by
    rw [add_mul]
    exact add_le_add hUVBound hDivisorBound
  have hM : 0 ≤ (A + B) * ‖g‖ := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hsum
  rw [nativeComplexOutgoingDensity_zero_eq_of_uvInteractionLimit D g w H hUV hp]
  change ‖(1 + p) / d - 1‖ ≤ _
  rw [div_sub_one hne, show 1 + p - d = p - (d - 1) by ring, norm_div]
  apply (div_le_iff₀ hpos).2
  calc
    ‖p - (d - 1)‖ ≤ ‖p‖ + ‖d - 1‖ := norm_sub_le _ _
    _ ≤ (A + B) * ‖g‖ := hsum
    _ = (2 * (A + B) * ‖g‖) * (1 / 2) := by ring
    _ ≤ (2 * (A + B) * ‖g‖) * ‖d‖ := by
      apply mul_le_mul_of_nonneg_left hd
      linarith

end TiltedIsing.Impl.Reference.Packet7R1
