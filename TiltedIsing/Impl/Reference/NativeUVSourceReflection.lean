-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeInitialSymmetry
public import TiltedIsing.Impl.Reference.NativeCenteredReflection
import all TiltedIsing.Impl.Reference.NativeCenteredReflection
import all TiltedIsing.Impl.Reference.C3QuarticConjugateRestart
import all TiltedIsing.Impl.Reference.C3QuarticConjugateVertex
import Mathlib.Tactic

/-! # Signed reflection of the diagonal UV source -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG TwoBlock GMT20Parameters

private theorem nativeUVInsertion_conjugateReflect
    (P : GMT20Parameters) (χ : GMT20NativeUVProfile) {L : ℝ} (hL : 0 < L) (N : ℤ) (w : ℤˣ) :
    let b := gmt20NativeUVRadius N
    let e := packet7C3ModeRelabel packet7C3ReflectEquiv
      (fun _ => packet7C3ReflectMode_mem_irModes (gmt20NativeUVRadius_pos N) hL) (Equiv.refl ℤˣ)
    packet7C3ConjugateModes e (gmt20NativeUVInsertion P χ L N w w) =
      -gmt20NativeUVInsertion P χ L N w w := by
  classical
  intro b e
  let Q := packet7C3ConjugateModes e
  let F (n : ℤ × ℤ) : Alg (irDim b L) :=
    if χ.cutoff P L N n = 0 then 0 else phiMode b L true n w * phiMode b L false n w
  have hPhi (p : Bool) (n : ℤ × ℤ) : Q (phiMode b L p n w) =
      (if p then (-1 : ℂ) else 1) • phiMode b L p (packet7C3ReflectEquiv n) w :=
    packet7C3ConjugateModes_phiMode packet7C3ReflectEquiv
      (fun _ => packet7C3ReflectMode_mem_irModes (gmt20NativeUVRadius_pos N) hL)
      (Equiv.refl ℤˣ) p n w
  have hF (n : ℤ × ℤ) : Q (F n) = -F (packet7C3ReflectEquiv n) := by
    by_cases h : χ.cutoff P L N n = 0
    · simp only [F, reflectUV_cutoff, h, ite_true, map_zero, neg_zero]
    · simp only [F, reflectUV_cutoff, h, ite_false, map_mul, hPhi, ite_true, Bool.false_eq_true,
        one_smul, neg_smul, neg_mul]
  let a := (((P.Z : ℂ) * (L : ℂ)^2)⁻¹)
  change Q (a • ∑ n ∈ irModes b L, F n) = -(a • ∑ n ∈ irModes b L, F n)
  rw [show Q (a • _) = star a • Q _ from packet7C3ConjugateModes_smul _ _ _]
  simp only [map_sum, hF, a, star_inv₀, star_mul, star_pow, Complex.star_def, Complex.conj_ofReal,
    ← smul_neg, Finset.sum_neg_distrib]
  rw [sum_reflect_modes (b := b) (gmt20NativeUVRadius_pos N) hL F, mul_comm ((L : ℂ)^2) (P.Z : ℂ)]

/-- The reflected finite-cutoff diagonal insertion has the minus sign
of its single plus field, including after the signed logarithm. -/
theorem nativeUVSourceLog_conjugateReflect_of_real
    (P : GMT20Parameters) (χ : GMT20NativeUVProfile) {c L : ℝ}
    (hc : 0 < c) (hL : 0 < L) (v : GMT20NativePotential) (g : ℝ) (w : ℤˣ) (N : ℤ)
    (hcb : irModes c L ⊆ irModes (gmt20NativeUVRadius N) L) :
    let e := packet7C3ModeRelabel packet7C3ReflectEquiv
      (fun _ => packet7C3ReflectMode_mem_irModes hc hL) (Equiv.refl ℤˣ)
    packet7C3ConjugateModes e (nativeUVSourceLog P χ c v g L w N) =
      -nativeUVSourceLog P χ c v g L w N := by
  intro e
  let hb := gmt20NativeUVRadius_pos N
  let eb := packet7C3ModeRelabel packet7C3ReflectEquiv
    (fun _ => packet7C3ReflectMode_mem_irModes hb hL) (Equiv.refl ℤˣ)
  have hW : packet7C3ConjugateModes e (gmt20NativeUVWeight P χ c v g L N) =
      gmt20NativeUVWeight P χ c v g L N := by
    simpa only [Complex.star_def, Complex.conj_ofReal] using
      packet7C3ConjugateModes_uvWeight_reflect P χ c hc v g L hL N hcb
  have hV : packet7C3ConjugateModes eb (gmt20NativeUVVertex P χ v g L N) =
      gmt20NativeUVVertex P χ v g L N := by
    simpa only [Complex.star_def, Complex.conj_ofReal] using
      packet7C3ConjugateModes_uvVertex_reflect P χ v g L hL N
  have hX : packet7C3ConjugateModes eb (gmt20NativeUVInsertion P χ L N w w) =
      -gmt20NativeUVInsertion P χ L N w w := nativeUVInsertion_conjugateReflect P χ hL N w
  unfold nativeUVSourceLog
  rw [nativeLogInsertion_conjugateModes, hW]
  rw [packet7C3ConjugateModes_restrict _ _ _ _
      (fun _ => packet7C3ReflectMode_mem_irModes hb hL)
      (fun _ => packet7C3ReflectMode_mem_irModes hc hL) (Equiv.refl ℤˣ) hcb,
    packet7C3ConjugateModes_partialWick _ _ _ (uvCovariance_conjugate_reflect P χ c L hL N),
    map_mul, packet7C3ConjugateModes_expTrunc, packet7C3ConjugateModes_substitute,
    packet7C3ConjugateModes_substitute, hV, hX, map_neg, mul_neg, map_neg, map_neg]
  rw [← logInsertionLinear_apply, ← logInsertionLinear_apply, map_neg]

/-- Signed reflection passes to the marked restart using its
fixed-period UV coefficient limit. -/
theorem nativeSourcePotential_zero_conjugateReflect_of_uvInteractionLimit
    (P : GMT20Parameters) (χ : GMT20NativeUVProfile) (v : GMT20NativePotential)
    (g : ℝ) {c L : ℝ} (hc : 0 < c) (hL : 0 < L) (w : ℤˣ) {H : Alg (irDim c L)}
    (hUV : NativeUVInteractionLimit P χ v g c L w H) :
    let e := packet7C3ModeRelabel packet7C3ReflectEquiv
      (fun _ => packet7C3ReflectMode_mem_irModes hc hL) (Equiv.refl ℤˣ)
    packet7C3ConjugateModes e (gmt20NativeSourcePotential P χ c v g w w 0 L) =
      -gmt20NativeSourcePotential P χ c v g w w 0 L := by
  intro e
  let F := nativeUVSourceLog P χ c v g L w
  let Y := gmt20NativeSourcePotential P χ c v g w w 0 L
  have hF := nativeUVSourceLog_coord_tendsto_of_uvInteractionLimit P χ v g hc hL w hUV
  apply (basis _).ext_elem
  intro S
  have hLHS := conjugateModes_coord_tendsto F Y hF S (e := e)
  have hRHS := (hF S).neg
  simp only [← map_neg] at hRHS
  apply tendsto_nhds_unique hLHS (hRHS.congr' ?_)
  filter_upwards [retainedModes_eventually_uv (c := c) hL] with N hN
  exact congrArg ((basis _).coord S)
    (nativeUVSourceLog_conjugateReflect_of_real P χ hc hL v g w N hN).symm

/-- The uncalibrated outgoing UV density at a fixed period is real
whenever its source coefficient limit exists and the divisor is real. -/
theorem nativeOutgoingProbe_sourcePotential_zero_real_of_uvInteractionLimit
    (D : AdaptedInfraredCutoffData) (g : ℝ) (w : ℤˣ) {L : ℝ} (hL : 0 < L)
    (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (hDiv : (nativeDivisor D g 0).im = 0) {H : Alg (irDim (packet7InitialRadius D) L)}
    (hUV : NativeUVInteractionLimit (packet7C3Parameters D) packet7C3UVProfile packet7Gaussian g
      (packet7InitialRadius D) L w H) :
    (nativeOutgoingProbe D g w L 0
      (gmt20NativeSourcePotential (packet7C3Parameters D) packet7C3UVProfile
        (packet7InitialRadius D) packet7Gaussian g w w 0 L)).im = 0 :=
  nativeOutgoingProbe_im_eq_zero_of_reflection D g w 0 hL hn hDiv _
    (quarterTurn_sourcePotential_zero_of_uvInteractionLimit _ _ _ _
      (packet7InitialRadius_pos D) hL w hUV)
    (nativeSourcePotential_zero_conjugateReflect_of_uvInteractionLimit _ _ _ _
      (packet7InitialRadius_pos D) hL w hUV)

/-- Given a real calibration and the fixed-period UV interaction
limit, centering and transport preserve reality of the initial column. -/
theorem nativeInitialColumn_im_eq_zero_of_uvInteractionLimit_and_symmetries
    (D : AdaptedInfraredCutoffData) (g : ℝ) (w : ℤˣ) {L : ℝ} (hL : 0 < L)
    (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (hDiv : ∀ j, (nativeDivisor D g j).im = 0)
    (hCal : (packet7C3ComplexOutgoingDensity D g 0 w).im = 0)
    {H : Alg (irDim (packet7InitialRadius D) L)}
    (hUV : NativeUVInteractionLimit (packet7C3Parameters D) packet7C3UVProfile packet7Gaussian g
      (packet7InitialRadius D) L w H) :
    let Q := packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hL
    let C := packet7C3ConjugateModes (packet7C3ModeRelabel packet7C3ReflectEquiv
      (fun _ => packet7C3ReflectMode_mem_irModes (packet7InitialRadius_pos D) hL) (Equiv.refl ℤˣ))
    let T := nativeReceivingTransfer D g L
    (∀ j x, Q (T j x) = T j (Q x)) → (∀ j x, C (T j x) = T j (C x)) →
    ∀ j, (nativeInitialColumn D g w L j).im = 0 := by
  intro Q C T hQ hC j
  let μ := Complex.I * ((w : ℤ) : ℂ)
  let R := nativeReceivingRemainder D g w L
  let good (x : Alg (irDim (packet7InitialRadius D) L)) := Q x = μ • x ∧ C x = -x
  let Y := gmt20NativeSourcePotential (packet7C3Parameters D) packet7C3UVProfile
    (packet7InitialRadius D) packet7Gaussian g w w 0 L
  have hCal' : star (packet7C3ComplexOutgoingDensity D g 0 w) =
      packet7C3ComplexOutgoingDensity D g 0 w := Complex.conj_eq_iff_im.mpr hCal
  have hY : C Y = -Y := nativeSourcePotential_zero_conjugateReflect_of_uvInteractionLimit
    _ _ _ _ (packet7InitialRadius_pos D) hL w hUV
  have hRaw := nativeOutgoingProbe_sourcePotential_zero_real_of_uvInteractionLimit
    D g w hL hn (hDiv 0) hUV
  have hDensity : (nativeFiniteDensity D g w L 0).im = 0 := by
    simp only [nativeFiniteDensity, nativeCalibratedInsertion, map_smul, smul_eq_mul, Complex.mul_im,
      Complex.inv_im, hCal, hRaw, neg_zero, zero_div, zero_mul, mul_zero, add_zero]
  have hStart : good (nativeInitialInput D g w L) := by
    refine ⟨quarterTurn_initialInput_of_uvInteractionLimit D g w hL hUV, ?_⟩
    let X := nativeCalibratedInsertion D g w L 0
    let U := nativeSourceUnit D g w L 0
    have hU : C U = -U := nativeSourceUnit_conjugateReflect_of_realDivisor D g w hL 0 (hDiv 0)
    have hX : C X = -X := by
      change C ((packet7C3ComplexOutgoingDensity D g 0 w)⁻¹ • Y) =
        -((packet7C3ComplexOutgoingDensity D g 0 w)⁻¹ • Y)
      rw [show C (_ • Y) = star ((packet7C3ComplexOutgoingDensity D g 0 w)⁻¹) • C Y
        from packet7C3ConjugateModes_smul _ _ _, star_inv₀, hCal', hY, smul_neg]
    let a := nativeFiniteDensity D g w L 0
    have ha : star a = a := Complex.conj_eq_iff_im.mpr hDensity
    change C (X - a • U) = -(X - a • U)
    rw [map_sub, hX, show C (a • U) = star a • C U
      from packet7C3ConjugateModes_smul _ _ _, ha, hU, smul_neg, neg_sub]
    abel
  have hR (k) (x) (hx : good x) : good (R k x) :=
    nativeReceivingRemainder_symmetries_of_transfer D g w hL hn k (hDiv (k+1))
      (hQ k) (hC k) x hx.1 hx.2
  have hIter : good (nativeInitialIterate D g w L j) :=
    sourceRemainderEvolution_preserves R good hR 0 j hStart
  rw [nativeInitialColumn_eq_read_iterate]
  exact nativeOutgoingProbe_im_eq_zero_of_reflection D g w (j+1) hL hn (hDiv (j+1)) _
    (by rw [hQ, hIter.1, map_smul]) (by rw [hC, hIter.2, map_neg])

end TiltedIsing.Impl.Reference.Packet7R1
