-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredKinetic
public import TiltedIsing.Impl.Reference.GMT17PureLocalLowModeTransport
import all TiltedIsing.Impl.Reference.SelectedCenteredKinetic
import Mathlib.Tactic

/-! # Exact localized kinetic input for the whole low-mode insertion -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- Project both field blocks onto the incoming shell mask. -/
@[expose] noncomputable def nativeReceivingLowModeProjection
    (c L : ℝ) (j : ℕ) : Alg (irDim c L) →ₐ[ℂ] Alg (irDim c L) :=
  let m := irDim c L
  torus fun i =>
    let a : Fin m := ⟨(if i.val < 2*m then i.val else i.val - 2*m) / 2, by
      have hi := i.isLt
      split_ifs <;> omega⟩
    if a ∈ lowShellModes c L j then 1 else 0

private theorem nativeReceivingLowModeProjection_eq (c L : ℝ) (j : ℕ) :
    nativeReceivingLowModeProjection c L j =
      torus (fun i => if blockMode i ∈ lowShellModes c L j then 1 else 0) := by
  unfold nativeReceivingLowModeProjection blockMode
  rfl

private theorem partialWick_lowModeProjection (c L : ℝ) (j : ℕ)
    (cov : Fin (irDim c L) → ℂ) (hcov : ∀ a ∉ lowShellModes c L j, cov a = 0)
    (Y : Alg (irDim c L)) :
    let Q := nativeReceivingLowModeProjection c L j
    Q (partialWick cov (Q Y)) = Q (partialWick cov Y) := by
  intro Q
  let T := Finset.univ.filter (fun i : Fin (4 * irDim c L) => blockMode i ∈ lowShellModes c L j)
  have hT (i : Fin (4 * irDim c L)) (hi : i ∈ T) : blockMode i ∈ lowShellModes c L j :=
    (Finset.mem_filter.mp hi).2
  have hQ := nativeReceivingLowModeProjection_eq c L j
  have hR : torus (fun i : Fin (4 * irDim c L) => if i ∈ T then 1 else 0) = Q := by
    change _ = nativeReceivingLowModeProjection c L j
    rw [hQ]
    congr 1
    funext i
    simp [T]
  have h := projectedWick_modeMask cov (lowShellModes c L j) hcov T hT Y
  rw [hR, ← hQ] at h
  exact h

private theorem torus_interactionInsertion_congr {m : ℕ}
    (f : Fin (4*m) → ℂ) (F : Alg m →ₗ[ℂ] Alg m) (W U J : Alg m) :
    let Q := torus f
    (∀ Y, Q (F (Q Y)) = Q (F Y)) → Q W = Q U →
    Q (gmt20NativeLogInsertion (F W) (F ((W - 1) * J) - F (W - 1) * F J)) =
      Q (gmt20NativeLogInsertion (F U) (F ((U - 1) * J) - F (U - 1) * F J)) := by
  intro Q hrestrict hU
  have hwick (Y Z : Alg m) (h : Q Y = Q Z) : Q (F Y) = Q (F Z) := by
    rw [← hrestrict Y, ← hrestrict Z, h]
  have hscalar (Y : Alg m) : scalarPart (Q Y) = scalarPart Y := by
    change (basis m).repr (torus f Y) ∅ = (basis m).repr Y ∅
    rw [repr_torus, Finset.prod_empty, one_mul]
  have hnorm (Y Z : Alg m) :
      Q (gmt20NativeLogInsertion Y Z) = gmt20NativeLogInsertion (Q Y) (Q Z) := by
    have hInv : Q (inverseWeight Y) = inverseWeight (Q Y) := by
      simp only [inverseWeight, map_smul, map_sum, map_pow, map_sub, map_one, hscalar]
    change Q (inverseWeight Y * Z - algebraMap ℂ (Alg m) (scalarPart (inverseWeight Y * Z))) = _
    rw [map_sub, map_mul, hInv, AlgHom.commutes, ← hscalar (inverseWeight Y * Z), map_mul, hInv] <;> rfl
  have hprod : Q ((W - 1) * J) = Q ((U - 1) * J) := by
    simp only [map_mul, map_sub, hU]
  rw [hnorm, hnorm, hwick W U hU]
  simp only [map_sub, map_mul]
  rw [hwick _ _ hprod, hwick W U hU]

/-- The actual signed interaction insertion and its localized kinetic
representative agree on the whole low-mode exterior algebra. This
retains every outgoing word supported in the shell mask, including
degrees higher than two (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem nativeInteractionInsertion_lowModes_eq_localizedKinetic
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (X : Alg (irDim (packet7InitialRadius D) L)) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let z := nativeStepRatio D g j
    let F := partialWick (nativeReceivingCovariance D g L j)
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j L
    let U := expTrunc (substitute (rescaleEven (1+z)⁻¹ (V - nativeCenteredKinetic P c L j z)))
    let J := substitute (rescaleEven (nativeDivisor D g j)⁻¹ X)
    let Q := nativeReceivingLowModeProjection c L j
    Q (nativeInteractionInsertion D g L j X) =
      Q (gmt20NativeLogInsertion (F U) (F ((U - 1) * J) - F (U - 1) * F J)) := by
  classical
  intro c P z F V U J Q
  let m := irDim c L
  let A := lowShellModes c L j
  let cov := nativeReceivingCovariance D g L j
  let W := nativeReceivingWeight D g L j
  have hc : 0 < c := div_pos (mul_pos (by norm_num) D.shell.dStar.property)
    (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  have hcov (a : Fin m) (ha : a ∉ A) : cov a = 0 :=
    P.shellCovariance_eq_zero_off_lowShellModes c hc L j z a ha
  have hrestrict (Y : Alg m) : Q (F (Q Y)) = Q (F Y) :=
    partialWick_lowModeProjection c L j cov hcov Y
  have hInput : Q (gmt20NativeShellInput P c L z V) =
      Q (rescaleEven (1+z)⁻¹ (V - nativeCenteredKinetic P c L j z)) := by
    let K := localQuadratic c L (fun _ => 0) (fun w =>
      (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc))
    have hK : Q K = Q (nativeCenteredKinetic P c L j z) :=
      masked_localKinetic_eq P hc L j z
    have hres (Y : Alg m) : Q (rescaleEven (1+z)⁻¹ Y) =
        rescaleEven (1+z)⁻¹ (Q Y) :=
      torus_rescale (fun i => if blockMode i ∈ A then 1 else 0) (1+z)⁻¹ Y
    change Q (rescaleEven (1+z)⁻¹ (V - K)) = _
    rw [hres, hres]
    simp only [map_sub, hK]
  have hsubst (Y : Alg m) : Q (substitute Y) = substitute (Q Y) :=
    torus_substitute_of_mode (fun a => if a ∈ A then 1 else 0) Y
  have hexp (Y : Alg m) : Q (expTrunc Y) = expTrunc (Q Y) := by
    simp only [expTrunc, map_sum, map_smul, map_pow]
  have hU : Q W = Q U := by
    change Q (expTrunc (substitute (gmt20NativeShellInput P c L z V))) =
      Q (expTrunc (substitute (rescaleEven (1+z)⁻¹ (V - nativeCenteredKinetic P c L j z))))
    rw [hexp, hexp, hsubst, hsubst, hInput]
  exact torus_interactionInsertion_congr (fun i => if blockMode i ∈ A then 1 else 0)
    F W U J hrestrict hU

end TiltedIsing.Impl.Reference.Packet7R1
