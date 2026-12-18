-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeLagReflection
public import TiltedIsing.Impl.Reference.ReceivingInteraction
import all TiltedIsing.Impl.Reference.C3QuarticConjugateShell
import TiltedIsing.Impl.Reference.C3QuarticConjugateRestart
import all TiltedIsing.Impl.Reference.GMT17PureLocalInversion

/-! # Reflection of the signed native one-source transfer -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG TwoBlock GMT20Parameters

/-- The derivative of the normalized logarithm conjugates along with
its ordinary weight and its source argument. -/
theorem nativeLogInsertion_conjugateModes {m : ℕ} (e : Equiv.Perm (Fin m)) (W X : Alg m) :
    packet7C3ConjugateModes e (gmt20NativeLogInsertion W X) =
      gmt20NativeLogInsertion (packet7C3ConjugateModes e W) (packet7C3ConjugateModes e X) := by
  have hScalar (Y : Alg m) :
      scalarPart (packet7C3ConjugateModes e Y) = star (scalarPart Y) := by
    change scalarPart (signedModeMap e (packet7C3ConjugateAlg m Y)) = _
    rw [signedModeMap_scalarPart]
    exact packet7C3ConjugateAlg_coord ∅ Y
  have hConst (a : ℂ) : packet7C3ConjugateModes e (algebraMap ℂ (Alg m) a) =
      algebraMap ℂ (Alg m) (star a) := by
    simpa only [Algebra.smul_def, mul_one, map_one] using
      packet7C3ConjugateModes_smul e a (1 : Alg m)
  let inverse (Y : Alg m) := (scalarPart Y)⁻¹ •
    ∑ k ∈ Finset.range (4 * m + 1), (1 - (scalarPart Y)⁻¹ • Y) ^ k
  have hInverse : packet7C3ConjugateModes e (inverse W) =
      inverse (packet7C3ConjugateModes e W) := by
    simp only [inverse, packet7C3ConjugateModes_smul, map_sum, map_pow, map_sub, map_one,
      hScalar, star_inv₀]
  change packet7C3ConjugateModes e (inverse W * X -
    algebraMap ℂ (Alg m) (scalarPart (inverse W * X))) =
      inverse (packet7C3ConjugateModes e W) * packet7C3ConjugateModes e X -
        algebraMap ℂ (Alg m) (scalarPart
          (inverse (packet7C3ConjugateModes e W) * packet7C3ConjugateModes e X))
  rw [map_sub, map_mul, hInverse, hConst, ← hScalar, map_mul, hInverse]

private theorem conjugateModes_nativeShellInput_reflect (P : GMT20Parameters) {c L : ℝ}
    (hc : 0 < c) (hL : 0 < L) (z : ℂ) (V : Alg (irDim c L)) :
    let e := packet7C3ModeRelabel packet7C3ReflectEquiv
      (fun _ => packet7C3ReflectMode_mem_irModes hc hL) (Equiv.refl ℤˣ)
    packet7C3ConjugateModes e (gmt20NativeShellInput P c L z V) =
      gmt20NativeShellInput P c L (star z) (packet7C3ConjugateModes e V) := by
  intro e
  unfold gmt20NativeShellInput
  simp only [packet7C3ConjugateModes_rescaleEven, star_inv₀, star_add, star_one, map_sub]
  rw [conjugateModes_kinetic_of_relabel P c L z packet7C3ReflectEquiv
    (fun _ => packet7C3ReflectMode_mem_irModes hc hL)
    (Equiv.refl ℤˣ) (kineticWord_conjugate_reflect P L z)]

private theorem nativeLogInsertion_shell_conjugateModes {m : ℕ} (e : Equiv.Perm (Fin m))
    (C : Fin m → ℂ) (A X : Alg m) (ζ : ℂ)
    (hC : ∀ i, C (e i) = -star (C i))
    (hA : packet7C3ConjugateModes e A = A) (hζ : star ζ = ζ) :
    let W := expTrunc (substitute A)
    let F := fun Y => gmt20NativeLogInsertion (partialWick C W)
      (partialWick C (W * substitute (rescaleEven ζ⁻¹ Y)))
    packet7C3ConjugateModes e (F X) = F (packet7C3ConjugateModes e X) := by
  intro W F
  dsimp only [F, W]
  simp only [nativeLogInsertion_conjugateModes, packet7C3ConjugateModes_partialWick e C C hC,
    map_mul, packet7C3ConjugateModes_expTrunc, packet7C3ConjugateModes_substitute,
    packet7C3ConjugateModes_rescaleEven, star_inv₀, hA, hζ]

private theorem nativePreparedTransfer_conjugateReflect (P : GMT20Parameters) {c L : ℝ}
    (hc : 0 < c) (hL : 0 < L) (j : ℕ) (z : ℂ) (V X : Alg (irDim c L)) (hz : z.im = 0) :
    let e := packet7C3ModeRelabel packet7C3ReflectEquiv
      (fun _ => packet7C3ReflectMode_mem_irModes hc hL) (Equiv.refl ℤˣ)
    let C := P.shellCovariance c L j z
    let W := expTrunc (substitute (gmt20NativeShellInput P c L z V))
    let F := fun Y => gmt20NativeLogInsertion (partialWick C W)
      (partialWick C (W * substitute (rescaleEven (1 + z)⁻¹ Y)))
    packet7C3ConjugateModes e V = V →
    packet7C3ConjugateModes e (F X) = F (packet7C3ConjugateModes e X) := by
  intro e C W F hV
  have hz' : star z = z := Complex.conj_eq_iff_im.mpr hz
  have hCov := shellCovariance_conjugate_reflect P hc hL j z
  change ∀ i, P.shellCovariance c L j (star z) (e i) = -star (C i) at hCov
  rw [hz'] at hCov
  have hInput := conjugateModes_nativeShellInput_reflect P hc hL z V
  change packet7C3ConjugateModes e (gmt20NativeShellInput P c L z V) =
    gmt20NativeShellInput P c L (star z) (packet7C3ConjugateModes e V) at hInput
  rw [hz', hV] at hInput
  have hζ : star (1 + z) = 1 + z := by rw [star_add, star_one, hz']
  exact nativeLogInsertion_shell_conjugateModes e C
    (gmt20NativeShellInput P c L z V) X (1 + z) hCov hInput hζ

/-- At a real incoming ratio and a reflection-invariant ordinary
potential, the signed receiving transfer commutes with reflection. -/
theorem nativeReceivingTransfer_conjugateReflect_of_invariant
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    (X : Alg (irDim (packet7InitialRadius D) L)) :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let e := packet7C3ModeRelabel packet7C3ReflectEquiv
      (fun _ => packet7C3ReflectMode_mem_irModes (packet7InitialRadius_pos D) hL) (Equiv.refl ℤˣ)
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j L
    (nativeStepRatio D g j).im = 0 →
    packet7C3ConjugateModes e V = V →
    packet7C3ConjugateModes e (nativeReceivingTransfer D g L j X) =
      nativeReceivingTransfer D g L j (packet7C3ConjugateModes e X) := by
  intro P c e V hz hV
  simp only [nativeReceivingTransfer, nativeSourceTransfer, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, logInsertionLinear_apply]
  exact nativePreparedTransfer_conjugateReflect P (packet7InitialRadius_pos D) hL j
    (nativeStepRatio D g j) V X hz hV

/-- For real histories, the UV reflection propagates to each receiving
transfer through the supplied prefix of real ratios. -/
theorem nativeReceivingTransfer_conjugateReflect_of_realRatios
    (D : AdaptedInfraredCutoffData) :
    ∃ γ > 0, ∀ (g : ℝ), ‖(g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖ < γ →
      ∀ (L : ℝ) (hL : 0 < L), 1 ≤ (packet7InitialRadius D / 2) * L →
      ∀ (j : ℕ), (∀ k ≤ j, (nativeStepRatio D g k).im = 0) →
      ∀ (X : Alg (irDim (packet7InitialRadius D) L)),
        let e := packet7C3ModeRelabel packet7C3ReflectEquiv
          (fun _ => packet7C3ReflectMode_mem_irModes (packet7InitialRadius_pos D) hL)
          (Equiv.refl ℤˣ)
        packet7C3ConjugateModes e (nativeReceivingTransfer D g L j X) =
          nativeReceivingTransfer D g L j (packet7C3ConjugateModes e X) := by
  obtain ⟨γ, hγ, hUV⟩ := packet7C3NativeUVRestart_conjugateModes D
  refine ⟨γ, hγ, ?_⟩
  intro g hg L hL hSide j hReal X e
  let c := packet7InitialRadius D
  let P := packet7C3Parameters D
  let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
  let z (k : ℕ) := nativeStepRatio D g k
  have hReflection (k : ℕ) (hk : k ≤ j) :
      packet7C3ConjugateModes e (V k L) = V k L := by
    induction k with
    | zero => exact (hUV g L hg hL hSide).1
    | succ k ih =>
      have hk' := (Nat.le_succ k).trans hk
      have hz : star (z k) = z k := Complex.conj_eq_iff_im.mpr (hReal k hk')
      have h := packet7C3ConjugateModes_nativeShell_reflect P (packet7InitialRadius_pos D)
        hL k (z k) (V k L)
      change packet7C3ConjugateModes e (V (k + 1) L) =
        logNormalized (partialWick (P.shellCovariance c L k (star (z k)))
          (expTrunc (substitute (gmt20NativeShellInput P c L (star (z k))
            (packet7C3ConjugateModes e (V k L)))))) at h
      rw [hz, ih hk'] at h
      exact h
  exact nativeReceivingTransfer_conjugateReflect_of_invariant D g j hL X
    (hReal j le_rfl) (hReflection j le_rfl)

end TiltedIsing.Impl.Reference.Packet7R1
