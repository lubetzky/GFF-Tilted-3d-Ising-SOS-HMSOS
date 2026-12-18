-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardUVWeightTransport
public import TiltedIsing.Impl.RG.WardNormalizedWeightDerivative
import all TiltedIsing.Impl.Reference.SelectedCenteredResponse
import all TiltedIsing.Impl.Reference.C3WardLabelledLog
import all TiltedIsing.Impl.Reference.C3WardEven
import TiltedIsing.Impl.RG.DressedReferenceParity

/-! # Normalized signed UV marks at a finite cutoff -/

public section

open Filter
open scoped SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TwoBlock GMT20Parameters Packet7R1 TiltedIsing.Impl.Grassmann

attribute [local instance] responseFinite responseRing responseAlgebra responseAddGroup
  responseContinuousSMul

private theorem ward_hasDerivAt_of_readouts {m : ℕ} {f : ℂ → Alg m} {A : Alg m}
    (h : ∀ E : Alg m →ₗ[ℂ] ℂ, HasDerivAt (fun t => E (f t)) (E A) 0) :
    HasDerivAt f A 0 := by
  let b := basis m
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun S _ =>
    ((1 : ℂ →L[ℂ] ℂ).smulRight (b S)).hasFDerivAt.comp_hasDerivAt 0 (h (b.coord S)))
  exact (hsum.congr_deriv (b.sum_repr A)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => (b.sum_repr (f t)).symm)

private theorem ward_readout_normalizedLog {m : ℕ}
    (Z₀ : ℂ → ℂ → Alg m) (A : ℂ → Alg m) (B M : Alg m) (E : Alg m →ₗ[ℂ] ℂ)
    (hleft : ∀ t, HasDerivAt (fun s => Z₀ s t) (A t) 0)
    (hright : HasDerivAt (Z₀ 0) B 0) (hmixed : HasDerivAt A M 0)
    (hComm : ∀ t, Commute (Z₀ 0 t) (A t)) (hB : Commute (Z₀ 0 0) B)
    (hAB : Commute (A 0) B) (hVac' : scalarPart (Z₀ 0 0) ≠ 0)
    {W : Packet7C3MarkedWeight m} (hW : ⟨Z₀ 0 0, A 0, B, M⟩ = W) :
    let Z (s t : ℂ) := E (logNormalized (Z₀ s t))
    deriv (fun s => Z s 0) 0 = E W.normalizedMarks.1 ∧
      deriv (Z 0) 0 = E W.normalizedMarks.2.1 ∧
      deriv (fun t => deriv (fun s => Z s t) 0) 0 = E W.normalizedMarks.2.2 := by
  intro Z
  obtain ⟨h₁, h₂, h₁₂⟩ := normalizedWickLog_derivatives_of_twoLabels Z₀ A B M
    hleft hright hmixed hComm hB hAB hVac'
  change HasDerivAt _ (Packet7C3MarkedWeight.normalizedMarks ⟨Z₀ 0 0, A 0, B, M⟩).1 0 at h₁
  change HasDerivAt _ (Packet7C3MarkedWeight.normalizedMarks ⟨Z₀ 0 0, A 0, B, M⟩).2.1 0 at h₂
  change HasDerivAt _ (Packet7C3MarkedWeight.normalizedMarks ⟨Z₀ 0 0, A 0, B, M⟩).2.2 0 at h₁₂
  rw [hW] at h₁ h₂ h₁₂
  let e := E.toContinuousLinearMap
  have he (t : ℂ) (h : scalarPart (Z₀ 0 t) ≠ 0) :
      deriv (fun s => E (logNormalized (Z₀ s t))) 0 =
        E (deriv (fun s => logNormalized (Z₀ s t)) 0) := by
    have hd := hasDerivAt_normalizedWickLog (hleft t) h (hComm t)
    exact (e.hasFDerivAt.comp_hasDerivAt 0 hd).deriv.trans (congrArg E hd.deriv.symm)
  have hnear : ∀ᶠ t in 𝓝 (0 : ℂ), scalarPart (Z₀ 0 t) ≠ 0 :=
    ((scalarPart (m := m)).toContinuousLinearMap.continuous.continuousAt.comp
      hright.continuousAt).eventually_ne hVac'
  refine ⟨(e.hasFDerivAt.comp_hasDerivAt 0 h₁).deriv,
    (e.hasFDerivAt.comp_hasDerivAt 0 h₂).deriv, ?_⟩
  have hEq : (fun t => deriv (fun s => E (logNormalized (Z₀ s t))) 0) =ᶠ[𝓝 0]
      (fun t => E (deriv (fun s => logNormalized (Z₀ s t)) 0)) := hnear.mono he
  exact hEq.deriv_eq.trans (e.hasFDerivAt.comp_hasDerivAt 0 h₁₂).deriv

private theorem ward_even_of_sign {m : ℕ} {X : Alg m} (h : wardSign m X = X) :
    Packet9ReferenceEven X := by
  have hd : diagGen (m := m) (fun _ => (-1 : ℂ)) = (-1 : ℂ) • LinearMap.id := by
    ext x i
    rfl
  simpa only [wardSign, torus, hd, neg_one_smul, Packet9ReferenceEven, parityMap] using h

private theorem ward_even_restricted_weight (R c L : ℝ) (C : Fin (irDim R L) → ℂ)
    (V Y : Alg (irDim R L)) (hV : wardSign _ V = V) (hY : wardSign _ Y = Y) :
    Packet9ReferenceEven (gmt20NativeRestrictModes R c L (partialWick C
      (expTrunc (substitute V) * expTrunc (substitute Y)))) := by
  apply ward_even_of_sign
  have hRestrict (X : Alg (irDim R L)) :
      wardSign _ (gmt20NativeRestrictModes R c L X) =
        gmt20NativeRestrictModes R c L (wardSign _ X) := by
    unfold gmt20NativeRestrictModes
    exact wardSign_map _ _
  rw [hRestrict, wardSign_partialWick, map_mul, wardSign_exp _ hV, wardSign_exp _ hY]

/-- The finite cutoff log on the signed run has exactly the three
normalized, retained Ward marks for the same two tested profiles. -/
theorem packet8WardSignedUVLog_normalizedDerivatives (D : AdaptedInfraredCutoffData)
    (g L : ℝ) (hL : 0 < L) (N : ℤ)
    (a b : Bool) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ))
    (E : Alg (irDim (packet7InitialRadius D) L) →ₗ[ℂ] ℂ) :
    let J := packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂
    let f₁ := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₁)
    let f₂ := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₂)
    let W := packet7C3WardUVWeight D (g : ℂ) L N
      (packet8ChiralitySign a) (packet8ChiralitySign b) f₁ f₂
    let Z (s t : ℂ) := E (logNormalized (gmt20SignedUVWeight (packet7C3Parameters D)
      packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian (g : ℂ)
      (packet9BareProfileFourier J (packet9InitialDensity D g)) L N ![s, t]))
    scalarPart W.ordinary ≠ 0 →
    deriv (fun s => Z s 0) 0 = E W.normalizedMarks.1 ∧
      deriv (Z 0) 0 = E W.normalizedMarks.2.1 ∧
      deriv (fun t => deriv (fun s => Z s t) 0) 0 = E W.normalizedMarks.2.2 := by
  intro J f₁ f₂ W Z hVac
  let P := packet7C3Parameters D
  let c := packet7InitialRadius D
  let R := gmt20NativeUVRadius N
  let F := (gmt20NativeRestrictModes R c L).toLinearMap.comp
    (partialWick (gmt20NativeUVCovariance P packet7C3UVProfile c L N))
  let V := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian (g : ℂ) L N
  let U := expTrunc (substitute V)
  let X₀ := packet7C3WardTestedDensity D (g : ℂ) L N (packet8ChiralitySign a) f₁
  let Y₀ := packet7C3WardTestedDensity D (g : ℂ) L N (packet8ChiralitySign b) f₂
  let X := substitute X₀
  let Y := substitute Y₀
  let Z₀ (s t : ℂ) := F (U * expTrunc (s • X + t • Y))
  let A (t : ℂ) := F (U * X * expTrunc (t • Y))
  have hX : scalarPart X = 0 :=
    (scalarPart_substitute _).trans (testedDensity_scalar D _ L N _ _)
  have hY : scalarPart Y = 0 :=
    (scalarPart_substitute _).trans (testedDensity_scalar D _ L N _ _)
  have hXY : Commute X Y := (testedDensity_commute D (g : ℂ) L N
    (packet8ChiralitySign a) f₁ Y₀).map substitute
  have hleft (t : ℂ) : HasDerivAt (fun s => Z₀ s t) (A t) 0 := by
    apply ward_hasDerivAt_of_readouts
    intro Q
    have h := readout_expTrunc_smul_hasDerivAt
      (((Q.comp F).comp (LinearMap.mulLeft ℂ U)).comp
        (LinearMap.mulRight ℂ (expTrunc (t • Y)))) X hX
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      ← mul_assoc] at h
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    change Q (F (U * expTrunc (s • X + t • Y))) =
      Q (F (U * expTrunc (s • X) * expTrunc (t • Y)))
    rw [expTrunc_add_of_commute ((hXY.smul_left s).smul_right t)
      (by rw [map_smul, hX, smul_zero]) (by rw [map_smul, hY, smul_zero]), mul_assoc]
  have hright : HasDerivAt (Z₀ 0) W.right 0 := by
    apply ward_hasDerivAt_of_readouts
    intro Q
    change HasDerivAt (fun t => Q (Z₀ 0 t)) (Q (F (U * Y))) 0
    simpa only [Z₀, zero_smul, zero_add, LinearMap.comp_apply, LinearMap.mulLeft_apply] using
      readout_expTrunc_smul_hasDerivAt ((Q.comp F).comp (LinearMap.mulLeft ℂ U)) Y hY
  have hmixed : HasDerivAt A W.mixed 0 := by
    apply ward_hasDerivAt_of_readouts
    intro Q
    change HasDerivAt (fun t => Q (A t)) (Q (F (U * X * Y))) 0
    exact readout_expTrunc_smul_hasDerivAt ((Q.comp F).comp (LinearMap.mulLeft ℂ (U * X))) Y hY
  have hOrd : Z₀ 0 0 = W.ordinary := by
    simp only [Z₀, zero_smul, add_zero, expTrunc_zero, mul_one]
    rfl
  have hA : A 0 = W.left := by simp only [A, zero_smul, expTrunc_zero, mul_one]; rfl
  have hVsign : wardSign _ V = V := wardSign_uvVertex P packet7C3UVProfile
    packet7Gaussian (g : ℂ) L N
  have hYsign : wardSign _ Y₀ = Y₀ := wardSign_density D (g : ℂ) L N
    (packet8ChiralitySign b) f₂
  have hev (t : ℂ) : Packet9ReferenceEven (Z₀ 0 t) := by
    simp only [Z₀, zero_smul, zero_add, F, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [show t • Y = substitute (t • Y₀) from (map_smul substitute t Y₀).symm]
    exact ward_even_restricted_weight R c L _ V (t • Y₀) hVsign (by rw [map_smul, hYsign])
  have hleftEven : Packet9ReferenceEven W.left :=
    ward_even_of_sign (wardSign_uvWeight D (g : ℂ) L N
      (packet8ChiralitySign a) (packet8ChiralitySign b) f₁ f₂).2.1
  have hAB : Commute (A 0) W.right := by rw [hA]; exact hleftEven.commute _
  have hW : (⟨Z₀ 0 0, A 0, W.right, W.mixed⟩ : Packet7C3MarkedWeight _) = W := by
    rw [hOrd, hA]
  have hVac' : scalarPart (Z₀ 0 0) ≠ 0 := hOrd ▸ hVac
  have hZ : Z = fun s t => E (logNormalized (Z₀ s t)) := by
    funext s t
    simpa only [J, P, c, R, F, U, V, X, X₀, Y, Y₀, f₁, f₂, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Z, Z₀] using
      congrArg (fun B => E (logNormalized B)) (packet8WardSignedUVWeight_eq D g L hL N a b J₁ J₂ ![s, t])
  rw [hZ]
  exact ward_readout_normalizedLog Z₀ A W.right W.mixed E hleft hright hmixed
    (fun t => (hev t).commute _) ((hev 0).commute _) hAB hVac' hW

end TiltedIsing.Impl.RG.Weak51
