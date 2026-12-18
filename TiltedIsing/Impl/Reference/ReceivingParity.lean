-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ReceivingInteraction
public import TiltedIsing.Impl.Grassmann.Even
import TiltedIsing.Impl.Reference.GMT17PureLocalFirstReadout
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
import TiltedIsing.Impl.RG.ReferenceUVGaussianParity
import Mathlib.Tactic

/-! # Parity of the native receiving exponent and insertion -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG TwoBlock

/-- Linear substitution of exterior generators commutes with negating all generators. -/
theorem parityMap_exteriorMap {M N : Type*}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (f : M →ₗ[ℂ] N) (x : ExteriorAlgebra ℂ M) :
    parityMap N (ExteriorAlgebra.map f x) = ExteriorAlgebra.map f (parityMap M x) := by
  change ((parityMap N).comp (ExteriorAlgebra.map f)) x =
    ((ExteriorAlgebra.map f).comp (parityMap M)) x
  simp only [parityMap, ExteriorAlgebra.map_comp_map, LinearMap.neg_comp, LinearMap.comp_neg,
    LinearMap.id_comp, LinearMap.comp_id]

private theorem parityMap_basis {m : ℕ} (S : Finset (Fin (4*m))) :
    parityMap _ (basis m S) = (-1 : ℂ) ^ S.card • basis m S := by
  simp only [basis_eq_ιMulti_self, parityMap_ιMulti]

/-- The native field division scales each homogeneous component and
therefore commutes with parity. -/
theorem parityMap_rescaleEven {m : ℕ} (d : ℂ) (X : Alg m) :
    parityMap _ (rescaleEven d X) = rescaleEven d (parityMap _ X) := by
  change ((parityMap _).toLinearMap.comp (rescaleEven d)) X =
    ((rescaleEven d).comp (parityMap _).toLinearMap) X
  apply DFunLike.congr_fun
  apply (basis m).ext
  intro S
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, parityMap_basis,
    rescaleEven, Module.Basis.constr_basis, map_smul]
  exact smul_comm _ _ _

/-- Absorbed Wick integration preserves parity on the native finite carrier. -/
theorem parityMap_partialWick {m : ℕ} (g : Fin m → ℂ) (X : Alg m) :
    parityMap _ (partialWick g X) = partialWick g (parityMap _ X) := by
  have hφ (Y : Algebra m) : parityMap _ (phiEmbed Y) = phiEmbed (parityMap _ Y) := by
    unfold phiEmbed
    exact parityMap_exteriorMap _ _
  have hS : parityMap _ (splitAlg X) = splitAlg (parityMap _ X) := by
    unfold splitAlg
    exact parityMap_exteriorMap _ _
  simp only [partialWick_eq_external, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hφ,
    ← externalCovarianceFunctional_parityMap, hS]

/-- The native incoming rescaling and split into internal and external
fields leave a parity-fixed insertion even. This is the parity used in
the ordered one-source cumulant formula. -/
theorem parityMap_split_substitute_rescaleEven {m : ℕ} (d : ℂ) {J : Alg m}
    (hJ : parityMap _ J = J) :
    parityMap _ (splitAlg (substitute (rescaleEven d J))) = splitAlg (substitute (rescaleEven d J)) := by
  unfold splitAlg substitute
  rw [parityMap_exteriorMap, parityMap_exteriorMap, parityMap_rescaleEven, hJ]

private theorem parityMap_phiMode (c L : ℝ) (plus : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
    parityMap _ (GMT20Parameters.phiMode c L plus n w) = -GMT20Parameters.phiMode c L plus n w := by
  unfold GMT20Parameters.phiMode
  split_ifs
  · simp [phi, gen, parityMap, ExteriorAlgebra.map_apply_ι]
  · simp

private theorem parityMap_localQuadratic (c L : ℝ)
    (ν : ℤˣ → ℂ) (d : ℤˣ → ℂ × ℂ) :
    parityMap _ (GMT20Parameters.localQuadratic c L ν d) = GMT20Parameters.localQuadratic c L ν d := by
  simp [GMT20Parameters.localQuadratic, map_smul, map_sum, map_mul, parityMap_phiMode]

private theorem parityMap_expTrunc {m : ℕ} {X : Alg m} (hX : parityMap _ X = X) :
    parityMap _ (expTrunc X) = expTrunc X := by
  simp only [expTrunc, map_sum, map_smul, map_pow, hX]

private theorem parityMap_logNormalized {m : ℕ} {W : Alg m} (hW : parityMap _ W = W) :
    parityMap _ (logNormalized W) = logNormalized W := by
  simp only [logNormalized, map_sum, map_smul, map_pow, map_sub, map_one, hW]

private theorem parityMap_coeff_limit {m : ℕ} (X : ℤ → Alg m)
    (hX : ∀ i, parityMap _ (X i) = X i) :
    let Y := ∑ S : Finset (Fin (4*m)),
      (Filter.limUnder Filter.atTop fun i => (basis m).repr (X i) S) • basis m S
    parityMap _ Y = Y := by
  intro Y
  have hc (S : Finset (Fin (4*m))) (x : Alg m) :
      (basis m).coord S (parityMap _ x) = (-1 : ℂ) ^ S.card * (basis m).coord S x := by
    change ((basis m).coord S ∘ₗ (parityMap _).toLinearMap) x =
      (((-1 : ℂ) ^ S.card) • (basis m).coord S) x
    apply DFunLike.congr_fun
    apply (basis m).ext
    intro T
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, parityMap_basis, map_smul, coord_basis,
      smul_eq_mul, LinearMap.smul_apply]
    split_ifs with h
    · simp [h]
    · simp
  dsimp only [Y]
  rw [map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [map_smul, parityMap_basis]
  by_cases hS : Even S.card
  · rw [hS.neg_one_pow, one_smul]
  · have hodd : Odd S.card := Nat.not_even_iff_odd.mp hS
    have hz (i : ℤ) : (basis m).repr (X i) S = 0 := by
      have h := hc S (X i)
      rw [hX i, hodd.neg_one_pow, neg_one_mul] at h
      change (basis m).coord S (X i) = 0
      linear_combination h / 2
    simp [hz, Filter.Tendsto.limUnder_eq tendsto_const_nhds]

open GMT20Parameters

private theorem parityMap_nativeUVVertex (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    (v : GMT20NativePotential) (g : ℂ) (L : ℝ) (N : ℤ) :
    parityMap _ (gmt20NativeUVVertex P χ v g L N) = gmt20NativeUVVertex P χ v g L N := by
  classical
  let b := gmt20NativeUVRadius N
  let f (s : Bool) (k : ℤ × ℤ) (w : ℤˣ) :=
    if χ.cutoff P L N k = 0 then 0 else phiMode b L s k w
  have hf (s : Bool) (k : ℤ × ℤ) (w : ℤˣ) : parityMap _ (f s k w) = -f s k w := by
    unfold f
    split_ifs
    · simp
    · exact parityMap_phiMode b L s k w
  let U := (g / (L : ℂ)^6) • ∑ a ∈ irModes b L, ∑ d ∈ irModes b L, ∑ k ∈ irModes b L,
    v.fourier (adaptedMode L a - adaptedMode L d) •
      (f true a 1 * f false d 1 * f true k (-1) * f false (a - d + k) (-1))
  change parityMap _ U = U
  simp only [U, map_sum, map_smul, map_mul, hf, neg_mul_neg, mul_neg, neg_mul, neg_neg]

private theorem parityMap_nativeUVWeight (P : GMT20Parameters) (χ : GMT20NativeUVProfile) (c : ℝ)
    (v : GMT20NativePotential) (g : ℂ) (L : ℝ) (N : ℤ) :
    parityMap _ (gmt20NativeUVWeight P χ c v g L N) = gmt20NativeUVWeight P χ c v g L N := by
  classical
  have hV := parityMap_nativeUVVertex P χ v g L N
  have hS : parityMap _ (substitute (gmt20NativeUVVertex P χ v g L N)) =
      substitute (gmt20NativeUVVertex P χ v g L N) := by
    unfold substitute
    rw [parityMap_exteriorMap, hV]
  unfold gmt20NativeUVWeight gmt20NativeRestrictModes
  rw [parityMap_exteriorMap, parityMap_partialWick, parityMap_expTrunc hS]

/-- The ordinary finite-period native potential is even through UV removal
and every subsequent step. The proof checks the restarted coefficient on
each ordered exterior word, including the odd words. -/
theorem parityMap_gmt20NativePotential (P : GMT20Parameters) (χ : GMT20NativeUVProfile) (c : ℝ)
    (v : GMT20NativePotential) (g : ℂ) (j : ℕ) (L : ℝ) :
    parityMap _ (gmt20NativePotential P χ c v g j L) = gmt20NativePotential P χ c v g j L := by
  induction j with
  | zero =>
    rw [gmt20NativePotential, gmt20NativeUVRestart]
    exact parityMap_coeff_limit _ (fun N => parityMap_logNormalized (parityMap_nativeUVWeight P χ c v g L N))
  | succ j ih =>
    rw [gmt20NativePotential]
    apply parityMap_logNormalized
    rw [parityMap_partialWick]
    congr 1
    apply parityMap_expTrunc
    unfold substitute gmt20NativeShellInput
    rw [parityMap_exteriorMap, parityMap_rescaleEven, map_sub, ih, parityMap_localQuadratic]

private theorem parityMap_nativeLogInsertion {m : ℕ} {W J : Alg m}
    (hW : parityMap _ W = W) (hJ : parityMap _ J = J) :
    parityMap _ (gmt20NativeLogInsertion W J) = gmt20NativeLogInsertion W J := by
  simp only [gmt20NativeLogInsertion, map_sub, map_mul, map_smul, map_sum, map_pow, map_one,
    AlgHom.commutes, hW, hJ]

private theorem parityMap_nativeShellExponent (P : GMT20Parameters) (c L : ℝ) (z : ℂ)
    {V : Alg (irDim c L)} (hV : parityMap _ V = V) :
    parityMap _ (substitute (gmt20NativeShellInput P c L z V)) =
      substitute (gmt20NativeShellInput P c L z V) := by
  unfold substitute gmt20NativeShellInput
  rw [parityMap_exteriorMap, parityMap_rescaleEven, map_sub, hV, parityMap_localQuadratic]

/-- The one-source UV and IR steps preserve the actual inserted parity.
Both the UV denominator and the subtracted scalar use the unmarked run. -/
theorem parityMap_gmt20NativeSourcePotential (P : GMT20Parameters) (χ : GMT20NativeUVProfile) (c : ℝ)
    (v : GMT20NativePotential) (g : ℂ) (a b : ℤˣ) (j : ℕ) (L : ℝ) :
    parityMap _ (gmt20NativeSourcePotential P χ c v g a b j L) =
      gmt20NativeSourcePotential P χ c v g a b j L := by
  induction j with
  | zero =>
    rw [gmt20NativeSourcePotential]
    apply parityMap_coeff_limit
    intro N
    let X := substitute (gmt20NativeUVVertex P χ v g L N)
    let J := gmt20NativeUVInsertion P χ L N a b
    have hV := parityMap_nativeUVVertex P χ v g L N
    have hX : parityMap _ X = X := by unfold X substitute; rw [parityMap_exteriorMap, hV]
    have hJ : parityMap _ J = J := by
      simp only [J, gmt20NativeUVInsertion, map_sum, map_smul]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      split_ifs
      · simp
      · simp only [map_mul, parityMap_phiMode, neg_mul_neg]
    apply parityMap_nativeLogInsertion (parityMap_nativeUVWeight P χ c v g L N)
    unfold gmt20NativeRestrictModes
    rw [parityMap_exteriorMap, parityMap_partialWick, map_mul, parityMap_expTrunc hX]
    unfold substitute
    rw [parityMap_exteriorMap, hJ]
    rfl
  | succ j ih =>
    rw [gmt20NativeSourcePotential]
    dsimp only
    have hx := parityMap_nativeShellExponent P c L
      (P.scalarRatio (limitLocalValues c (gmt20NativePotential P χ c v g j)))
      (parityMap_gmt20NativePotential P χ c v g j L)
    have hw := parityMap_expTrunc hx
    apply parityMap_nativeLogInsertion
    · rw [parityMap_partialWick, hw]
    · rw [parityMap_partialWick, map_mul, hw]
      unfold substitute
      rw [parityMap_exteriorMap, parityMap_rescaleEven, ih]

/-- The actual split ordinary exponent is a parity-fixed input to the
one-source BBF cumulant. -/
theorem parityMap_split_nativeReceivingExponent (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (j : ℕ) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let X := substitute (gmt20NativeShellInput P c L (nativeStepRatio D g j)
      (gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j L))
    parityMap _ (splitAlg X) = splitAlg X := by
  intro c P X
  have h := parityMap_nativeShellExponent P c L (nativeStepRatio D g j)
    (parityMap_gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j L)
  unfold splitAlg
  exact (parityMap_exteriorMap _ X).trans (congrArg (ExteriorAlgebra.map _) h)

/-- The source unit subtracted by the finite receiving projection is even. -/
theorem parityMap_nativeSourceUnit (D : AdaptedInfraredCutoffData) (g : ℂ)
    (w : ℤˣ) (L : ℝ) (j : ℕ) :
    parityMap _ (nativeSourceUnit D g w L j) = nativeSourceUnit D g w L j := by
  simp only [nativeSourceUnit, map_smul, parityMap_localQuadratic]

/-- The finite receiving remainder preserves parity of the incoming
insertion, including its local projection in outgoing units. -/
theorem parityMap_nativeReceivingRemainder (D : AdaptedInfraredCutoffData) (g : ℂ)
    (w : ℤˣ) (L : ℝ) (j : ℕ) {V : Alg (irDim (packet7InitialRadius D) L)}
    (hV : parityMap _ V = V) :
    parityMap _ (nativeReceivingRemainder D g w L j V) = nativeReceivingRemainder D g w L j V := by
  have hx := parityMap_nativeShellExponent (packet7C3Parameters D) (packet7InitialRadius D) L
    (nativeStepRatio D g j) (parityMap_gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) packet7Gaussian g j L)
  have hw := parityMap_expTrunc hx
  simp only [nativeStepRatio] at hw
  have ht : parityMap _ (nativeReceivingTransfer D g L j V) = nativeReceivingTransfer D g L j V := by
    simp only [nativeReceivingTransfer, nativeSourceTransfer, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      logInsertionLinear_apply, AlgHom.toLinearMap_apply]
    apply parityMap_nativeLogInsertion (by rw [parityMap_partialWick, hw])
    rw [parityMap_partialWick, map_mul, hw]
    unfold substitute
    rw [parityMap_exteriorMap, parityMap_rescaleEven, hV]
  simp only [nativeReceivingRemainder, trimSourceTransfer, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.smulRight_apply, map_sub, map_smul, ht, parityMap_nativeSourceUnit]

/-- One fixed calibrated initial source has the same parity as the
native uncalibrated insertion. -/
theorem parityMap_nativeCalibratedInsertion (D : AdaptedInfraredCutoffData) (g : ℂ)
    (w : ℤˣ) (L : ℝ) (j : ℕ) :
    parityMap _ (nativeCalibratedInsertion D g w L j) = nativeCalibratedInsertion D g w L j := by
  simp only [nativeCalibratedInsertion, map_smul, parityMap_gmt20NativeSourcePotential]

end TiltedIsing.Impl.Reference.Packet7R1
