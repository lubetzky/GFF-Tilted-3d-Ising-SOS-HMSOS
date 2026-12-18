-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ReceivingInteraction
import Mathlib.Tactic

/-! # Signed separation of the contractions at a native receiving shell -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

private theorem coord_rescaleEven {m : ℕ} (a : ℂ) (X : Alg m)
    (S : Finset (Fin (4 * m))) :
    (basis m).coord S (rescaleEven a X) = a ^ (S.card / 2) * (basis m).coord S X := by
  have h : (basis m).coord S ∘ₗ rescaleEven a =
      (a ^ (S.card / 2)) • (basis m).coord S := by
    apply (basis m).ext
    intro U
    simp only [LinearMap.comp_apply, rescaleEven, Module.Basis.constr_basis,
      LinearMap.smul_apply, map_smul, smul_eq_mul, Module.Basis.coord_apply]
    by_cases h : S = U
    · subst U
      simp
    · simp [Module.Basis.repr_self, Finsupp.single_eq_of_ne h]
  exact LinearMap.congr_fun h X

/-- The diagonal quadratic probe of the uncontracted carry is the incoming
probe multiplied by the outgoing inverse field ratio. -/
theorem nativeOutgoingProbe_rescale (D : AdaptedInfraredCutoffData) (g : ℂ)
    (w : ℤˣ) (L : ℝ) (j : ℕ) (X : Alg (irDim (packet7InitialRadius D) L)) :
    nativeOutgoingProbe D g w L (j + 1) (rescaleEven (nativeDivisor D g j)⁻¹ X) =
      nativeCarry D j g * nativeOutgoingProbe D g w L j X := by
  classical
  simp only [nativeOutgoingProbe, nativeCarry, nativeSourceProbe]
  split
  · rename_i hn
    simp only [LinearMap.smul_apply, smul_eq_mul, coord_rescaleEven]
    rw [Finset.card_pair (phiIdx_false_lt_true _).ne', show (2 : ℕ) / 2 = 1 by decide,
      pow_one]
    ring
  · simp

/-- Remainder propagation stays in the kernel of the outgoing density probe
whenever its local unit has probe one. -/
theorem nativeOutgoingProbe_receivingRemainder (D : AdaptedInfraredCutoffData) (g : ℂ)
    (w : ℤˣ) {L : ℝ} (hL : 0 < L)
    (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (j : ℕ) (hnext : nativeDivisor D g (j + 1) ≠ 0)
    (X : Alg (irDim (packet7InitialRadius D) L)) :
    nativeOutgoingProbe D g w L (j + 1) (nativeReceivingRemainder D g w L j X) = 0 := by
  simp only [nativeReceivingRemainder, trimSourceTransfer, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.smulRight_apply, map_sub, map_smul,
    nativeOutgoingProbe_unit w hL hn (j + 1) hnext, smul_eq_mul, mul_one, sub_self]

/-- The signed self-contraction contribution with the ordinary weight set
to one. Subtract the degree-preserving carry before applying a readout. -/
@[expose] noncomputable def nativeSelfContraction (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (j : ℕ) (X : Alg (irDim (packet7InitialRadius D) L)) :
    Alg (irDim (packet7InitialRadius D) L) :=
  let A := rescaleEven (nativeDivisor D g j)⁻¹ X
  gmt20NativeLogInsertion 1 (partialWick (nativeReceivingCovariance D g L j) (substitute A)) - A

private theorem logInsertion_eq_carry_add_contractions {m n : ℕ}
    (F : Alg m →ₗ[ℂ] Alg n) (hF : F 1 = 1) (U J : Alg m) (A : Alg n)
    (hW : scalarPart (F U) ≠ 0) :
    gmt20NativeLogInsertion (F U) (F (U * J)) = A +
      ((gmt20NativeLogInsertion 1 (F J) - A) +
        gmt20NativeLogInsertion (F U) (F ((U - 1) * J) - F (U - 1) * F J)) := by
  have h := logInsertion_sub_free_eq F hF U J hW
  dsimp only at h
  exact (sub_eq_iff_eq_add.mp h).trans (by abel)

/-- On an arbitrary incoming source, the finite native transfer splits into
uncontracted carry, signed self-contractions, and the signed term with an
ordinary interaction. The vacuum guard is on this exact shell. -/
theorem nativeReceivingTransfer_eq_carry_add_contractions (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (j : ℕ) (X : Alg (irDim (packet7InitialRadius D) L))
    (hW : nativeReceivingVacuum D g L j ≠ 0) :
    nativeReceivingTransfer D g L j X = rescaleEven (nativeDivisor D g j)⁻¹ X +
      (nativeSelfContraction D g L j X + nativeInteractionInsertion D g L j X) := by
  let F := partialWick (nativeReceivingCovariance D g L j)
  let U := nativeReceivingWeight D g L j
  let A := rescaleEven (nativeDivisor D g j)⁻¹ X
  have hW' : scalarPart (F U) ≠ 0 := hW
  simpa only [nativeReceivingTransfer, nativeSourceTransfer, nativeSelfContraction,
    nativeInteractionInsertion, F, U, A, nativeReceivingCovariance, nativeReceivingWeight,
    nativeStepRatio, nativeDivisor, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    AlgHom.toLinearMap_apply, logInsertionLinear_apply] using
    logInsertion_eq_carry_add_contractions F (partialWick_one _) U (substitute A) A hW'

/-- An incoming signed remainder contributes to the next local coefficient
only through the contracted terms. The local subtraction is used before
taking absolute values (the proof of Proposition 5.31 [`prop:source-flow-bound`]; the proof of Proposition 5.50 [`thm:sharp-source-flow`]). -/
theorem nativeOutgoingProbe_transfer_of_remainder (D : AdaptedInfraredCutoffData)
    (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ) (X : Alg (irDim (packet7InitialRadius D) L))
    (hX : nativeOutgoingProbe D g w L j X = 0) (hW : nativeReceivingVacuum D g L j ≠ 0) :
    nativeOutgoingProbe D g w L (j + 1) (nativeReceivingTransfer D g L j X) =
      nativeOutgoingProbe D g w L (j + 1)
        (nativeSelfContraction D g L j X + nativeInteractionInsertion D g L j X) := by
  rw [nativeReceivingTransfer_eq_carry_add_contractions D g L j X hW, map_add,
    nativeOutgoingProbe_rescale, hX, mul_zero, zero_add]

/-- The incoming probe remains zero throughout a signed remainder history,
including the history of length zero at its birth. -/
theorem nativeOutgoingProbe_evolution_of_remainder (D : AdaptedInfraredCutoffData)
    (g : ℂ) (w : ℤˣ) {L : ℝ} (hL : 0 < L)
    (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    {t j : ℕ} (ht : t ≤ j) (hdiv : ∀ i, t < i → i ≤ j → nativeDivisor D g i ≠ 0)
    (X : Alg (irDim (packet7InitialRadius D) L)) (hX : nativeOutgoingProbe D g w L t X = 0) :
    nativeOutgoingProbe D g w L j
      (sourceRemainderEvolution (nativeReceivingRemainder D g w L) t j X) = 0 := by
  rcases ht.eq_or_lt with rfl | hlt
  · simpa only [sourceRemainderEvolution_self, LinearMap.id_apply] using hX
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [sourceRemainderEvolution, ite_eq_left (by omega : t ≤ i), LinearMap.comp_apply]
    exact nativeOutgoingProbe_receivingRemainder D g w hL hn i (hdiv _ hlt le_rfl) _

/-- Even at the maximal lag, the initial column is the receiving probe of
the signed contractions. The finite UV endpoint is centered at the same
incoming probe used for subsequent subtractions. -/
theorem nativeInitialColumn_eq_receiving_contractions (D : AdaptedInfraredCutoffData)
    (g : ℂ) (w : ℤˣ) {L : ℝ} (hL : 0 < L)
    (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (j : ℕ) (hdiv : ∀ i ≤ j, nativeDivisor D g i ≠ 0) (hW : nativeReceivingVacuum D g L j ≠ 0) :
    let X := sourceRemainderEvolution (nativeReceivingRemainder D g w L) 0 j
      (nativeCalibratedInsertion D g w L 0 - nativeFiniteDensity D g w L 0 • nativeSourceUnit D g w L 0)
    nativeInitialColumn D g w L j = nativeOutgoingProbe D g w L (j + 1)
      (nativeSelfContraction D g L j X + nativeInteractionInsertion D g L j X) := by
  intro X
  have hzero : nativeOutgoingProbe D g w L 0
      (nativeCalibratedInsertion D g w L 0 - nativeFiniteDensity D g w L 0 •
        nativeSourceUnit D g w L 0) = 0 := by
    simp only [map_sub, map_smul, nativeOutgoingProbe_unit w hL hn 0 (hdiv 0 (Nat.zero_le _)),
      smul_eq_mul, mul_one, nativeFiniteDensity, sub_self]
  exact nativeOutgoingProbe_transfer_of_remainder D g w L j X
    (nativeOutgoingProbe_evolution_of_remainder D g w hL hn (Nat.zero_le j)
      (fun i _ hi => hdiv i hi) _ hzero) hW

/-- A positive-lag local birth also contributes only through the signed
receiving contractions. The direct birth carry stays outside the history. -/
theorem nativeBirthColumn_eq_receiving_contractions_of_lt (D : AdaptedInfraredCutoffData)
    (g : ℂ) (w : ℤˣ) {L : ℝ} (hL : 0 < L)
    (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    {t j : ℕ} (ht : t < j) (hdiv : ∀ i, t < i → i ≤ j → nativeDivisor D g i ≠ 0)
    (hW : nativeReceivingVacuum D g L j ≠ 0) :
    let X := sourceRemainderEvolution (nativeReceivingRemainder D g w L) (t + 1) j
      (nativeReceivingRemainder D g w L t (nativeSourceUnit D g w L t))
    nativeBirthColumn D g w L j t = nativeOutgoingProbe D g w L (j + 1)
      (nativeSelfContraction D g L j X + nativeInteractionInsertion D g L j X) := by
  intro X
  rw [nativeBirthColumn, ite_eq_right ht.ne]
  exact nativeOutgoingProbe_transfer_of_remainder D g w L j X
    (nativeOutgoingProbe_evolution_of_remainder D g w hL hn ht
      (fun i hi hj => hdiv i (by omega) hj) _
      (nativeOutgoingProbe_receivingRemainder D g w hL hn t (hdiv _ (Nat.lt_succ_self t) ht) _)) hW

end TiltedIsing.Impl.Reference.Packet7R1
