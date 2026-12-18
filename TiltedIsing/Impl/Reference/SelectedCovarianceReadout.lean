-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredReadout
import all TiltedIsing.Impl.Reference.SelectedCenteredReadout
import all TiltedIsing.Impl.Reference.FreeInsertion
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! # Covariance marking for a selected centered shell readout

At an outgoing coordinate excluding the inserted mode, the two source
fields must both be integrated. The disconnected term then cancels the
unchanged covariance contribution before taking absolute values
(the proof of Proposition 5.31 [`prop:source-flow-bound`]).
-/

public section

open Filter Finset
open scoped BigOperators Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

private theorem basis_mul_xiPair_of_fresh {m : ℕ} (a : Fin m)
    {S : Finset (Fin (4 * m))} (hf : xiIdx a false ∉ S) (ht : xiIdx a true ∉ S) :
    basis m S * (xi false a * xi true a) = basis m (S ∪ {xiIdx a false, xiIdx a true}) := by
  let i := xiIdx a false
  let k := xiIdx a true
  let P := S.filter (· < i)
  let Q := S.filter (i < ·)
  let T : Finset (Fin (4 * m)) := {i, k}
  have hi : i < k := xiIdx_false_lt_true a
  have hk : k.val = i.val + 1 := by simp [i, k, xiIdx]
  have hP : ∀ p ∈ P, ∀ q ∈ Q, p < q := fun p hp q hq =>
    ((mem_filter.mp hp).2).trans ((mem_filter.mp hq).2)
  have hPT : ∀ p ∈ P, ∀ t ∈ T, p < t := by
    intro p hp t ht'
    rcases mem_insert.mp ht' with rfl | h
    · exact (mem_filter.mp hp).2
    · obtain rfl := mem_singleton.mp h
      exact ((mem_filter.mp hp).2).trans hi
  have hTQ : ∀ t ∈ T, ∀ q ∈ Q, t < q := by
    intro t ht' q hq
    rcases mem_insert.mp ht' with rfl | h
    · exact (mem_filter.mp hq).2
    · obtain rfl := mem_singleton.mp h
      have hne : q ≠ k := fun he => ht (by simpa only [he] using (mem_filter.mp hq).1)
      have hlt := (mem_filter.mp hq).2
      have hev : q.val ≠ k.val := fun e => hne (Fin.ext e)
      change i.val < q.val at hlt
      change k.val < q.val
      omega
  have hS : P ∪ Q = S := by
    ext l
    simp only [P, Q, mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hl
      rcases lt_or_gt_of_ne (show l ≠ i from fun e => hf (by simpa only [e] using hl)) with h | h
      · exact Or.inl ⟨hl, h⟩
      · exact Or.inr ⟨hl, h⟩
  have hPTQ : ∀ p ∈ P, ∀ t ∈ T ∪ Q, p < t := by
    intro p hp t ht'
    rcases mem_union.mp ht' with ht' | ht'
    · exact hPT p hp t ht'
    · exact hP p hp t ht'
  have hST : P ∪ (T ∪ Q) = S ∪ T := by
    rw [union_comm T Q, ← union_assoc, hS]
  have hpair : basis m T = xi false a * xi true a := basis_pair hi
  have hcomm : basis m Q * basis m T = basis m T * basis m Q := by
    have hcard : T.card = 2 := card_pair hi.ne
    rw [basis_eq_ιMulti_self Q, basis_eq_ιMulti_self T, ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm]
    have hsign : Even (T.card * Q.card) := hcard ▸ (even_two.mul_right Q.card)
    rw [hsign.neg_one_pow]
    simp
  rw [← hpair, ← hST, basis_union_of_lt hPTQ, basis_union_of_lt hTQ, ← hS,
    basis_union_of_lt hP, mul_assoc, hcomm]

private theorem partialWick_mul_xiPair {m : ℕ} (cov : Fin m → ℂ) (a : Fin m) (A : Alg m) :
    partialWick cov (A * (xi false a * xi true a)) =
      cov a • partialWick (Function.update cov a 0) A := by
  classical
  let left := (partialWick cov).comp (LinearMap.mulRight ℂ (xi false a * xi true a))
  let right := cov a • partialWick (Function.update cov a 0)
  have h : left = right := by
    apply (basis m).ext
    intro S
    change partialWick cov (basis m S * (xi false a * xi true a)) =
      cov a • partialWick (Function.update cov a 0) (basis m S)
    let T : Finset (Fin (4 * m)) := {xiIdx a false, xiIdx a true}
    have hpair : basis m T = xi false a * xi true a := basis_pair (xiIdx_false_lt_true a)
    by_cases hd : Disjoint S T
    · have hf : xiIdx a false ∉ S := fun h => disjoint_left.mp hd h (by simp [T])
      have ht : xiIdx a true ∉ S := fun h => disjoint_left.mp hd h (by simp [T])
      rw [basis_mul_xiPair_of_fresh a hf ht]
      change partialWick cov (basis m (S ∪ T)) =
        cov a • partialWick (Function.update cov a 0) (basis m S)
      have hclosed : XiPairClosed (S ∪ T) ↔ XiPairClosed S := by
        unfold XiPairClosed
        apply forall_congr'
        intro b
        by_cases hb : b = a
        · subst b
          simp [T, hf, ht]
        · simp [T, hb, xiIdx_inj]
      have hfilter : (S ∪ T).filter InPhiBlock = S.filter InPhiBlock := by
        rw [filter_union]
        have he : T.filter InPhiBlock = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro t hh
          have hp := (mem_filter.mp hh).2
          rcases mem_insert.mp (mem_filter.mp hh).1 with h | h
          · exact notInPhi a false (h ▸ hp)
          · exact notInPhi a true ((mem_singleton.mp h) ▸ hp)
        rw [he, union_empty]
      have hset : xiPairs (S ∪ T) = insert a (xiPairs S) := by
        ext b
        simp [xiPairs, T, xiIdx_inj]
      simp only [partialWick, Module.Basis.constr_basis, hclosed, hfilter, hset]
      split_ifs
      · have ha : a ∉ xiPairs S := by simp [xiPairs, hf]
        rw [prod_insert ha, smul_smul]
        apply congrArg (fun b : ℂ => (cov a * b) • basis m (S.filter InPhiBlock))
        exact prod_congr rfl fun b hb => by
          rw [Function.update_of_ne (show b ≠ a from fun h => ha (h ▸ hb))]
      · rw [smul_zero]
    · have hzero : basis m S * basis m T = 0 := by
        exact ExteriorAlgebra.basis_mul_of_not_disjoint (Pi.basisFun ℂ (Fin (4 * m)))
          (Set.powersetCard.ofCard rfl) (Set.powersetCard.ofCard rfl) hd
      rw [← hpair, hzero, map_zero, partialWick, Module.Basis.constr_basis]
      split_ifs with hc
      · have hf : xiIdx a false ∈ S := by
          by_contra hf
          exact hd (disjoint_left.mpr fun i hiT hi => by
            rcases mem_insert.mp hi with rfl | h
            · exact hf hiT
            · obtain rfl := mem_singleton.mp h
              exact hf ((hc a).mpr hiT))
        have ha : a ∈ xiPairs S := by simpa [xiPairs] using hf
        rw [prod_eq_zero ha (Function.update_self _ _ _), zero_smul, smul_zero]
      · rw [smul_zero]
  exact LinearMap.congr_fun h A

private noncomputable def dropExternalPair {m : ℕ} (a : Fin m) : Alg m →ₐ[ℂ] Alg m :=
  torus fun i => if i = phiIdx a false ∨ i = phiIdx a true then 0 else 1

private theorem coord_dropExternalPair {m : ℕ} (a : Fin m) (A : Alg m)
    (S : Finset (Fin (4 * m))) (hf : phiIdx a false ∉ S) (ht : phiIdx a true ∉ S) :
    (basis m).coord S (dropExternalPair a A) = (basis m).coord S A := by
  classical
  change (basis m).repr (dropExternalPair a A) S = (basis m).repr A S
  unfold dropExternalPair
  rw [repr_torus, prod_eq_one, one_mul]
  intro i hi
  exact ite_eq_right (fun h => h.elim (fun e => hf (e ▸ hi)) (fun e => ht (e ▸ hi)))

private theorem dropExternalPair_partialWick {m : ℕ} (cov : Fin m → ℂ) (a : Fin m) (A : Alg m) :
    dropExternalPair a (partialWick cov A) = partialWick cov (dropExternalPair a A) := by
  classical
  let lam (i : Fin (4 * m)) : ℂ := if i = phiIdx a false ∨ i = phiIdx a true then 0 else 1
  let K := torus lam
  have h : K.toLinearMap.comp (partialWick cov) = (partialWick cov).comp K.toLinearMap := by
    apply (basis m).ext
    intro S
    change K (partialWick cov (basis m S)) = partialWick cov (K (basis m S))
    have hprod : ∏ i ∈ S.filter InPhiBlock, lam i = ∏ i ∈ S, lam i := by
      rw [prod_filter]
      apply prod_congr rfl
      intro i _
      by_cases hi : InPhiBlock i
      · rw [ite_eq_left hi]
      · rw [ite_eq_right hi]
        symm
        apply ite_eq_right
        rintro (rfl | rfl) <;> exact hi (inPhi a _)
    simp only [K, partialWick, Module.Basis.constr_basis, torus_basis, map_smul]
    split_ifs
    · rw [map_smul, torus_basis]
      simp only [smul_smul, hprod]
      exact congrArg (fun z : ℂ => z • basis m (S.filter InPhiBlock)) (mul_comm _ _)
    · rw [map_zero, smul_zero]
  exact LinearMap.congr_fun h A

private theorem dropExternalPair_logInsertion {m : ℕ} (a : Fin m) (W A : Alg m) :
    dropExternalPair a (gmt20NativeLogInsertion W A) =
      gmt20NativeLogInsertion (dropExternalPair a W) (dropExternalPair a A) := by
  have hs (X : Alg m) : scalarPart (dropExternalPair a X) = scalarPart X :=
    coord_dropExternalPair a X ∅ (notMem_empty _) (notMem_empty _)
  let inverse (Y : Alg m) := (scalarPart Y)⁻¹ •
    ∑ k ∈ range (4 * m + 1), (1 - (scalarPart Y)⁻¹ • Y) ^ k
  let K := dropExternalPair a
  have hinv : K (inverse W) = inverse (K W) := by
    simp only [inverse, K, hs, map_smul, map_sum, map_pow, map_sub, map_one]
  change K (inverse W * A - algebraMap ℂ _ (scalarPart (inverse W * A))) =
    inverse (K W) * K A - algebraMap ℂ _ (scalarPart (inverse (K W) * K A))
  rw [map_sub, AlgHom.commutes, ← hs (inverse W * A), map_mul K, hinv]

private theorem dropExternalPair_substitute_density {m : ℕ} (a : Fin m) :
    dropExternalPair a (substitute (phi true a * phi false a)) = xi true a * xi false a := by
  have hp (p : Bool) : dropExternalPair a (phi p a) = 0 := by
    cases p <;> simp [phi, dropExternalPair, torus_gen]
  have hx (p : Bool) : dropExternalPair a (xi p a) = xi p a := by
    have hne (q : Bool) : xiIdx a p ≠ phiIdx a q := by
      rintro h
      exact notInPhi a p (h.symm ▸ inPhi a q)
    simp [xi, dropExternalPair, torus_gen, hne]
  rw [map_mul, fieldAddition, fieldAddition, map_mul, map_add, map_add, hp, hp, hx, hx,
    zero_add, zero_add]

private theorem dropExternalPair_wick_density {m : ℕ} (cov : Fin m → ℂ) (a : Fin m)
    (A : Alg m) :
    dropExternalPair a (partialWick cov (A * substitute (phi true a * phi false a))) =
      -(cov a • dropExternalPair a (partialWick (Function.update cov a 0) A)) := by
  rw [dropExternalPair_partialWick, map_mul, dropExternalPair_substitute_density,
    show xi true a * xi false a = -(xi false a * xi true a) from gen_anticomm _ _,
    mul_neg, map_neg, partialWick_mul_xiPair, ← dropExternalPair_partialWick]

private theorem coord_interactingDensity_eq_covarianceMark {m : ℕ} (cov : Fin m → ℂ)
    (a : Fin m) (U : Alg m) (S : Finset (Fin (4 * m)))
    (hf : phiIdx a false ∉ S) (ht : phiIdx a true ∉ S) :
    let wick := partialWick cov
    let W := wick U
    let J := substitute (phi true a * phi false a)
    (basis m).coord S (gmt20NativeLogInsertion W
      (wick ((U - 1) * J) - wick (U - 1) * wick J)) =
      cov a * (basis m).coord S (gmt20NativeLogInsertion W
        (W - partialWick (Function.update cov a 0) U)) := by
  intro wick W J
  let K := dropExternalPair a
  let X := (basis m).coord S
  have hX (A : Alg m) : X (K A) = X A := coord_dropExternalPair a A S hf ht
  have hwick (A : Alg m) : K (wick (A * J)) =
      -(cov a • K (partialWick (Function.update cov a 0) A)) :=
    dropExternalPair_wick_density cov a A
  have hJ : K (wick J) = -(cov a • (1 : Alg m)) := by
    simpa only [one_mul, partialWick_one, map_one] using hwick 1
  have hdiff :
      K (wick ((U - 1) * J) - wick (U - 1) * wick J) =
        cov a • K (W - partialWick (Function.update cov a 0) U) := by
    simp only [map_sub K, map_mul K, hwick, hJ, mul_neg, mul_smul_comm, mul_one,
      map_sub (partialWick (Function.update cov a 0)), partialWick_one, map_one, map_sub wick,
      show wick 1 = 1 from partialWick_one cov, smul_sub]
    dsimp only [W]
    abel
  change X (gmt20NativeLogInsertion W _) = _
  rw [← hX (gmt20NativeLogInsertion W (wick ((U - 1) * J) - wick (U - 1) * wick J)),
    dropExternalPair_logInsertion, hdiff, ← logInsertionLinear_apply, map_smul,
    logInsertionLinear_apply, ← dropExternalPair_logInsertion, map_smul]
  exact congrArg (cov a * ·) (hX _)

/-- At every outgoing word avoiding the inserted momentum, the signed
native insertion marks one covariance in the actual ordinary Wick weight.
The missing-mode weight is subtracted inside the native normalized
logarithm. The source mode contributes one inverse area factor. -/
theorem nativeReceivingModeInsertion_coord_eq_covarianceMark
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ)
    (n : ℤ × ℤ) (hn : n ∈ irModes (packet7InitialRadius D) L)
    (hdiv : nativeDivisor D g j ≠ 0)
    (S : Finset (Fin (4 * irDim (packet7InitialRadius D) L))) :
    let a := irEquiv (packet7InitialRadius D) L (⟨n, hn⟩, w)
    let cov := nativeReceivingCovariance D g L j
    let U := nativeReceivingWeight D g L j
    let W := partialWick cov U
    phiIdx a false ∉ S → phiIdx a true ∉ S →
      (basis _).coord S (nativeReceivingModeInsertion D g w L j n) =
        ((L : ℂ) ^ 2)⁻¹ * (cov a *
          (basis _).coord S (gmt20NativeLogInsertion W
            (W - partialWick (Function.update cov a 0) U))) := by
  intro a cov U W hf ht
  let d := nativeDivisor D g j
  let α := ((L : ℂ) ^ 2)⁻¹
  have hrescale :
      rescaleEven d⁻¹ ((d * α) • (phi true a * phi false a)) =
        α • (phi true a * phi false a) := by
    rw [map_smul, rescale_density_pair, smul_smul, mul_comm d α, mul_assoc,
      mul_inv_cancel₀ hdiv, mul_one]
  change _ = α * _
  unfold nativeReceivingModeInsertion nativeInteractionInsertion
  simp only [phiMode, dite_eq_left hn]
  change (basis _).coord S (gmt20NativeLogInsertion W
    (partialWick cov ((U - 1) * substitute (rescaleEven d⁻¹
      ((d * α) • (phi true a * phi false a)))) -
        partialWick cov (U - 1) * partialWick cov
          (substitute (rescaleEven d⁻¹ ((d * α) • (phi true a * phi false a)))))) = _
  rw [hrescale]
  simp only [map_smul, mul_smul_comm, ← smul_sub, ← logInsertionLinear_apply]
  simp only [smul_eq_mul, logInsertionLinear_apply]
  exact congrArg (α * ·) (coord_interactingDensity_eq_covarianceMark cov a U S hf ht)

/-- The outgoing zero-momentum probe is a covariance-marked ordinary
logarithm for every inserted mode distinct from the finite probe mode. -/
theorem nativeOutgoingProbe_modeInsertion_eq_covarianceMark
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {L : ℝ} (hL : 0 < L) (j : ℕ)
    (hn₀ : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (hdiv : nativeDivisor D g j ≠ 0)
    (n : ℤ × ℤ) (hn : n ∈ irModes (packet7InitialRadius D) L) (hne : n ≠ (0, 0)) :
    let c := packet7InitialRadius D
    let a := irEquiv c L (⟨n, hn⟩, w)
    let cov := nativeReceivingCovariance D g L j
    let U := nativeReceivingWeight D g L j
    let W := partialWick cov U
    let R := nativeOutgoingProbe D g w L (j + 1)
    let G := (packet7C3Parameters D).shellMultiplier c j (nativeStepRatio D g j) w (adaptedMode L n)
    R (nativeReceivingModeInsertion D g w L j n) =
      G * R (gmt20NativeLogInsertion W (W - partialWick (Function.update cov a 0) U)) := by
  classical
  intro c a cov U W R G
  let a₀ := irEquiv c L (⟨(0, 0), hn₀⟩, w)
  let S : Finset (Fin (4 * irDim c L)) := {phiIdx a₀ true, phiIdx a₀ false}
  have haa : a ≠ a₀ := by
    intro h
    have hh := (irEquiv c L).injective h
    exact hne (congrArg (fun z => z.1.val) hh)
  have hf : phiIdx a false ∉ S := by simp [S, phiIdx_inj, haa]
  have ht : phiIdx a true ∉ S := by simp [S, phiIdx_inj, haa]
  have hcoord := nativeReceivingModeInsertion_coord_eq_covarianceMark D g w L j n hn hdiv S hf ht
  have hcov : cov a = (L : ℂ) ^ 2 * G := by
    simp only [cov, a, G, nativeReceivingCovariance, GMT20Parameters.shellCovariance,
      Equiv.symm_apply_apply, GMT20Parameters.shellMultiplier, modeMomentum, mul_div_assoc, c]
  have harea : (L : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL.ne')
  change (basis _).coord S _ = _ * (cov a * _) at hcoord
  have hcancel (z : ℂ) : ((L : ℂ) ^ 2)⁻¹ * (((L : ℂ) ^ 2) * G * z) = G * z := by
    rw [mul_assoc, ← mul_assoc (((L : ℂ) ^ 2)⁻¹), inv_mul_cancel₀ harea, one_mul]
  rw [hcov, hcancel] at hcoord
  simp only [R, nativeOutgoingProbe, nativeSourceProbe, dite_eq_left hn₀, LinearMap.smul_apply,
    smul_eq_mul]
  change _ * (_ * (basis _).coord S _) = G * (_ * (_ * (basis _).coord S _))
  rw [hcoord]
  ring

/-- The signed centered finite-volume readout is a sum of covariance
marks of the actual ordinary weight. The source phase difference
multiplies the same shell entry for each mark and removes the finite
probe mode exactly. -/
theorem nativeOutgoingProbe_interaction_centeredAtom_eq_covarianceMarks
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {L : ℝ} (hL : 0 < L) (j : ℕ)
    (hn₀ : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (hdiv : nativeDivisor D g j ≠ 0) (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    let c := packet7InitialRadius D
    let r := ((2 : ℝ) ^ j)⁻¹
    let cov := nativeReceivingCovariance D g L j
    let U := nativeReceivingWeight D g L j
    let W := partialWick cov U
    let R := nativeOutgoingProbe D g w L (j + 1)
    let X := nativeReceivingBilinear D g w L j (MeasureTheory.VectorMeasure.dirac x 1)
    let V := X - (nativeOutgoingProbe D g w L j X) • nativeSourceUnit D g w L j
    let phase (n : ℤ × ℤ) := sourceBilinearPhase (adaptedMode L n) (adaptedMode L n) x
    R (nativeInteractionInsertion D g L j V) =
      ∑ n ∈ (irModes c L).filter (fun n => planeNorm (adaptedMode L n) < c * r),
        if hn : n ∈ irModes c L then
          let a := irEquiv c L (⟨n, hn⟩, w)
          let G := (packet7C3Parameters D).shellMultiplier c j (nativeStepRatio D g j) w (adaptedMode L n)
          (phase n - phase (0, 0)) * (G * R (gmt20NativeLogInsertion W
            (W - partialWick (Function.update cov a 0) U)))
        else 0 := by
  classical
  intro c r cov U W R X V phase
  rw [nativeInteractionInsertion_centeredAtom_eq_sum D g w hL j hn₀ hdiv x, map_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [dite_eq_left ((mem_filter.mp hn).1), map_smul, smul_eq_mul]
  by_cases h : n = (0, 0)
  · subst n
    change (phase (0, 0) - phase (0, 0)) * _ = (phase (0, 0) - phase (0, 0)) * _
    rw [sub_self, zero_mul, zero_mul]
  · exact congrArg ((phase n - phase (0, 0)) * ·)
      (nativeOutgoingProbe_modeInsertion_eq_covarianceMark D g w hL j hn₀ hdiv n
        ((mem_filter.mp hn).1) h)

/-- A relative variation of the diagonal shell covariance marks exactly
one Wick factor. The finite sum of signed marks is the derivative of the
ordinary Wick weight against the same fixed linear output test. -/
theorem hasDerivAt_partialWick_covarianceScale {m : ℕ} (cov direction : Fin m → ℂ)
    (U : Alg m) (test : Alg m →ₗ[ℂ] ℂ) :
    HasDerivAt (fun t : ℂ => test (partialWick (fun a => cov a * (1 + t * direction a)) U))
      (∑ a, direction a * test
        (partialWick cov U - partialWick (Function.update cov a 0) U)) 0 := by
  classical
  let covAt (t : ℂ) (a : Fin m) := cov a * (1 + t * direction a)
  let read (t : ℂ) := test.comp (partialWick (covAt t))
  let mark := ∑ a : Fin m, direction a •
    test.comp (partialWick cov - partialWick (Function.update cov a 0))
  have hmark (A : Alg m) :
      mark A = ∑ a, direction a * test (partialWick cov A - partialWick (Function.update cov a 0) A) := by
    simp only [mark, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.sub_apply, smul_eq_mul]
  have hb (S : Finset (Fin (4 * m))) :
      HasDerivAt (fun t : ℂ => read t (basis m S)) (mark (basis m S)) 0 := by
    rw [hmark]
    by_cases hc : XiPairClosed S
    · let q := xiPairs S
      let c := test (basis m (S.filter InPhiBlock))
      have hread (t : ℂ) : read t (basis m S) = (∏ a ∈ q, covAt t a) * c := by
        simp only [read, LinearMap.comp_apply, partialWick, Module.Basis.constr_basis, hc,
          ite_true, map_smul, smul_eq_mul, c, q]
      have hdiff (a : Fin m) :
          test (partialWick cov (basis m S) - partialWick (Function.update cov a 0) (basis m S)) =
            if a ∈ q then (∏ b ∈ q, cov b) * c else 0 := by
        simp only [partialWick, Module.Basis.constr_basis, hc, ite_true]
        by_cases ha : a ∈ q
        · have hz : (∏ b ∈ xiPairs S, Function.update cov a 0 b) = 0 :=
            prod_eq_zero ha (Function.update_self _ _ _)
          rw [ite_eq_left ha, hz, zero_smul, sub_zero, map_smul]
          rfl
        · have hprod : (∏ b ∈ q, Function.update cov a 0 b) = ∏ b ∈ q, cov b :=
            prod_congr rfl fun b hb => Function.update_of_ne
              (show b ≠ a from fun he => ha (he ▸ hb)) _ _
          change test ((∏ b ∈ q, cov b) • basis m (S.filter InPhiBlock) -
            (∏ b ∈ q, Function.update cov a 0 b) • basis m (S.filter InPhiBlock)) = _
          rw [hprod, sub_self, map_zero, ite_eq_right ha]
      have hf (a : Fin m) (ha : a ∈ q) :
          HasDerivAt (fun t => covAt t a) (cov a * direction a) 0 := by
        simpa only [covAt, id_eq, one_mul] using
          (((hasDerivAt_id (0 : ℂ)).mul_const (direction a)).const_add 1).const_mul (cov a)
      have H := (HasDerivAt.fun_finsetProd hf).mul_const c
      rw [show (fun t => read t (basis m S)) = _ from funext hread]
      change HasDerivAt _ (∑ a, direction a * test (partialWick cov (basis m S) -
        partialWick (Function.update cov a 0) (basis m S))) 0
      simp_rw [hdiff, mul_ite, mul_zero]
      rw [← sum_filter, show univ.filter (· ∈ q) = q by ext x; simp]
      convert H using 1
      rw [sum_mul]
      refine sum_congr rfl fun a ha => ?_
      simp only [covAt, zero_mul, add_zero, mul_one, smul_eq_mul]
      rw [← prod_erase_mul q cov ha]
      ring
    · have hread : (fun t : ℂ => read t (basis m S)) = fun _ => 0 := by
        funext t
        simp only [read, LinearMap.comp_apply, partialWick, Module.Basis.constr_basis, hc,
          ite_false, map_zero]
      rw [hread]
      simpa only [partialWick, Module.Basis.constr_basis, hc, ite_false, sub_self, map_zero,
        mul_zero, sum_const_zero] using (hasDerivAt_const (x := (0 : ℂ)) (0 : ℂ))
  rw [← hmark U]
  change HasDerivAt (fun t => read t U) (mark U) 0
  rw [← (basis m).sum_repr U]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact HasDerivAt.fun_sum (fun S _ => (hb S).const_mul ((basis m).repr U S))

/-- The centered native probe is the single derivative of the ordinary
shell with its covariance varied in the signed dipole direction.
At an inserted momentum this varies the normalized shell multiplier by
the square of that multiplier times the finite centered phase. -/
theorem hasDerivAt_nativeReceiving_centeredReadout
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {L : ℝ} (hL : 0 < L) (j : ℕ)
    (hn₀ : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (hdiv : nativeDivisor D g j ≠ 0) (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    let c := packet7InitialRadius D
    let r := ((2 : ℝ) ^ j)⁻¹
    let cov := nativeReceivingCovariance D g L j
    let U := nativeReceivingWeight D g L j
    let W := partialWick cov U
    let R := nativeOutgoingProbe D g w L (j + 1)
    let X := nativeReceivingBilinear D g w L j (MeasureTheory.VectorMeasure.dirac x 1)
    let V := X - (nativeOutgoingProbe D g w L j X) • nativeSourceUnit D g w L j
    let phase (n : ℤ × ℤ) := sourceBilinearPhase (adaptedMode L n) (adaptedMode L n) x
    let shell := (irModes c L).filter (fun n => planeNorm (adaptedMode L n) < c * r)
    let direction (a : Fin (irDim c L)) := ∑ n ∈ shell,
      if hn : n ∈ irModes c L then
        if a = irEquiv c L (⟨n, hn⟩, w) then
          (phase n - phase (0, 0)) *
            (packet7C3Parameters D).shellMultiplier c j (nativeStepRatio D g j) w (adaptedMode L n)
        else 0
      else 0
    let test := R.comp (logInsertionLinear W)
    HasDerivAt
      (fun t : ℂ => test (partialWick (fun a => cov a * (1 + t * direction a)) U))
      (R (nativeInteractionInsertion D g L j V)) 0 := by
  classical
  intro c r cov U W R X V phase shell direction test
  have h := hasDerivAt_partialWick_covarianceScale cov direction U test
  convert h using 1
  rw [nativeOutgoingProbe_interaction_centeredAtom_eq_covarianceMarks D g w hL j hn₀ hdiv x]
  change _ = ∑ a, direction a * test (W - partialWick (Function.update cov a 0) U)
  simp only [direction, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun n hns => ?_
  have hn : n ∈ irModes c L := (mem_filter.mp hns).1
  rw [dite_eq_left hn]
  simp only [dite_eq_left hn, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  simp only [test, LinearMap.comp_apply, logInsertionLinear_apply]
  ring

/-- The ordinary weight is exactly one at zero coupling, so the
interacting transfer vanishes for every source on the finite carrier. -/
theorem nativeInteractionInsertion_zero_coupling (D : AdaptedInfraredCutoffData)
    (L : ℝ) (j : ℕ) (V : Alg (irDim (packet7InitialRadius D) L)) :
    nativeInteractionInsertion D 0 L j V = 0 := by
  have h : nativeReceivingWeight D 0 L j = 1 := by
    simp only [nativeReceivingWeight, nativeStepRatio, gmt20NativePotential_zero_coupling,
      scalarRatio_zero_potential, nativeShellInput_free, map_zero, expTrunc_zero]
  simp only [nativeInteractionInsertion, h, sub_self, zero_mul, map_zero, ← logInsertionLinear_apply]

/-- The thermodynamic centered readout of a diagonal atom is exactly
zero at every coupling, including when its incoming divisor vanishes. -/
theorem tendsto_nativeReceiving_centeredDiagonal (D : AdaptedInfraredCutoffData)
    (g : ℂ) (w : ℤˣ) (j : ℕ) (u : ℝ × ℝ) :
    let X L := nativeReceivingBilinear D g w L j (MeasureTheory.VectorMeasure.dirac (u, u) 1)
    let V L := X L - (nativeOutgoingProbe D g w L j (X L)) • nativeSourceUnit D g w L j
    Tendsto (fun L : ℝ => nativeOutgoingProbe D g w L (j + 1)
      (nativeInteractionInsertion D g L j (V L))) atTop (𝓝 (0 : ℂ)) := by
  intro X V
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_zeroMode_mem D] with L hL hn₀
  by_cases hdiv : nativeDivisor D g j = 0
  · have hX : X L = 0 := by simp only [X, nativeReceivingBilinear, hdiv, zero_smul]
    simp only [V, hX, map_zero, zero_smul, sub_zero, ← nativeInteractionMap_apply]
  · rw [nativeInteractionInsertion_centeredDiagonal_eq_zero D g w hL j hn₀ hdiv u, map_zero]

end TiltedIsing.Impl.Reference.Packet7R1
