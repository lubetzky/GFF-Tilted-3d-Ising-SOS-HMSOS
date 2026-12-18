-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticSeries
import all TiltedIsing.Impl.Reference.SelectedCenteredConnected
import TiltedIsing.Impl.RG.SharpTwoEdgeWardScaleZeroReadout
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

/-! # Resummation of a signed two-field test -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open Finset Filter

private theorem pair_mul_of_even {m : ℕ} (T : Finset (Fin (4*m))) (hT : T.card = 2)
    {X Y : Alg m} (hX : parityMap _ X = X) (hY : parityMap _ Y = Y) :
    (basis m).coord T (X*Y) =
      scalarPart X * (basis m).coord T Y + (basis m).coord T X * scalarPart Y := by
  classical
  let R : Alg m →ₐ[ℂ] Alg m := torus (fun i => if i ∈ T then 1 else 0)
  let b := basis m T
  let q := (basis m).coord T
  have ht : T.Nonempty := card_pos.mp (by omega)
  have hR {Z : Alg m} (hZ : parityMap _ Z = Z) :
      R Z = algebraMap ℂ (Alg m) (scalarPart Z) + q Z • b := by
    apply (basis m).ext_elem
    intro S
    change (basis m).coord S (R Z) = (basis m).coord S _
    rw [show (basis m).coord S (R Z) = _ from coord_keepPair T S Z]
    by_cases hs : S = ∅
    · subst S
      rw [ite_eq_left (empty_subset _), map_add, map_smul, show (basis m).coord ∅ b = 0 by
        simp only [b, coord_basis, ht.ne_empty, ite_false], smul_zero, add_zero]
      change scalarPart Z = scalarPart (algebraMap ℂ (Alg m) (scalarPart Z))
      rw [scalarPart_algebraMap]
    · rw [map_add, coord_algebraMap_of_nonempty (nonempty_iff_ne_empty.mpr hs), zero_add,
        map_smul, smul_eq_mul, show (basis m).coord S b = if S = T then 1 else 0 from by simpa only [b, eq_comm (a := T) (b := S)] using (coord_basis (m := m) S T)]
      by_cases hst : S ⊆ T
      · rw [ite_eq_left hst]
        by_cases he : S = T
        · simp [he, q]
        · have hh : S.card = 1 := by
            have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hst, he⟩)
            have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hs)
            omega
          rw [coord_eq_zero_of_parity_of_odd (by rw [hh]; decide) hZ, ite_eq_right he, mul_zero]
      · rw [ite_eq_right hst, ite_eq_right (show S ≠ T from fun he => hst (he ▸ Subset.rfl)), mul_zero]
  have hb : b*b = 0 :=
    ExteriorAlgebra.basis_mul_of_not_disjoint (Pi.basisFun ℂ (Fin (4*m)))
      (Set.powersetCard.ofCard rfl) (Set.powersetCard.ofCard rfl) (by simpa using ht.ne_empty)
  have hq (Z : Alg m) : q (R Z) = q Z := by simpa [q, R] using coord_keepPair T T Z
  change q (X*Y) = _
  rw [← hq (X*Y), map_mul, hR hX, hR hY]
  simp only [add_mul, mul_add, map_add, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hb, smul_zero, add_zero, map_smul,
    smul_eq_mul, q, b, coord_basis]
  simp only [ite_true, mul_one]
  have hz : (basis m).coord T (1 : Alg m) = 0 := by
    simpa using coord_algebraMap_of_nonempty ht (1 : ℂ)
  rw [hz]
  ring

private noncomputable def readSeries {A : Type*} [Ring A] [Algebra ℂ A]
    (q : A →ₗ[ℂ] ℂ) (F : PowerSeries A) : PowerSeries ℂ :=
  PowerSeries.mk fun n => q (PowerSeries.coeff n F)

private def IsPairReadout {m : ℕ} (q : Alg m →ₗ[ℂ] ℂ) : Prop :=
  q 1 = 0 ∧ ∀ X Y, parityMap _ X = X → parityMap _ Y = Y →
    q (X*Y) = scalarPart X * q Y + q X * scalarPart Y

private theorem coord_isPairReadout {m : ℕ} (T : Finset (Fin (4*m))) (hT : T.card = 2) :
    IsPairReadout ((basis m).coord T) :=
  ⟨by simpa using coord_algebraMap_of_nonempty (card_pos.mp (by omega : 0 < T.card)) (1 : ℂ),
    fun _ _ => pair_mul_of_even T hT⟩

private theorem readSeries_pair_mul {m : ℕ} {F G : PowerSeries (Alg m)}
    (q : Alg m →ₗ[ℂ] ℂ) (hq : IsPairReadout q)
    (hF : ∀ n, parityMap _ (PowerSeries.coeff n F) = PowerSeries.coeff n F)
    (hG : ∀ n, parityMap _ (PowerSeries.coeff n G) = PowerSeries.coeff n G) :
    let a := PowerSeries.map (ExteriorAlgebra.algebraMapInv : Alg m →ₐ[ℂ] ℂ).toRingHom
    readSeries q (F*G) = a F * readSeries q G + readSeries q F * a G := by
  intro a
  ext n
  simp only [readSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_add, map_sum,
    a, PowerSeries.coeff_map]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h (X : Alg m) : (ExteriorAlgebra.algebraMapInv : Alg m →ₐ[ℂ] ℂ).toRingHom X = scalarPart X :=
    (scalarPart_apply X).symm
  rw [h, h]
  exact hq.2 _ _ (hF p.1) (hG p.2)

private theorem readSeries_pair_pow {m : ℕ} (F : PowerSeries (Alg m))
    (q : Alg m →ₗ[ℂ] ℂ) (hq : IsPairReadout q)
    (hF : ∀ n, parityMap _ (PowerSeries.coeff n F) = PowerSeries.coeff n F) (r : ℕ) :
    let a := PowerSeries.map (ExteriorAlgebra.algebraMapInv : Alg m →ₐ[ℂ] ℂ).toRingHom F
    readSeries q (F^(r+1)) = (r+1 : ℂ) • (a^r * readSeries q F) := by
  intro a
  induction r with
  | zero => simp
  | succ r ih =>
    have hFix (k n : ℕ) :
        parityMap _ (PowerSeries.coeff n (F^k)) = PowerSeries.coeff n (F^k) := by
      have hf : PowerSeries.map (parityMap (Gen m)).toRingHom F = F := by
        ext n
        exact hF n
      change (parityMap (Gen m)).toRingHom (PowerSeries.coeff n (F^k)) = _
      rw [← PowerSeries.coeff_map, map_pow, hf]
    rw [pow_succ, readSeries_pair_mul q hq (hFix (r+1)) hF, ih, map_pow]
    change a^(r+1) * readSeries q F + ((r : ℂ)+1) • (a^r * readSeries q F) * a = _
    rw [smul_mul_assoc, mul_right_comm, ← pow_succ, Nat.cast_add_one]
    simp only [add_smul, one_smul]
    abel

private theorem readSeries_pair_log_mul {m : ℕ} (F : PowerSeries (Alg m))
    (q : Alg m →ₗ[ℂ] ℂ) (hq : IsPairReadout q)
    (h0 : PowerSeries.coeff 0 F = 1)
    (hF : ∀ n, parityMap _ (PowerSeries.coeff n F) = PowerSeries.coeff n F) :
    let a := PowerSeries.map (ExteriorAlgebra.algebraMapInv : Alg m →ₐ[ℂ] ℂ).toRingHom F
    a * readSeries q (firstSourceOrdinaryLogSeries F) = readSeries q F := by
  classical
  intro a
  let G := F - 1
  let A := PowerSeries.map (ExteriorAlgebra.algebraMapInv : Alg m →ₐ[ℂ] ℂ).toRingHom G
  let B := readSeries q F
  let K := readSeries q (firstSourceOrdinaryLogSeries F)
  have q1 : q 1 = 0 := hq.1
  have hA : A = a - 1 := by simp [A, G, a]
  have hB : readSeries q G = B := by
    ext k
    simp only [readSeries, PowerSeries.coeff_mk, G, map_sub, B, PowerSeries.coeff_one]
    split_ifs <;> simp [q1]
  have hG (k : ℕ) : parityMap _ (PowerSeries.coeff k G) = PowerSeries.coeff k G := by
    simp only [G, map_sub, hF, PowerSeries.coeff_one]
    split_ifs <;> simp
  have hA0 : PowerSeries.constantCoeff (-A) = 0 := by
    simp [A, G, ← PowerSeries.coeff_zero_eq_constantCoeff, h0]
  have hB0 : PowerSeries.constantCoeff B = 0 := by
    simp [B, readSeries, h0, q1]
  have hzero (k r : ℕ) (hkr : k ≤ r) : PowerSeries.coeff k ((-A)^r * B) = 0 := by
    obtain ⟨u, hu⟩ := PowerSeries.X_dvd_iff.mpr hA0
    obtain ⟨v, hv⟩ := PowerSeries.X_dvd_iff.mpr hB0
    rw [hu, hv, mul_pow, show ∀ a b u v : PowerSeries ℂ, (a*u)*(b*v) = (a*b)*(u*v)
      from fun _ _ _ _ => by ac_rfl, ← pow_succ, PowerSeries.coeff_X_pow_mul']
    simp [show ¬ r+1 ≤ k by omega]
  have hK (k : ℕ) : PowerSeries.coeff k K =
      ∑ r ∈ range k, PowerSeries.coeff k ((-A)^r * B) := by
    simp only [K, readSeries, PowerSeries.coeff_mk, firstSourceOrdinaryLogSeries,
      firstSourceOrdinaryLogCoefficient, map_sum, map_smul, smul_eq_mul]
    symm
    apply Finset.sum_bij (fun r _ => r+1)
    · intro r hr
      simp only [mem_range, mem_erase] at hr ⊢
      omega
    · intro r _ s _ e
      omega
    · intro j hj
      simp only [mem_erase, mem_range] at hj
      refine ⟨j-1,mem_range.mpr (by omega),by omega⟩
    · intro r _
      have he := congrArg (PowerSeries.coeff k) (readSeries_pair_pow G q hq hG r)
      simp only [PowerSeries.coeff_smul, smul_eq_mul] at he
      change PowerSeries.coeff k (PowerSeries.mk _) = _ at he
      rw [PowerSeries.coeff_mk] at he
      change q (PowerSeries.coeff k (G^(r+1))) =
        ((r : ℂ)+1) * PowerSeries.coeff k (A^r * readSeries q G) at he
      rw [hB] at he
      have hneg : PowerSeries.coeff k ((-A)^r * B) =
          (-1 : ℂ)^r * PowerSeries.coeff k (A^r * B) := by
        have hh : (-A)^r * B = ((-1 : ℂ)^r) • (A^r * B) := by
          rw [show -A = (-1 : ℂ) • A by simp, smul_pow, smul_mul_assoc]
        rw [hh, PowerSeries.coeff_smul, smul_eq_mul]
      rw [hneg, show r+1-1 = r by omega, he, Nat.cast_add_one]
      field_simp [show (r : ℂ) + 1 ≠ 0 from Nat.cast_add_one_ne_zero r]
  ext n
  let P := ∑ r ∈ range (n+1), (-A)^r
  have hKP (k : ℕ) (hk : k ≤ n) : PowerSeries.coeff k K = PowerSeries.coeff k (P*B) := by
    rw [hK, show P*B = ∑ r ∈ range (n+1), (-A)^r*B by unfold P; rw [sum_mul], map_sum]
    apply sum_subset (range_mono (by omega))
    intro r _ hr
    exact hzero k r (by simpa using hr)
  have he : PowerSeries.coeff n (a*K) = PowerSeries.coeff n (a*(P*B)) := by
    rw [PowerSeries.coeff_mul n a K, PowerSeries.coeff_mul n a (P*B)]
    exact sum_congr rfl fun p hp => congrArg (_ * ·) (hKP p.2 (by
      have := HasAntidiagonal.mem_antidiagonal.mp hp
      omega))
  change PowerSeries.coeff n (a*K) = PowerSeries.coeff n B
  rw [he, ← mul_assoc, show a*P = 1-(-A)^(n+1) by
    rw [mul_comm, show a = 1-(-A) by rw [hA]; ring]
    exact geom_sum_mul_neg _ _, sub_mul, one_mul, map_sub, hzero n (n+1) (by omega), sub_zero]

private theorem pairRead_logNormalized {m : ℕ}
    (q : Alg m →ₗ[ℂ] ℂ) (hq : IsPairReadout q) {W : Alg m}
    (he : parityMap _ W = W) (hW : scalarPart W ≠ 0) :
    q (logNormalized W) = (scalarPart W)⁻¹ * q W := by
  let Y := (scalarPart W)⁻¹ • W - 1
  have hY : scalarPart Y = 0 := by
    simp [Y, smul_eq_mul, hW, scalarPart_one]
  have hYe : parityMap _ Y = Y := by simp [Y, he]
  have hz (n : ℕ) (hn : n ≠ 0) : q (Y^(n+1)) = 0 := by
    rw [pow_succ, hq.2 _ _ (by rw [map_pow, hYe]) hYe, scalarPart_pow, hY, zero_pow hn,
      zero_mul, mul_zero, add_zero]
  rw [logNormalized, map_sum, Finset.sum_eq_single 0]
  · simp [hq.1, smul_eq_mul]
  · intro n _ hn
    rw [map_smul, hz n hn, smul_zero]
  · intro h
    exact (h (mem_range.mpr (by omega))).elim

private theorem stepLog_pairRead_hasSum {m : ℕ} (C : Fin m → ℂ) {X : Alg m}
    (hX : scalarPart X = 0) (he : parityMap _ X = X)
    (q : Alg m →ₗ[ℂ] ℂ) (hq : IsPairReadout q)
    (hW : scalarPart (partialWick C (expTrunc X)) ≠ 0)
    (h : Summable (fun n => ‖q (stepLogCoefficient C X n)‖)) :
    HasSum (fun n => q (stepLogCoefficient C X n))
      (q (logNormalized (partialWick C (expTrunc X)))) := by
  let W := partialWick C (expTrunc X)
  let F := firstSourceExternalMomentSeries (partialWick C) X
  let a := PowerSeries.map (ExteriorAlgebra.algebraMapInv : Alg m →ₐ[ℂ] ℂ).toRingHom F
  let K := readSeries q (firstSourceOrdinaryLogSeries F)
  have hF (n : ℕ) : parityMap _ (PowerSeries.coeff n F) = PowerSeries.coeff n F := by
    simp only [F, firstSourceExternalMomentSeries, PowerSeries.coeff_mk, map_smul,
      parityMap_partialWick, map_pow, he]
  have hmul : a*K = readSeries q F :=
    readSeries_pair_log_mul F q hq (by simp [F, firstSourceExternalMomentSeries, partialWick_one]) hF
  let N := range (4*m+2)
  have hfinite (n : ℕ) (hn : n ∉ N) : PowerSeries.coeff n F = 0 := by
    have hi : 4*m+1 ≤ n := by rw [mem_range, not_lt] at hn; omega
    simp [F, firstSourceExternalMomentSeries, pow_eq_zero_of_scalarPart_eq_zero_of_le hX hi]
  have haₙ (n : ℕ) : PowerSeries.coeff n a = scalarPart (PowerSeries.coeff n F) := by
    exact (PowerSeries.coeff_map _ n F).trans (scalarPart_apply _).symm
  have hKₙ (n : ℕ) : PowerSeries.coeff n K = q (stepLogCoefficient C X n) := by
    simp [K, readSeries, firstSourceOrdinaryLogSeries, stepLogCoefficient, F]
  have ha : Summable (fun n => ‖PowerSeries.coeff n a‖) := by
    apply summable_of_ne_finset_zero (s := N)
    intro n hn
    rw [haₙ, hfinite n hn, map_zero, norm_zero]
  have hK : Summable (fun n => ‖PowerSeries.coeff n K‖) := by simpa only [hKₙ] using h
  have hSum (r : Alg m →ₗ[ℂ] ℂ) : (∑' n, r (PowerSeries.coeff n F)) = r W := by
    rw [tsum_eq_sum (s := N) fun n hn => by rw [hfinite n hn, map_zero]]
    rw [← map_sum]
    simp [F, N, firstSourceExternalMomentSeries, W, expTrunc, map_sum, map_smul]
  have hEval : scalarPart W * (∑' n, q (stepLogCoefficient C X n)) = q W := by
    rw [← hSum scalarPart, ← hSum q, ← (show (∑' n, PowerSeries.coeff n a) =
      ∑' n, scalarPart (PowerSeries.coeff n F) from tsum_congr haₙ)]
    simp_rw [← hKₙ]
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha hK]
    apply tsum_congr
    intro n
    rw [← PowerSeries.coeff_mul n a K, hmul]
    exact PowerSeries.coeff_mk _ _
  have hWe : parityMap _ W = W := by
    simp [W, parityMap_partialWick, expTrunc, map_sum, map_pow, he]
  rw [pairRead_logNormalized q hq hWe hW]
  exact ((eq_inv_mul_iff_mul_eq₀ hW).mpr hEval).symm ▸ h.of_norm.hasSum

private theorem nativeSourceProbe_isPairReadout (c L : ℝ) (n : ℤ × ℤ) (w : ℤˣ) :
    IsPairReadout (nativeSourceProbe c L n w w) := by
  classical
  by_cases hn : n ∈ irModes c L
  · let a := irEquiv c L (⟨n,hn⟩,w)
    let T : Finset (Fin (4*irDim c L)) := {phiIdx a false, phiIdx a true}
    have hT : T.card = 2 := card_pair (phiIdx_false_lt_true a).ne
    have hR (Y : Alg (irDim c L)) : nativeSourceProbe c L n w w Y =
        (-((L : ℂ)^2)) * (basis _).coord T Y := by
      rw [nativeSourceProbe_eq_twoPointKernel, twoPointKernel, dite_eq_left hn]
      simp only [pairCoeff, Module.Basis.coord_apply, a, T, mul_neg, neg_mul]
    refine ⟨by rw [hR, (coord_isPairReadout T hT).1, mul_zero], fun X Y hx hy => ?_⟩
    simp only [hR, pair_mul_of_even T hT hx hy]
    ring
  · have hz (Y : Alg (irDim c L)) : nativeSourceProbe c L n w w Y = 0 := by
      rw [nativeSourceProbe_eq_twoPointKernel, twoPointKernel, dite_eq_right hn]
    exact ⟨hz _, fun _ _ _ _ => by simp [hz]⟩

private theorem IsPairReadout.add {m : ℕ} {p q : Alg m →ₗ[ℂ] ℂ}
    (hp : IsPairReadout p) (hq : IsPairReadout q) : IsPairReadout (p+q) :=
  ⟨by simp [hp.1,hq.1], fun X Y hx hy => by
    simp only [LinearMap.add_apply, hp.2 X Y hx hy, hq.2 X Y hx hy]; ring⟩

private theorem IsPairReadout.sub {m : ℕ} {p q : Alg m →ₗ[ℂ] ℂ}
    (hp : IsPairReadout p) (hq : IsPairReadout q) : IsPairReadout (p-q) :=
  ⟨by simp [hp.1,hq.1], fun X Y hx hy => by
    simp only [LinearMap.sub_apply, hp.2 X Y hx hy, hq.2 X Y hx hy]; ring⟩

private theorem IsPairReadout.smul {m : ℕ} {q : Alg m →ₗ[ℂ] ℂ}
    (hq : IsPairReadout q) (a : ℂ) : IsPairReadout (a • q) :=
  ⟨by simp [hq.1], fun X Y hx hy => by
    simp only [LinearMap.smul_apply, smul_eq_mul, hq.2 X Y hx hy]; ring⟩

/-- The signed kinetic series reconstructs the actual undivided successor
using its summed stencil and the finite vacuum guard. -/
theorem nativeKineticTestTwo_succ_hasSum_of_stencil
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (hUV : ∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
      packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian g L N) ≠ 0)
    (hIR : ∀ k < j, nativeReceivingVacuum D g L k ≠ 0)
    (hW : nativeReceivingVacuum D g L j ≠ 0) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let A := nativeCenteredLogCoefficient D g 1 L j 0 0
    Summable (fun k => ‖nativeKineticTestTwo c L (A k)‖) →
    HasSum (fun k => nativeKineticTestTwo c L (A k))
      (nativeKineticTestTwo c L (gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g (j+1) L)) := by
  intro c P A hSum
  let C := nativeReceivingCovariance D g L j
  let X := substitute (gmt20NativeShellInput P c L (nativeStepRatio D g j)
    (gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j L))
  let q := nativeKineticTestTwo c L
  have hq : IsPairReadout q := by
    unfold q nativeKineticTestTwo
    exact ((((nativeSourceProbe_isPairReadout c L (0,0) 1).sub
      (nativeSourceProbe_isPairReadout c L (0,-1) 1)).add
      (nativeSourceProbe_isPairReadout c L (-1,0) 1)).sub
      (nativeSourceProbe_isPairReadout c L (-1,-1) 1)).smul _
  have hA (n : ℕ) : A n = stepLogCoefficient C X n := by
    simp only [A, nativeCenteredLogCoefficient, zero_mul, add_zero, mul_one, C, X, P, c]
  simp_rw [hA] at hSum ⊢
  exact stepLog_pairRead_hasSum C (scalarPart_nativeReceivingExponent_eq_zero_of_vacua D g L j hUV hIR)
    (nativeCenteredExponent_even D g L j) q hq hW hSum

end TiltedIsing.Impl.Reference.Packet7R1
