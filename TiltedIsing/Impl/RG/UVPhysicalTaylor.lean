-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVRetainedCoordinates
import TiltedIsing.Impl.RG.UVProjectedTaylor
import all TiltedIsing.Impl.Reference.GMT20UVConnectedLog
import all TiltedIsing.Impl.Reference.ReceivingParity
import all TiltedIsing.Impl.Reference.ReceivingLabelledSeries
import TiltedIsing.Impl.Reference.PlaneCovarianceEntry
import Mathlib.Tactic

/-! # Physical finite-cutoff Taylor coefficients -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The positive-field Taylor coefficient of the physical finite-cutoff
 logarithm is the finite retained cumulant of the actual UV vertex
and the independently tested density vertices. -/
theorem packet9UV_physicalTaylor_eq_nativeCumulant
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) (N : ℤ)
    (hN : packet7InitialRadius D ≤ gmt20NativeUVRadius N)
    {m : ℕ} (J : Fin m → ℤˣ → ℝ × ℝ → ℂ) (r : ℕ)
    {S : Finset (Fin (4 * irDim (packet7InitialRadius D) L))} (hS : S.Nonempty) :
    let P := packet7C3Parameters D
    let b := gmt20NativeUVRadius N
    let c := packet7InitialRadius D
    let R := gmt20NativeRestrictModes b c L
    let C := Matrix.diagonal (gmt20NativeUVCovariance P packet7C3UVProfile c L N)
    let A := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian 1 L N
    let B i := gmt20NativeProfileInsertion P packet7C3UVProfile L N (J i)
    let U (i : Fin (m+r)) :=
      if hi : i.val < r then A else B ⟨i.val-r, by omega⟩
    let raw (g : ℂ) (t : Fin m → ℂ) :=
      coordV2 S (gmt20NativeRestrictModes c c L
        (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian g J L N t))
    taylorV2 r raw = ((r.factorial : ℂ) * (m.factorial : ℂ))⁻¹ *
      (basis _).coord S (R (phiEmbed (gaussianCovarianceJointCumulant C
        (fun i => splitAlg (substitute (U i)))))) := by
  classical
  intro P b c R C A B U raw
  let X : (ℂ × (Fin m → ℂ)) →ₗ[ℂ] Alg (irDim b L) :=
    { toFun := fun x => substitute (x.1 • A + ∑ i, x.2 i • B i)
      map_add' := by
        intro x y
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
        abel
      map_smul' := by
        intro z x
        simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          mul_smul, ← Finset.smul_sum, ← smul_add, map_smul] }
  have hc : 0 < c := Packet7R1.packet7InitialRadius_pos D
  have hsub : irModes c L ⊆ irModes b L := by
    intro n hn
    by_contra hm
    exact (not_lt_of_ge (hN.trans (le_planeNorm_of_not_mem_irModes (hc.trans_le hN) hL hm)))
      (Finset.mem_filter.mp hn).2
  let inj : IRPair c L → IRPair b L := fun j => (⟨j.1.val, hsub j.1.property⟩, j.2)
  have hdim : irDim c L ≤ irDim b L :=
    Fintype.card_le_of_injective inj (by
      intro x y h
      exact Prod.ext (Subtype.ext (congrArg (fun j : IRPair b L => j.1.val) h)) (congrArg (fun j : IRPair b L => j.2) h))
  have hscalar (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
      scalarPart (if packet7C3UVProfile.cutoff P L N n = 0 then 0
        else phiMode (gmt20NativeUVRadius N) L p n w) = 0 := by
    split_ifs <;> simp [scalarPart_phiMode]
  have hA : scalarPart A = 0 := by
    simpa only [scalarPart_substitute] using
      scalarPart_nativeUVExponent P packet7C3UVProfile packet7Gaussian 1 L N
  have hB (i : Fin m) : scalarPart (B i) = 0 := by
    simp only [B, gmt20NativeProfileInsertion, map_smul, map_sum, scalarPart_mul, hscalar,
      mul_zero, smul_zero, Finset.sum_const_zero]
  have hX (x : ℂ × (Fin m → ℂ)) : scalarPart (X x) = 0 := by
    change scalarPart (substitute _) = 0
    simp only [scalarPart_substitute, map_add, map_smul, map_sum, hA, hB, smul_zero,
      Finset.sum_const_zero, add_zero]
  have hpar (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
      parityMap _ (if packet7C3UVProfile.cutoff P L N n = 0 then 0
        else phiMode (gmt20NativeUVRadius N) L p n w) =
        -(if packet7C3UVProfile.cutoff P L N n = 0 then 0
          else phiMode (gmt20NativeUVRadius N) L p n w) := by
    split_ifs <;> simp [Packet7R1.parityMap_phiMode]
  have hAP : parityMap _ A = A :=
    Packet7R1.parityMap_nativeUVVertex P packet7C3UVProfile packet7Gaussian 1 L N
  have hBP (i : Fin m) : parityMap _ (B i) = B i := by
    simp only [B, gmt20NativeProfileInsertion, map_smul, map_sum, map_mul, hpar, neg_mul_neg]
  have hXP (x : ℂ × (Fin m → ℂ)) : parityMap _ (splitAlg (X x)) = splitAlg (X x) := by
    rw [show X x = substitute (x.1 • A + ∑ i, x.2 i • B i) from rfl]
    unfold splitAlg substitute
    simp only [Packet7R1.parityMap_exteriorMap, map_add, map_smul, map_sum, hAP, hBP]
  have hR (x : Algebra (irDim b L)) :
      scalarPart (R (phiEmbed x)) = grassmannScalarPart _ x := by
    rw [show scalarPart (R (phiEmbed x)) = scalarPart (phiEmbed x) from
      scalarPart_restrictModes b c L (phiEmbed x)]
    rw [scalarPart_phiEmbed, grassmannScalarPart_eq_augmentation]
    rfl
  have hPhysical (g : ℂ) (t : Fin m → ℂ) :
      raw g t = (basis _).coord S (logNormalized
        (R (partialWick (gmt20NativeUVCovariance P packet7C3UVProfile c L N) (expTrunc (X (g,t)))))) := by
    rw [show raw g t = _ from packet9UVPositiveField_projectedCoord_eq D g J L N t hS.ne_empty]
    have hv : gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N = g • A := by
      simp [A, gmt20NativeUVVertex, div_eq_mul_inv, smul_smul, mul_assoc]
    unfold gmt20SignedUVWeight
    rw [hv]
    rfl
  rw [show raw = _ from funext fun g => funext (hPhysical g)]
  have h := packet9UV_taylorV2_eq_projectedCumulant_of_linearExponent hdim
    (gmt20NativeUVCovariance P packet7C3UVProfile c L N) R hR X hX
    (fun x y => Packet7R1.gaussianExternal_commute_of_parity _ _ (hXP x)) S hS r
  let w (i : Fin (m+r)) : ℂ × (Fin m → ℂ) :=
    if hi : i.val < r then (1, 0) else (0, Pi.single ⟨i.val-r, by omega⟩ 1)
  have hUX : (fun i => splitAlg (X (w i))) = fun i => splitAlg (substitute (U i)) := by
    funext i
    have hx (x : ℂ × (Fin m → ℂ)) : X x = substitute (x.1 • A + ∑ j, x.2 j • B j) := rfl
    rw [hx]
    by_cases hi : i.val < r
    · simp [hi, U, w]
    · dsimp only [U, w]
      rw [dif_neg hi, dif_neg hi]
      simp only [zero_smul, zero_add]
      congr 2
      rw [Finset.sum_eq_single_of_mem ⟨i.val-r, by omega⟩ (Finset.mem_univ _)]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
  refine h.trans ?_
  change ((r.factorial : ℂ) * (m.factorial : ℂ))⁻¹ * (basis _).coord S
    (R (phiEmbed (gaussianCovarianceJointCumulant C (fun i => splitAlg (X (w i)))))) = _
  rw [hUX]

end TiltedIsing.Impl.RG.Weak51
