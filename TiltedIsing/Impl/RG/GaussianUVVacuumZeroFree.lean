-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVInputRevised
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopCutoff
public import TiltedIsing.Impl.Reference.NativeUVInputC3CompactStatement
public import TiltedIsing.Impl.Reference.C3QuarticUniformUVGuard
import TiltedIsing.Impl.Reference.NativeUVInputC3TopVacuumGuard
import TiltedIsing.Impl.Reference.NativeUVInputStatement
import TiltedIsing.Impl.Reference.C3AnnularFourierUnits
import TiltedIsing.Impl.Reference.C3AnnularTopMask
import TiltedIsing.Impl.Reference.C3AnnularCanonicalVertex
import TiltedIsing.Impl.Reference.C3AnnularCanonicalProjection
import TiltedIsing.Impl.Reference.GMT17NativeShellProfile
import all TiltedIsing.Impl.Reference.GMT20UVRealVacuum
import all TiltedIsing.Impl.Reference.C3WardNativeAddition
import all TiltedIsing.Impl.Reference.GMT20UVConnectedLog
import Mathlib.Tactic

/-! # Vacuum zero-freeness at every allowed cutoff -/

@[expose] public section

open Set

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
  TiltedIsing.Impl.Reference.GMT17NativeShell

private theorem packet7C3_scaleZeroCutoff_zero_of_topCutoff_zero_allM
    (L : ℝ) (top : NativeUVC3TopDilation) (M : ℕ) (p : ℤ × ℤ)
    (h : nativeUVC3TopCutoff L top M p = 0) :
    nativeUVC3ScaleCutoff L 0 p = 0 := by
  let r := momentumNorm (referenceDensityShellMomentum L p)
  have hr : 0 ≤ r := momentumNorm_nonneg _
  have hprofile : cdf (-2 * ((top : ℝ) * (2 : ℝ)^(-(M : ℤ)) * r) + 3) = 0 := by
    simpa [nativeUVC3TopCutoff, GMT17Native.chartProfile, r] using h
  have hreflect := cdf_reflect (-2 * ((top : ℝ) * (2 : ℝ)^(-(M : ℤ)) * r) + 3)
  have hOne : cdf (2 * ((top : ℝ) * (2 : ℝ)^(-(M : ℤ)) * r) - 3) = 1 := by
    rw [show -(-2 * ((top : ℝ) * (2 : ℝ)^(-(M : ℤ)) * r) + 3) =
      2 * ((top : ℝ) * (2 : ℝ)^(-(M : ℤ)) * r) - 3 by ring] at hreflect
    rw [hprofile, zero_add] at hreflect
    exact hreflect
  have harg : 2 ≤ (top : ℝ) * (2 : ℝ)^(-(M : ℤ)) * r := by
    have h := (cdf_eq_one_iff _).mp hOne
    linarith
  have hpow : (2 : ℝ)^(-(M : ℤ)) ≤ 1 := by
    rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hscale : (top : ℝ) * (2 : ℝ)^(-(M : ℤ)) ≤ 1 := by
    calc
      (top : ℝ) * (2 : ℝ)^(-(M : ℤ)) ≤ 1 * (2 : ℝ)^(-(M : ℤ)) :=
        mul_le_mul_of_nonneg_right top.property.2 (by positivity)
      _ ≤ 1 * 1 := by simpa using hpow
      _ = 1 := by norm_num
  have harg_le : (top : ℝ) * (2 : ℝ)^(-(M : ℤ)) * r ≤ r := by
    calc
      (top : ℝ) * (2 : ℝ)^(-(M : ℤ)) * r ≤ 1 * r :=
        mul_le_mul_of_nonneg_right hscale hr
      _ = r := one_mul r
  have hr₂ : 2 ≤ r := harg.trans harg_le
  unfold nativeUVC3ScaleCutoff
  simp only [neg_zero, zpow_zero, one_mul]
  exact GMT17Native.chartProfile.eq_zero r hr₂

private theorem wardTopVacuum_removeMask_allM (T : ℝ) (hT : 0 < T)
    (t : NativeUVC3TopDilation) (M : ℕ) :
    let m := Fintype.card (ReferenceDensityTorusFieldMode T hT (M+1))
    let keep (i : Fin m) :=
      nativeUVC3TopCutoff T t M (referenceDensityTorusDecode T hT (M+1) i).2.val ≠ 0
    let D := -nativeUVC3TopBandCovariance T hT t 0 M
    ∀ X : Algebra m, gaussianCovarianceFunctional D
      (ExteriorAlgebra.map (packet7C3FourierMask keep) X) =
        gaussianCovarianceFunctional D X := by
  classical
  intro m keep D X
  let S := Finset.univ.filter keep
  have hmap : packet7C3FourierMask keep = finiteVolumeActiveModeProjection S := by
    unfold packet7C3FourierMask finiteVolumeActiveModeProjection
    congr 1 <;> funext i j <;>
      by_cases hi : keep i <;> simp [S, hi, Pi.single_apply, eq_comm]
  rw [hmap]
  apply finiteVolumeActiveModeProjection_gaussian
  · intro i hi j
    have hz : ¬ keep i := by simpa [S] using hi
    have hcut : nativeUVC3TopCutoff T t M (referenceDensityTorusDecode T hT (M+1) i).2.val = 0 := by
      simpa [keep] using hz
    rw [show D i j = -nativeUVC3TopBandCovariance T hT t 0 M i j from rfl]
    by_cases hij : i = j
    · subst j
      have h₀ := packet7C3_scaleZeroCutoff_zero_of_topCutoff_zero_allM T t M
        (referenceDensityTorusDecode T hT (M+1) i).2.val hcut
      simp only [nativeUVC3TopBandCovariance, Matrix.diagonal_apply_eq,
        nativeUVC3TopBandMultiplier, hcut, h₀, sub_self, Complex.ofReal_zero,
        zero_div, mul_zero, neg_zero]
    · simp [nativeUVC3TopBandCovariance, hij]
  · intro j hj i
    have hz : ¬ keep j := by simpa [S] using hj
    have hcut : nativeUVC3TopCutoff T t M (referenceDensityTorusDecode T hT (M+1) j).2.val = 0 := by
      simpa [keep] using hz
    rw [show D i j = -nativeUVC3TopBandCovariance T hT t 0 M i j from rfl]
    by_cases hij : i = j
    · subst i
      have h₀ := packet7C3_scaleZeroCutoff_zero_of_topCutoff_zero_allM T t M
        (referenceDensityTorusDecode T hT (M+1) j).2.val hcut
      simp only [nativeUVC3TopBandCovariance, Matrix.diagonal_apply_eq,
        nativeUVC3TopBandMultiplier, hcut, h₀, sub_self, Complex.ofReal_zero,
        zero_div, mul_zero, neg_zero]
    · simp [nativeUVC3TopBandCovariance, hij]

private theorem wardNativeVacuum_signedTransport_allM {m n : ℕ} (C : Fin m → ℂ)
    (D : Matrix (Fin n) (Fin n) ℂ) (e : Fin m ↪ Fin n) (a : ℂ) (V : Alg m)
    (hC : Matrix.diagonal C = (a*a) • D.submatrix e e) (hV : scalarPart V = 0) :
    let F := (ExteriorAlgebra.map (packet7C3SignedFieldEmbedding e a)).comp
      (gmt20NativeUVBareColourMap m)
    scalarPart (partialWick C (expTrunc (substitute V))) =
      gaussianCovarianceFunctional (-D) (IsNilpotent.exp (F V)) := by
  intro F
  have hsub : substitute (expTrunc V) = expTrunc (substitute V) := by
    simp only [expTrunc, map_sum, map_smul, map_pow]
  have hread := partialWick_vacuum_moment C (expTrunc V) 1
  simp only [pow_one, hsub, hC] at hread
  have hfield := signedField_vacuumPullback e a D (gmt20NativeUVBareColourMap m (expTrunc V))
  change gaussianCovarianceFunctional (-D) (F (expTrunc V)) =
    gaussianCovarianceFunctional ((a*a) • D.submatrix e e)
      (gmt20NativeUVBareColourMap m (expTrunc V)) at hfield
  rw [hread, ← hfield, expTrunc_eq_exp hV, (isNilpotent_of_scalarPart_eq_zero hV).map_exp F]

/-- Scalar projection of the selected-cutoff change of units, including its
first top index `M = 0`. The compact quartic guard supplies the same vacuum
estimate there; the enlarged carrier contains the complete top support. -/
theorem packet7C3WardUVVacuum_eq_transported_allM
    (G : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L) (k : ℤ)
    (hs : 0 < packet7InitialRadius G / 2) (hk : (2 : ℝ)^k ≤ packet7InitialRadius G / 2)
    [Fact (0 < (packet7InitialRadius G / 2)*L)]
    (t : NativeUVC3TopDilation) (M : ℕ)
    (htop : ∀ n, (packet7C3Parameters G).uvCutoff L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius G / 2)*L) t M n) (g : ℂ) :
    let s := packet7InitialRadius G / 2
    let T := s*L
    let hT := mul_pos hs hL
    let P := packet7C3Parameters G
    let N : ℤ := (M : ℤ)+k+1
    scalarPart (gmt20NativeUVWeight P packet7C3UVProfile (packet7InitialRadius G)
      packet7Gaussian g L N) =
      gaussianCovarianceFunctional (-nativeUVC3TopBandCovariance T hT t 0 M)
        (IsNilpotent.exp (referenceDensityTorusInteraction T hT (M+1)
          (g / (P.discriminant : ℂ))
          (referenceUV_potentialFourier T (nativeUVTorusPotential T s hT hs)))) := by
  intro s T hT P N
  let b := gmt20NativeUVRadius N
  let m := irDim b L
  let e := ((irEquiv b L).symm.toEmbedding.trans
    (packet7C3_uvMode_topEmbedding s L hs hL k hk M)).trans
      (referenceDensityTorusFieldModeEquiv T hT (M+1)).toEmbedding
  let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
  let D := nativeUVC3TopBandCovariance T hT t 0 M
  let C := gmt20NativeUVCovariance P packet7C3UVProfile (packet7InitialRadius G) L N
  let V := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N
  let F := (ExteriorAlgebra.map (packet7C3SignedFieldEmbedding e a)).comp
    (gmt20NativeUVBareColourMap m)
  let W := referenceDensityTorusInteraction T hT (M+1) (g / (P.discriminant : ℂ))
    (referenceUV_potentialFourier T (nativeUVTorusPotential T s hT hs))
  let keep i := nativeUVC3TopCutoff T t M
    (referenceDensityTorusDecode T hT (M+1) i).2.val ≠ 0
  let R := ExteriorAlgebra.map (packet7C3FourierMask keep)
  have ha : a * a = ((s : ℂ)^3 * (P.sqrtDisc : ℂ))⁻¹ := by
    dsimp only [a]
    have hs₀ : 0 ≤ s := hs.le
    have hpos : 0 ≤ s ^ 3 * P.sqrtDisc := mul_nonneg (pow_nonneg hs₀ _) P.sqrtDisc_pos.le
    rw [← mul_inv, ← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt hpos,
      Complex.ofReal_mul, Complex.ofReal_pow]
  have hC : Matrix.diagonal C = (a*a) • D.submatrix e e := by
    rw [ha]
    exact packet7C3_uvCovariance_eq_topSubmatrix G L hL k hs hk t M htop
  have hvertex : F V = R W :=
    packet7C3_bareVertex_eq_maskedTorusInteraction G L hL k hs hk t M htop g
  have hV : scalarPart V = 0 := by
    have h := scalarPart_nativeUVExponent P packet7C3UVProfile packet7Gaussian g L N
    rwa [scalarPart_substitute] at h
  have hW := referenceDensityTorusInteraction_even_zeroScalar T hT (M+1)
    (g / (P.discriminant : ℂ))
    (referenceUV_potentialFourier T (nativeUVTorusPotential T s hT hs))
  have hnW := grassmannEven_zeroScalar_isNilpotent W hW.1 hW.2
  have h := wardNativeVacuum_signedTransport_allM C D e a V hC hV
  change _ = gaussianCovarianceFunctional (-D) (IsNilpotent.exp (F V)) at h
  rw [hvertex, ← hnW.map_exp R] at h
  change scalarPart (gmt20NativeRestrictModes b (packet7InitialRadius G) L
    (partialWick C (expTrunc (substitute V)))) =
      gaussianCovarianceFunctional (-D) (IsNilpotent.exp W)
  rw [scalarPart_restrictModes, h]
  exact wardTopVacuum_removeMask_allM T hT t M (IsNilpotent.exp W)

end TiltedIsing.Impl.Reference

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock GMT20Parameters

/-- The finite-cutoff vacuum increment is zero-free on one native
coupling disc for every period and cutoff admitted by the input. -/
theorem packet8UVVacuumZeroFree_of_compactQuarticGuard
    (D : AdaptedInfraredCutoffData) : ∃ γ : ℝ, Packet8UVVacuumZeroFree D γ := by
  let s : ℝ := packet7InitialRadius D / 2
  let K : Set ℝ := {s}
  have hs : 0 < s := by
    unfold s packet7InitialRadius
    exact div_pos (div_pos (mul_pos (by norm_num) D.shell.dStar.property)
      (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))) (by norm_num)
  have hK : IsCompact K := isCompact_singleton
  have hpos : K ⊆ Ioi 0 := by
    intro w hw
    change w = s at hw
    subst w
    exact hs
  obtain ⟨ε, hε, H⟩ :=
    nativeUVC3TopVacuum_ne_zero_on_compact K hK hpos
  let γ : ℝ := packet8UVDiscriminant D * ε
  have hΔ : 0 < (packet7C3Parameters D).discriminant := by
    rw [packet7C3_discriminant_eq]
    exact referenceLatticeOriented_det_pos D
  have hΔeq : packet8UVDiscriminant D = (packet7C3Parameters D).discriminant := by
    exact (packet7C3_discriminant_eq D).symm
  have hγ : 0 < γ := by
    dsimp [γ]
    rw [hΔeq]
    exact mul_pos hΔ hε
  refine ⟨γ, ?_⟩
  refine ⟨hγ, ?_⟩
  intro L hsize N hcut u hu
  have hunit : packet8UVLengthUnit D = s := by
    dsimp [packet8UVLengthUnit, s, packet7InitialRadius]
    ring
  have hsize' : 8 ≤ s*L := by
    have h := hsize
    rw [packet8UVTorusSize, hunit] at h
    exact h
  have hrad : packet7InitialRadius D = 2*s := by
    dsimp [s, packet7InitialRadius]
    ring
  have hsL : 0 < s*L := by
    exact (show (0 : ℝ) < 8 by norm_num).trans_le hsize'
  have hL : 0 < L := by
    by_contra hL0
    have hprod : s*L ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.le (le_of_not_gt hL0)
    linarith [hsize']
  have hT : 1 ≤ s*L := by
    exact (by norm_num : (1 : ℝ) ≤ 8).trans hsize'
  have hNpow : s ≤ (2 : ℝ)^N := by
    unfold gmt20NativeUVRadius at hcut
    rw [hrad] at hcut
    have hpow : (2 : ℝ)^(N+1) = 2 * (2 : ℝ)^N := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      ring
    rw [hpow] at hcut
    nlinarith
  obtain ⟨hs', k, hk, t, htopAll⟩ := packet7C3_selectedTopCarrier D
  have hsmall : ‖u / ((packet7C3Parameters D).discriminant : ℂ)‖ ≤ ε := by
    rw [norm_div, Complex.norm_of_nonneg hΔ.le, div_le_iff₀ hΔ]
    calc
      ‖u‖ ≤ γ := hu.le
      _ = packet8UVDiscriminant D * ε := rfl
      _ = ε * (packet7C3Parameters D).discriminant := by
        rw [hΔeq]
        ring
  letI : Fact (0 < s*L) := ⟨hsL⟩
  have hnative : scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
      packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian u L N) ≠ 0 := by
    by_cases hsk : s = (2 : ℝ)^k
    · have hNk : k ≤ N := by
        apply (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
        simpa [hsk] using hNpow
      let M : ℕ := (N-k).toNat
      have hM : (M : ℤ) = N-k := by
        dsimp [M]
        exact Int.toNat_of_nonneg (by omega)
      have hidx : (M : ℤ) + (k-1) + 1 = N := by omega
      have hk' : (2 : ℝ)^(k-1) ≤ s := by
        rw [hsk]
        exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      let top : NativeUVC3TopDilation := ⟨1, by norm_num⟩
      have hcutoff (n : ℤ × ℤ) :
          (packet7C3Parameters D).uvCutoff L N n =
            nativeUVC3TopCutoff (s*L) top M n := by
        have hbase : (packet7C3Parameters D).uvCutoff L N n =
            GMT17Native.chartProfile
              (s * (2 : ℝ)^(-N) * momentumNorm (referenceDensityShellMomentum (s*L) n)) := by
          calc
            (packet7C3Parameters D).uvCutoff L N n = nativeUVC3ScaleCutoff L N n :=
              (nativeUVC3ScaleCutoff_eq_uvCutoff D L N n).symm
            _ = GMT17Native.chartProfile
                (s * (2 : ℝ)^(-N) * planeNorm (adaptedMode (s*L) n)) :=
              nativeUVC3_uvCutoff_dilate s L hs hL N n
            _ = _ := by
              rw [show referenceDensityShellMomentum (s*L) n = adaptedMode (s*L) n from rfl]
              rfl
        have hexp : (2 : ℝ)^(-(M : ℤ)) = s * (2 : ℝ)^(-N) := by
          rw [hM, hsk]
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1
          omega
        rw [hbase]
        rw [nativeUVC3TopCutoff, one_mul, ← hexp]
      have htop : ∀ n, (packet7C3Parameters D).uvCutoff L
          ((M : ℤ)+(k-1)+1) n = nativeUVC3TopCutoff (s*L) top M n := by
        intro n
        rw [hidx]
        exact hcutoff n
      have htrans := packet7C3WardUVVacuum_eq_transported_allM D L hL (k-1)
        hs' hk' top M htop u
      rw [hidx] at htrans
      have hguard := H ⟨s, by simp [K]⟩ (s*L) hsL hT top M
        (u / ((packet7C3Parameters D).discriminant : ℂ)) hsmall
      rw [htrans]
      exact hguard
    · have hklt : (2 : ℝ)^k < s := lt_of_le_of_ne hk (Ne.symm hsk)
      have hNk : k < N := by
        by_contra hn
        have hpow : (2 : ℝ)^N ≤ (2 : ℝ)^k :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show N ≤ k by omega)
        linarith [hNpow]
      let M : ℕ := (N-k-1).toNat
      have hM : (M : ℤ) = N-k-1 := by
        dsimp [M]
        exact Int.toNat_of_nonneg (by omega)
      have hidx : (M : ℤ)+k+1 = N := by omega
      have htop : ∀ n, (packet7C3Parameters D).uvCutoff L
          ((M : ℤ)+k+1) n = nativeUVC3TopCutoff (s*L) t M n := by
        intro n
        exact htopAll L hL M n
      have htrans := packet7C3WardUVVacuum_eq_transported_allM D L hL k
        hs' hk t M htop u
      rw [hidx] at htrans
      have hguard := H ⟨s, by simp [K]⟩ (s*L) hsL hT t M
        (u / ((packet7C3Parameters D).discriminant : ℂ)) hsmall
      rw [htrans]
      exact hguard
  have hzero : (Fin.elim0 : Fin 0 → ℂ) = 0 := by
    funext i
    exact Fin.elim0 i
  rw [hzero, gmt20SignedUVWeight_zero]
  exact hnative

end TiltedIsing.Impl.RG.Weak51
