-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopScalarUniform
import TiltedIsing.Impl.RG.ReferencePlanarAdaptedGrassmannTransport
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation
import Mathlib.Tactic

/-! # Absolute summability of the C.3 vacuum at fixed upper cutoff -/

public section

open Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem zeroBand_connected_scalar {n : ℕ} (V : Algebra n)
    (hV : grassmannScalarPart n V = 0) (r : ℕ) :
    grassmannScalarPart n (diracSuccessiveConnectedCoefficient [0] V r) = 0 := by
  let B : Fin n → Fin n → ℂ := 0
  let E := firstStepGaussianLinearGeneratorMap B B
  have hE : E = 0 := by
    apply (Pi.basisFun ℂ (Fin (2*n))).ext
    intro i
    simp [E, B, firstStepGaussianLinearGeneratorMap]
  have hmap : ExteriorAlgebra.map E =
      (Algebra.ofId ℂ (Algebra n)).comp ExteriorAlgebra.algebraMapInv := by
    rw [hE]
    apply ExteriorAlgebra.hom_ext
    ext x
    simp [ExteriorAlgebra.algebraMapInv]
  have hP : (ExteriorAlgebra.algebraMapInv : Algebra n →ₐ[ℂ] ℂ) V = 0 := by
    simpa only [grassmannScalarPart_eq_augmentation, AlgHom.toLinearMap_apply] using hV
  have hEV : ExteriorAlgebra.map E V = 0 := by
    rw [hmap, AlgHom.comp_apply, hP, map_zero]
  have h := referencePlanar_connectedCoefficient_colourLinear ([0] : List (Matrix (Fin n) (Fin n) ℂ))
    B B V r
  have hcov : (Matrix.of fun i j : Fin n => ∑ a : Fin n, ∑ b : Fin n,
      B i a * (0 : Matrix (Fin n) (Fin n) ℂ) a b * B j b) = 0 := by ext i j; simp
  change diracSuccessiveConnectedCoefficient [0] (ExteriorAlgebra.map E V) r =
    ExteriorAlgebra.map E (diracSuccessiveConnectedCoefficient [(Matrix.of fun i j =>
      ∑ a, ∑ b, B i a * (0 : Matrix (Fin n) (Fin n) ℂ) a b * B j b)] V r) at h
  rw [hEV, hcov] at h
  cases r with
  | zero => simp [diracSuccessiveConnectedCoefficient, diracLogMomentCoefficient]
  | succ r =>
    have hzero := referencePlanar_successiveConnected_smul
      ([0] : List (Matrix (Fin n) (Fin n) ℂ)) V 0 (r+1)
    simp only [zero_smul, zero_pow (Nat.succ_ne_zero r)] at hzero
    have H := congrArg (grassmannScalarPart n) (hzero.symm.trans h)
    simpa only [map_zero, grassmannScalarPart_exteriorMap] using H.symm

private theorem nativeUVC3TopVacuumCoefficient_unit_top_eq_zero
    (L w : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < w) (M r : ℕ) :
    nativeUVC3TopVacuumCoefficient L w hL hw ⟨1, by norm_num⟩ M M r = 0 := by
  have hC : nativeUVC3TopBandCovariance L hL ⟨1, by norm_num⟩ M M = 0 := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [nativeUVC3TopBandCovariance, nativeUVC3TopBandMultiplier, nativeUVC3TopCutoff_one]
    · simp [nativeUVC3TopBandCovariance, Matrix.diagonal_apply_ne _ hij]
  unfold nativeUVC3TopVacuumCoefficient
  rw [hC, neg_zero, zeroBand_connected_scalar _ (referenceDensityTorusInteraction_even_zeroScalar
    L hL (M+1) 1 _).2, mul_zero]

/-- The vacuum series is absolutely summable at each finite cutoff
on a disc chosen before the width, period, cutoff and residual top. -/
theorem nativeUVC3TopVacuumCoefficient_summable_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000*ε ≤ 1/64) :
    ∃ γ > 0, ∀ (w : K) (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
      ∀ (t : NativeUVC3TopDilation) (M : ℕ) (u : ℂ), ‖u‖ ≤ γ →
        Summable fun r => ‖u^r * nativeUVC3TopVacuumCoefficient L w hL (hpos w.property) t 0 M r‖ := by
  obtain ⟨c,hc,b,hb,γ,hγ,C,hC,H⟩ := nativeUVC3TopScalarShellMass_on_compact K hK hpos ε hε hsmall
  refine ⟨γ,hγ,?_⟩
  intro w L _ hL hside t M u hu
  let unit : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  let V (t : NativeUVC3TopDilation) (k r : ℕ) :=
    nativeUVC3TopVacuumCoefficient L w hL (hpos w.property) t k M r
  have hStep (h : ℕ) (h₁ : 1 ≤ h) (h₂ : h ≤ M+1) :
      let t' := if h = M+1 then unit else t
      Summable fun r => ‖u^r * (V t (h-1) r - V t' (min h M) r)‖ := by
    intro t'
    have h := H w w.property L hL hside t M h h₁ h₂ 0
    have hfin := (lt_of_le_of_lt h ENNReal.ofReal_lt_top).ne
    have hs := ENNReal.summable_toReal hfin
    simp only [nativeUVC3TopScalarShellMass, Nat.lt_irrefl, dite_false, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hγ.le, toReal_enorm] at hs
    refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun r => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg u) hu _) (norm_nonneg _)
  have hBase : Summable (fun r => ‖u^r * V t M r‖) := by
    have h := hStep (M+1) (by omega) le_rfl
    simp only [ite_true, min_eq_right (Nat.le_succ M), Nat.add_sub_cancel] at h
    refine h.congr fun r => ?_
    have hz : V unit M r = 0 :=
      nativeUVC3TopVacuumCoefficient_unit_top_eq_zero L w hL (hpos w.property) M r
    rw [hz, sub_zero]
  have hDown (k : ℕ) (hk : k ≤ M) : Summable (fun r => ‖u^r * V t k r‖) := by
    refine Nat.decreasingInduction' (fun i hi _ ih => ?_) hk hBase
    have h := hStep (i+1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel, if_neg (show i+1 ≠ M+1 by omega),
      min_eq_left (show i+1 ≤ M by omega)] at h
    refine (h.add ih).of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_)
    have hpair : u^r * V t i r =
        u^r * (V t i r - V t (i+1) r) + u^r * V t (i+1) r := by ring
    exact (congrArg norm hpair).le.trans (norm_add_le _ _)
  exact hDown 0 (Nat.zero_le M)

end TiltedIsing.Impl.Reference
