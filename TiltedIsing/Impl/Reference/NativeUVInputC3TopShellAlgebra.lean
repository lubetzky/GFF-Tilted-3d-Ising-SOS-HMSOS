-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3CompactStatement
public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellAlgebra
public import TiltedIsing.Impl.Reference.NativeUVInputC3AmbientBand
import Mathlib.Tactic

/-! # Shell splitting with the transported Appendix C.3 upper cutoff -/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The exact upper band is the canonical band plus the partial upper
shell, as a Fourier multiplier at each label. -/
theorem nativeUVC3TopBandMultiplier_eq_add (L : ℝ) (t : NativeUVC3TopDilation)
    (h : ℤ) (M : ℕ) (ω : Bool) (n : ℤ × ℤ) :
    nativeUVC3TopBandMultiplier L t h M ω n =
      nativeUVC3BandMultiplier L h M ω n + nativeUVC3TopShellMultiplier L t M ω n := by
  change _ = _ + (((nativeUVC3TopCutoff L t M n - nativeUVC3ScaleCutoff L M n : ℝ) : ℂ) /
    referenceDensityShellDispersion ω (referenceDensityShellMomentum L n))
  simp only [nativeUVC3TopBandMultiplier, nativeUVC3BandMultiplier, ← add_div]
  push_cast
  congr 1
  ring

/-- The dilated band differs from the canonical spatial band by the
same partial top shell whose Gram and weighted mass are controlled. -/
theorem nativeUVC3TopSpatialBand_eq_add (L : ℝ) (hL : 0 < L) (t : NativeUVC3TopDilation)
    (h : ℤ) (M : ℕ) (hh : h ≤ M) (ω : Bool) (x : ℝ × ℝ) :
    nativeUVC3TopSpatialBand L hL t h M ω x =
      nativeUVC3SpatialBand L hL h M ω x + nativeUVC3TopShellKernel L hL t M ω x := by
  have hband := (nativeUVC3SpatialBandOn_eq_spatialBand L hL h M ω x).symm.trans
    (nativeUVC3SpatialBandOn_eq_of_ambient_le L hL h M M (M+1) hh le_rfl (Nat.le_succ M) ω x)
  rw [hband]
  unfold nativeUVC3TopSpatialBand nativeUVC3SpatialBandOn nativeUVC3TopShellKernel nativeUVC3TopShellActive
  simp only [nativeUVC3TopBandMultiplier_eq_add, add_mul, Finset.sum_add_distrib, mul_add,
    Finset.sum_filter]
  congr 2
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : nativeUVC3TopCutoff L t M n.1 = nativeUVC3ScaleCutoff L M n.1
  · have hz : nativeUVC3TopShellMultiplier L t M ω n.1 = 0 := by
      change ((nativeUVC3TopCutoff L t M n.1 - nativeUVC3ScaleCutoff L M n.1 : ℝ) : ℂ) / _ = 0
      rw [hn, sub_self, Complex.ofReal_zero, zero_div]
    simp [hn, hz]
  · simp [hn]

/-- At unit dilation the full signed band agrees with the canonical band
on its smaller carrier. -/
theorem nativeUVC3TopSpatialBand_one (L : ℝ) (hL : 0 < L)
    (h : ℤ) (M : ℕ) (hh : h ≤ M) (ω : Bool) (x : ℝ × ℝ) :
    nativeUVC3TopSpatialBand L hL ⟨1, by norm_num⟩ h M ω x =
      nativeUVC3SpatialBand L hL h M ω x := by
  rw [nativeUVC3TopSpatialBand_eq_add L hL _ h M hh]
  simp [nativeUVC3TopShellKernel, nativeUVC3TopShellActive, nativeUVC3TopCutoff_one]

/-- The upper band splits at a canonical intermediate cutoff on the same
Fourier carrier. No point of the upper cutoff is moved in this identity. -/
theorem nativeUVC3TopBandCovariance_add (L : ℝ) (hL : 0 < L) (t : NativeUVC3TopDilation)
    (h k : ℤ) (M : ℕ) :
    nativeUVC3BandCovariance L hL h k (M+1) + nativeUVC3TopBandCovariance L hL t k M =
      nativeUVC3TopBandCovariance L hL t h M := by
  classical
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.add_apply, nativeUVC3BandCovariance, nativeUVC3TopBandCovariance,
      Matrix.diagonal_apply_eq, ← mul_add, nativeUVC3BandMultiplier, nativeUVC3TopBandMultiplier,
      ← add_div]
    push_cast
    congr 2
    ring
  · simp [nativeUVC3BandCovariance, nativeUVC3TopBandCovariance, hij]

/-- The same finite formal shell identity for every real translation of the
upper cutoff, on its own common carrier. This keeps all labelled sources and
the scalar vacuum in the normalization. -/
theorem nativeUVC3TopFormalLog_shellStep {V : Type*} [Fintype V] {d : ℕ}
    (L : ℝ) (hL : 0 < L) (t : NativeUVC3TopDilation) (h k : ℤ) (M : ℕ)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL (M+1))) →ₗ[ℂ]
      GeneratorSpace d)
    (X : V → Algebra.even (Fintype.card (ReferenceDensityTorusFieldMode L hL (M+1)))) :
    let C := -nativeUVC3BandCovariance L hL h k (M+1)
    let D i := -nativeUVC3TopBandCovariance L hL t i M
    referenceUV_formalSourceShellStep (nativeUVIntegration C P).toAddMonoidHom
      (referenceUV_formalSourceLog
        (referenceUV_exponentialPartition (nativeUVIntegration (D k) LinearMap.id) X)) =
      referenceUV_formalSourceLog
        (referenceUV_exponentialPartition (nativeUVIntegration (D h) P) X) := by
  intro C D
  let G := nativeUVIntegration (D k) LinearMap.id
  let E := nativeUVIntegration C P
  let Z := referenceUV_exponentialPartition G X
  have hZ : Z.constantCoeff = 1 := nativeUVExponentialPartition_constantCoeff _ _ X
  have hC : D k + C = D h := by
    dsimp only [C, D]
    rw [← neg_add]
    exact congrArg Neg.neg ((add_comm _ _).trans (nativeUVC3TopBandCovariance_add L hL t h k M))
  have hE : E.comp G = nativeUVIntegration (D h) P := by
    rw [nativeUVIntegration_comp, hC]
  have hmap : referenceUV_multivariateSeriesMap E.toAddMonoidHom Z =
      referenceUV_exponentialPartition (E.comp G) X := by
    apply MvPowerSeries.ext
    intro a
    rfl
  change referenceUV_formalSourceShellStep E.toAddMonoidHom (referenceUV_formalSourceLog Z) = _
  rw [referenceUV_formalSourceShellStep, referenceUV_formalSourceExp_formalSourceLog hZ,
    hmap, hE]

end TiltedIsing.Impl.Reference
