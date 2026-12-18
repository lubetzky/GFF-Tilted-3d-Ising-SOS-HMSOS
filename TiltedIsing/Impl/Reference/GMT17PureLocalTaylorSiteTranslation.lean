-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSiteNaturality
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorAnchorAverage

/-! # Twisted grid translations of the Taylor-site logarithm

Translation acts on each jet generator by a permutation of its grid
index and a sign for the antiperiodic wrap. The signed map intertwines
the actual covariance and the external Fourier readout.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

variable (c0 : ℝ) {N : ℕ}

/-- Translate a jet site while keeping its chirality and derivative order. -/
def taylorJetShift (a : Fin N × Fin N) : Equiv.Perm (TaylorJetSite N) :=
  letI : NeZero N := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt a.1.isLt)⟩
  ((Equiv.addRight a).prodCongr (Equiv.refl ℤˣ)).prodCongr (Equiv.refl TaylorJetOrder)

/-- Translation of the numerical site labels. -/
noncomputable def taylorJetIndexShift (a : Fin N × Fin N) :
    Equiv.Perm (Fin (taylorJetDim N)) :=
  ((taylorJetEquiv N).symm.trans (taylorJetShift a)).trans (taylorJetEquiv N)

/-- Row map for a signed translation in either color. -/
noncomputable def taylorJetShiftRows (a : Fin N × Fin N)
    (i j : Fin (taylorJetDim N)) : ℂ :=
  if j = taylorJetIndexShift a i then wrapSign ((taylorJetEquiv N).symm i).1.1 a else 0

/-- The signed translation of the Taylor-site exterior algebra. -/
noncomputable def taylorJetTranslate (a : Fin N × Fin N) :
    Algebra (taylorJetDim N) →ₐ[ℂ] Algebra (taylorJetDim N) :=
  ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap (taylorJetShiftRows a)
    (taylorJetShiftRows a))

private theorem taylorJetShiftRows_pullback (a : Fin N × Fin N)
    (C : Matrix (Fin (taylorJetDim N)) (Fin (taylorJetDim N)) ℂ)
    (i j : Fin (taylorJetDim N)) :
    (∑ x, ∑ y, taylorJetShiftRows a i x * C x y * taylorJetShiftRows a j y) =
      wrapSign ((taylorJetEquiv N).symm i).1.1 a *
        C (taylorJetIndexShift a i) (taylorJetIndexShift a j) *
        wrapSign ((taylorJetEquiv N).symm j).1.1 a := by
  simp [taylorJetShiftRows, ite_mul, mul_ite]

/-- The sign from each shifted probe cancels the sign of its translated
generator. The remaining factor is the signed Fourier character. -/
theorem taylorJetProbe_shift (L : ℝ) (hN : 0 < N)
    (a : Fin N × Fin N) (plus : Bool) (i : Fin (taylorJetDim N)) (m : Fin (irDim c0 L)) :
    wrapSign ((taylorJetEquiv N).symm i).1.1 a *
        taylorJetProbe c0 L N plus (taylorJetIndexShift a i) m =
      signedSamplePhase N plus ((irEquiv c0 L).symm m).1.1 a *
        taylorJetProbe c0 L N plus i m := by
  let j := ((taylorJetEquiv N).symm i).1.1
  let n := ((irEquiv c0 L).symm m).1.1
  have hw : (wrapSign j a)⁻¹ = wrapSign j a :=
    inv_eq_of_mul_eq_one_right (wrapSign_mul_self j a)
  have hp : samplePhase N n (j+a) = samplePhase N n j * samplePhase N n a * wrapSign j a :=
    samplePhase_add hN n j a
  have hphase : ∀ p : Bool,
      wrapSign j a * signedSamplePhase N p n (j+a) =
        signedSamplePhase N p n a * signedSamplePhase N p n j := by
    intro p
    cases p <;> simp only [signedSamplePhase, Bool.false_eq_true, ite_false, ite_true, hp,
      mul_inv, hw]
    · linear_combination ((samplePhase N n j)⁻¹ * (samplePhase N n a)⁻¹) * wrapSign_mul_self j a
    · linear_combination (samplePhase N n j * samplePhase N n a) * wrapSign_mul_self j a
  have hweight (p : Bool) (v w : ℂ) :
      wrapSign j a * (v * signedSamplePhase N p n (j+a) * w) =
      signedSamplePhase N p n a * (v * signedSamplePhase N p n j * w) := by
    linear_combination (v * w) * hphase p
  have hshift : (taylorJetEquiv N).symm (taylorJetIndexShift a i) =
      ((j+a, ((taylorJetEquiv N).symm i).1.2), ((taylorJetEquiv N).symm i).2) := by
    simp only [taylorJetIndexShift, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  cases plus <;> simp only [taylorJetProbe, hshift, Equiv.symm_apply_apply,
    Bool.false_eq_true, ite_false, ite_true, probeBlack, probeWhite, probeCoeff] <;>
    split_ifs <;> try simp only [mul_zero, zero_mul]
  · exact hweight false _ _
  · exact hweight true _ _

/-- A diagonal momentum covariance pulls back to a translation-invariant
covariance for signed grid translations, at arbitrary derivative orders. -/
theorem taylorJetCov_shift (L : ℝ) (hN : 0 < N)
    (a : Fin N × Fin N) (g : Fin (irDim c0 L) → ℂ) :
    let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true) g
    (Matrix.of fun i j => ∑ x, ∑ y, taylorJetShiftRows a i x * C x y *
      taylorJetShiftRows a j y) = C := by
  dsimp only
  ext i j
  rw [Matrix.of_apply, taylorJetShiftRows_pullback]
  simp only [siteCov, Matrix.of_apply, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  let p := samplePhase N ((irEquiv c0 L).symm m).1.1 a
  have hp : p⁻¹ * p = 1 := inv_mul_cancel₀ (samplePhase_ne_zero N _ a)
  have hB := taylorJetProbe_shift c0 L hN a false i m
  have hW := taylorJetProbe_shift c0 L hN a true j m
  change _ = p⁻¹ * _ at hB
  change _ = p * _ at hW
  calc
    _ = (wrapSign ((taylorJetEquiv N).symm i).1.1 a *
        taylorJetProbe c0 L N false (taylorJetIndexShift a i) m) * g m *
        (wrapSign ((taylorJetEquiv N).symm j).1.1 a *
        taylorJetProbe c0 L N true (taylorJetIndexShift a j) m) := by ring
    _ = _ := by
      rw [hB, hW]
      linear_combination (taylorJetProbe c0 L N false i m * g m *
        taylorJetProbe c0 L N true j m) * hp

/-- Each signed connected Taylor-site coefficient is equivariant under
the simultaneous antiperiodic shift. -/
theorem taylorJetLogCoefficient_translate (L : ℝ) (hN : 0 < N) (a : Fin N × Fin N)
    (g : Fin (irDim c0 L) → ℂ) (Y : Algebra (taylorJetDim N)) (n : ℕ) :
    let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true) g
    siteLogCoefficient C (taylorJetTranslate a Y) n =
      taylorJetTranslate a (siteLogCoefficient C Y n) := by
  dsimp only [taylorJetTranslate]
  rw [siteLogCoefficient_map, taylorJetCov_shift c0 L hN a g]

/-- The whole connected Taylor-site log is equivariant whenever its
coordinates are absolutely summable. -/
theorem taylorJetLogSum_translate_of_summable (L : ℝ) (hN : 0 < N) (a : Fin N × Fin N)
    (g : Fin (irDim c0 L) → ℂ) (Y : Algebra (taylorJetDim N))
    (hsum : ∀ U, Summable fun n => ‖(monomialBasis (taylorJetDim N)).coord U
      (siteLogCoefficient (siteCov (taylorJetProbe c0 L N false)
        (taylorJetProbe c0 L N true) g) Y n)‖) :
    let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true) g
    siteLogSum C (taylorJetTranslate a Y) =
      taylorJetTranslate a (siteLogSum C Y) := by
  dsimp only [taylorJetTranslate]
  rw [siteLogSum_map_site_of_summable,
    taylorJetCov_shift c0 L hN a g]
  simpa only [taylorJetCov_shift c0 L hN a g] using hsum

end TiltedIsing.Impl.Reference.GMT20Parameters
