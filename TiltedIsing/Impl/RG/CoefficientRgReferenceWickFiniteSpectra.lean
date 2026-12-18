-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickBranchFactors
import TiltedIsing.Impl.RG.CoefficientRgReferenceSamplingMargin
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! # Joint offset and derivative-label sums in the routed integral -/

public section

open Classical MeasureTheory
open scoped BigOperators FourierTransform RealInnerProductSpace SchwartzMap

namespace TiltedIsing.Impl.RG

/-- The routed spectral product of the independent loop lines and
the periodic tree lines, each with its internal-offset character. -/
@[expose] noncomputable def DiracConnectedIncidence.routedLoopProduct
    {V : Type*} [Fintype V] {q : ℕ} (G : DiracConnectedIncidence V q)
    (a : V → ReferenceSamplingPlane) (b : Fin q → Fin 2 → ℤ)
    (f : Fin q → ReferenceSamplingPlane → ℂ)
    (k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane) : ℂ :=
  (∏ e : {e : Fin q // e ∉ Set.range G.parentLine},
    Complex.exp (referenceLatticeFourierPairing (k e) (b e.val)) * f e.val (k e)) *
    ∏ v : {v : V // v ≠ G.root},
      let e := G.parentLine v
      let p := G.routeMomenta a k e
      Complex.exp (referenceLatticeFourierPairing p (b e)) *
        referencePeriodizedTorus (fun x => f e (WithLp.toLp 2 x)) (fun i => (p i : UnitAddCircle))

/-- A finite set of derivative labels may select the entire collection
of shell spectra inside the internal-offset sum. A finite sum of
integrable majorants suffices for the interchange, so the derivative
labels can be assembled together with the positions into complete
incoming symbols (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem DiracConnectedIncidence.tsum_routedLoopProduct_eq_integral_tsum
    {V I J : Type*} [Fintype V] [Countable I] [Fintype J]
    {q : ℕ} (G : DiracConnectedIncidence V q)
    (a : V → ReferenceSamplingPlane) (b : I → Fin q → Fin 2 → ℤ)
    (f : J → Fin q → 𝓢(ReferenceSamplingPlane, ℂ))
    (hz : ∀ l e (x : Fin 2 → ℝ), (∃ i, 1 ≤ |x i|) → f l e (WithLp.toLp 2 x) = 0)
    (g : I → J) (W : I → ℂ) (hW : Summable (fun i => ‖W i‖)) :
    (∑' i, ∫ k, W i * G.routedLoopProduct a (b i) (fun e => f (g i) e) k) =
      ∫ k, ∑' i, W i * G.routedLoopProduct a (b i) (fun e => f (g i) e) k := by
  let L := {e : Fin q // e ∉ Set.range G.parentLine}
  let T := {v : V // v ≠ G.root}
  let F (i : I) (k : L → ReferenceSamplingPlane) :=
    W i * G.routedLoopProduct a (b i) (fun e => f (g i) e) k
  let M (l : J) := ∏ v : T, ∑' y, ‖𝓕 (f l (G.parentLine v)) (referenceLatticePoint y)‖
  let P (l : J) (k : L → ReferenceSamplingPlane) := ∏ e : L, ‖f l e.val (k e)‖
  let A (k : L → ReferenceSamplingPlane) := ∑ l, M l * P l k
  have hM (l : J) : 0 ≤ M l := Finset.prod_nonneg fun _ _ => tsum_nonneg fun _ => norm_nonneg _
  have hP (l : J) : Integrable (P l) := Integrable.fintype_prod (μ := fun _ => volume)
    (f := fun e : L => fun p => ‖f l e.val p‖) (fun e => (f l e.val).integrable.norm)
  have hA : Integrable A :=
    integrable_finsetSum Finset.univ fun l _ => (hP l).const_mul (M l)
  have hnorm (i : I) (k : L → ReferenceSamplingPlane) : ‖F i k‖ ≤ ‖W i‖ * A k := by
    calc
      _ ≤ (‖W i‖ * M (g i)) * P (g i) k := by
        simp only [F, DiracConnectedIncidence.routedLoopProduct, norm_mul, norm_prod,
          referenceLatticeFourierPairing_exp_norm, one_mul]
        rw [mul_right_comm ‖W i‖ (M (g i)), ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (s := (Finset.univ : Finset T))
          (fun _ _ => norm_nonneg _) (fun v _ => referenceSchwartz_periodized_norm_le
            (f (g i) (G.parentLine v)) (hz _ _) (G.routeMomenta a k (G.parentLine v))))
          (mul_nonneg (norm_nonneg (W i)) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun l => M l * P l k)
          (fun l _ => mul_nonneg (hM l) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
          (Finset.mem_univ (g i))) (norm_nonneg _)
  have hphase (x : Fin 2 → ℤ) :
      Continuous (fun p => Complex.exp (referenceLatticeFourierPairing p x)) := by
    change Continuous (fun p : ReferenceSamplingPlane =>
      Complex.exp (((-2 * Real.pi * ⟪p, referenceLatticePoint x⟫ : ℝ) : ℂ) * Complex.I))
    fun_prop
  have hroute (e : Fin q) : Continuous (fun k : L → ReferenceSamplingPlane => G.routeMomenta a k e) := by
    obtain ⟨v, rfl⟩ := G.treeLoopEquiv.surjective e
    cases v with
    | inl v =>
      simp only [G.treeLoopEquiv_inl, G.routeMomenta_parentLine]
      exact continuous_const.sub (continuous_finsetSum _ fun e _ =>
        (continuous_apply e).const_smul _)
    | inr e =>
      simpa only [G.treeLoopEquiv_inr, G.routeMomenta_loop] using
        (continuous_apply e : Continuous (fun k : L → ReferenceSamplingPlane => k e))
  have hspec (l : J) (e : Fin q) : Continuous (fun p : ReferenceSamplingPlane =>
      referencePeriodizedTorus (fun x => f l e (WithLp.toLp 2 x)) (fun i => (p i : UnitAddCircle))) :=
    (referencePeriodizedTorus_continuous (by fun_prop) (hz l e)).comp
      (continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp (PiLp.continuous_apply 2 _ i))
  have hF (i : I) : Integrable (F i) := by
    have hcont : Continuous (F i) := continuous_const.mul
      ((continuous_finsetProd _ fun e _ =>
        ((hphase (b i e.val)).comp (continuous_apply e)).mul
          ((f (g i) e.val).continuous.comp (continuous_apply e))).mul
        (continuous_finsetProd _ fun v _ =>
          ((hphase (b i (G.parentLine v))).comp (hroute (G.parentLine v))).mul
            ((hspec (g i) (G.parentLine v)).comp (hroute (G.parentLine v)))))
    exact (hA.const_mul _).mono' hcont.aestronglyMeasurable (ae_of_all _ (hnorm i))
  change (∑' i, ∫ k, F i k) = ∫ k, ∑' i, F i k
  apply integral_tsum_of_summable_integral_norm hF
  refine (hW.mul_right (∫ k, A k)).of_nonneg_of_le
    (fun i => integral_nonneg fun _ => norm_nonneg _) (fun i => ?_)
  rw [← integral_const_mul]
  exact integral_mono (hF i).norm (hA.const_mul _) (hnorm i)

/-- A finite reciprocal image sum can be moved outside the sum of
the inherited offsets and jets. The lattice phases have unit
modulus on every branch, and only finitely many spectral collections
occur at each assignment of loop momenta. -/
theorem DiracConnectedIncidence.tsum_routedLoopProduct_eq_imageSum
    {V I J : Type*} [Fintype V] [Fintype J] {q : ℕ}
    (G : DiracConnectedIncidence V q) (a : V → ReferenceSamplingPlane)
    (b : I → Fin q → Fin 2 → ℤ) (f : J → Fin q → ReferenceSamplingPlane → ℂ)
    (g : I → J) (W : I → ℂ) (hW : Summable (fun i => ‖W i‖))
    (k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane) :
    (∑' i, W i * G.routedLoopProduct a (b i) (f (g i)) k) =
      ∑ s : {v : V // v ≠ G.root} → ReferenceShift × ReferenceShift,
        ∑' i, W i * ∏ e, Complex.exp (referenceLatticeFourierPairing (G.imageRoute a k s e) (b i e)) *
          f (g i) e (G.imageRoute a k s e) := by
  let T := {v : V // v ≠ G.root} → ReferenceShift × ReferenceShift
  let F (s : T) (i : I) := W i * ∏ e,
    Complex.exp (referenceLatticeFourierPairing (G.imageRoute a k s e) (b i e)) *
      f (g i) e (G.imageRoute a k s e)
  have hF (s : T) : Summable (F s) := by
    let B (j : J) := ∏ e, ‖f j e (G.imageRoute a k s e)‖
    have hB (j : J) : 0 ≤ B j := Finset.prod_nonneg fun _ _ => norm_nonneg _
    apply Summable.of_norm
    apply (hW.mul_right (∑ j, B j)).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro i
    simp only [F, norm_mul, norm_prod, referenceLatticeFourierPairing_exp_norm, one_mul]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ (g i))) (norm_nonneg _)
  rw [← Summable.tsum_finsetSum (fun s _ => hF s)]
  apply tsum_congr
  intro i
  rw [DiracConnectedIncidence.routedLoopProduct, G.periodizedRoutedProduct_eq_sum, Finset.mul_sum]

/-- Sum the actual signed matching over the internal positions and all
their derivative labels in the same integral. Each spectral factor
uses the black and white jet of that term. The Wick permutation sign
is common to the whole sum (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem coefficientRgComplexReferenceMatching_tsum_jets_eq_integral
    {I : Type*} [Countable I]
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) (hz : ‖z j‖ < 1)
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (root : Fin r) (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2)
    (black white : I → Fin q → JetMultiIndex) (b c : I → Fin q → Fin 2 → ℤ)
    (a : Fin r → ReferenceSamplingPlane) (W : I → ℂ)
    (hW : Summable (fun i => ‖W i‖))
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤) :
    let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
    let D' := referenceLatticeOriented D
    let hdet := coefficientRgReferenceOrientedDet_pos D
    let line (i : I) e := coefficientRgComplexReferenceWickGraphLine D' hdet z (some (0 : Fin 1)) none j
      (referenceLatticeOrientedFlavor D (w e)) (black i (σ e)) (white i e) hz
    let f (i : I) e := (line i e).propagator.spectrum (D'.cutoffConvention hdet)
    let δ i e := b i (σ e) - c i e
    (∑' i, ∑' x : {x : Fin r → (Fin 2 → ℤ) // x root = 0},
      let ξ : Fin (q + q) → JetLeg × (ℤ × ℤ) :=
        Fin.append
          (fun e => ((jetBlackLabel (w (σ.symm e)), black i e),
            (x.val (A.blackVertex e) 0 + b i e 0, x.val (A.blackVertex e) 1 + b i e 1)))
          (fun e => ((jetWhiteLabel (w e), white i e),
            (x.val (A.whiteVertex e) 0 + c i e 0, x.val (A.whiteVertex e) 1 + c i e 1)))
      Complex.exp (∑ u, referenceLatticeFourierPairing (a u) (x.val u)) *
        (W i * gaussianMomentCoefficient (jetKernelOneStepCovariance
          (sourceRGShellPairing D (criticalComplexShells D z true j)).value ξ) σ)) =
      (Equiv.Perm.sign σ : ℤ) *
        ∫ k, ∑' i, W i * G.routedLoopProduct a (δ i) (fun e => f i e) k := by
  intro G D' hdet line f δ
  let C := D'.cutoffConvention hdet
  let J := (Fin q → JetMultiIndex) × (Fin q → JetMultiIndex)
  let jet (i : I) : J := (black i, white i)
  let row (m : J) e := coefficientRgComplexReferenceWickGraphLine D' hdet z (some (0 : Fin 1)) none j
    (referenceLatticeOrientedFlavor D (w e)) (m.1 (σ e)) (m.2 e) hz
  let spectrum (m : J) e := (row m e).propagator.spectrum C
  have hcut := (referenceAdapted_noAliasCondition C
    (coefficientRgReferenceSamplingMargin_of_adaptedCutoff D' hdet)).2
  have hR : referencePhysicalSupportRadius C / (2 * Real.pi) < 1 := by
    apply (div_lt_one (by positivity)).mpr
    linarith [Real.pi_pos]
  have hsupport (m : J) (e : Fin q) (x : Fin 2 → ℝ) (hx : ∃ u, 1 ≤ |x u|) :
      spectrum m e (WithLp.toLp 2 x) = 0 := by
    obtain ⟨u, hu⟩ := hx
    by_contra hn
    have hb : ‖(WithLp.toLp 2 x : ReferenceSamplingPlane)‖ ≤
        referencePhysicalSupportRadius C / (2 * Real.pi) := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using (row m e).propagator.spectrum_support C hn
    exact (not_lt_of_ge ((hu.trans (PiLp.norm_apply_le (WithLp.toLp 2 x) u)).trans hb)) hR
  let sign : ℂ := (Equiv.Perm.sign σ : ℤ)
  conv_lhs =>
    enter [1, i]
    rw [coefficientRgComplexReferenceMatching_tsum_eq_loopIntegral D z j hz A root σ w
      (black i) (white i) (b i) (c i) a (W i) hc]
    rw [mul_comm (W i) sign, mul_assoc, ← integral_const_mul]
  rw [tsum_mul_left]
  have h := G.tsum_routedLoopProduct_eq_integral_tsum a δ spectrum hsupport jet W hW
  simp only [DiracConnectedIncidence.routedLoopProduct] at h ⊢
  convert congrArg (sign * ·) h using 1 <;> congr!

end TiltedIsing.Impl.RG
