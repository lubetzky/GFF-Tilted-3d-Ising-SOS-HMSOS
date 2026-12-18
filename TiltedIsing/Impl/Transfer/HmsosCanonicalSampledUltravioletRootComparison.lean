-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletSourceRoot
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRootComparison
import TiltedIsing.Impl.RG.TorusFirstTreesBulkTails
import Mathlib.Tactic

/-! # Source weights in the rooted moving ultraviolet comparison -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical ENNReal

/-- Absorb the choices of marked occurrence and source label, together with
the two centered evaluations, in a positive size reserve. Each labelled
input, including a free edge, has a nonempty support (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVSourceIncidence_le_sizeReserve
    {P X : Type*} {r : ℕ} (support : P → Finset X) (activity : P → ℝ≥0∞)
    (edge : X → X → ℝ≥0∞) (p : Fin (r + 1) → P)
    (hne : ∀ v, (support (p v)).Nonempty) (E : Finset CoefficientRgEdge)
    {η : ℝ} (hη : 0 < η) :
    ENNReal.ofReal (((r + 1 : ℕ) : ℝ) * E.card + 2) *
        firstTreePatternTupleWeight support activity edge p ≤
      ENNReal.ofReal ((E.card : ℝ) / η + 2) *
        firstTreePatternTupleWeight support
          (fun P => ENNReal.ofReal (Real.exp (η * (support P).card)) * activity P) edge p := by
  let n := ∑ v, ((support (p v)).card : ℝ)
  have hn : ((r + 1 : ℕ) : ℝ) ≤ n := calc
    _ = ∑ _v : Fin (r + 1), (1 : ℝ) := by simp
    _ ≤ n := Finset.sum_le_sum fun v _ => by exact_mod_cast (hne v).card_pos
  have hn₀ : 0 ≤ n := (Nat.cast_nonneg _).trans hn
  have hexp : η * n ≤ Real.exp (η * n) :=
    le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)
  have hlin : n ≤ Real.exp (η * n) / η := (le_div_iff₀ hη).mpr (by rwa [mul_comm])
  have hconst : 1 ≤ Real.exp (η * n) := Real.one_le_exp (mul_nonneg hη.le hn₀)
  have hfactor : ((r + 1 : ℕ) : ℝ) * E.card + 2 ≤
      ((E.card : ℝ) / η + 2) * Real.exp (η * n) := calc
    _ ≤ (Real.exp (η * n) / η) * E.card + 2 * Real.exp (η * n) :=
      add_le_add (mul_le_mul_of_nonneg_right (hn.trans hlin) (Nat.cast_nonneg _)) (by linarith)
    _ = _ := by ring
  rw [torusFirstTrees_tupleSize_reweight, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hfactor) bot_le

/-- Sum the incidence factor over the labelled, marked tuples using the
same reserved rooted series and the same source leg (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVSourceIncidence_rootedSeries_le
    {P X : Type*} (support : P → Finset X) (hne : ∀ p, (support p).Nonempty)
    (activity : P → ℝ≥0∞) (edge : X → X → ℝ≥0∞)
    (hsymm : ∀ x y, edge x y = edge y x) (leg : X → ℝ≥0∞)
    (E : Finset CoefficientRgEdge) {η : ℝ} (hη : 0 < η) (δ : ℝ≥0∞) :
    let reserved p := ENNReal.ofReal (Real.exp (η * (support p).card)) * activity p
    (∀ x, firstTreePatternSeries support reserved edge x ≤ δ) →
    (∑' r : ℕ, (∑' p : Fin (r + 1) → P,
      (ENNReal.ofReal (((r + 1 : ℕ) : ℝ) * E.card + 2) *
        firstTreePatternTupleWeight support activity edge p) * ∑ i, ∑ x ∈ support (p i), leg x) /
        ((r + 1).factorial : ℝ≥0∞)) ≤
      ENNReal.ofReal ((E.card : ℝ) / η + 2) * (δ * ∑' x, leg x) := by
  intro reserved hroot
  let C := ENNReal.ofReal ((E.card : ℝ) / η + 2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (firstTreePatternMarkedSeries_bound support reserved edge hsymm leg δ hroot) bot_le)
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun r => ?_
  simp only [div_eq_mul_inv, ← mul_assoc, ← ENNReal.tsum_mul_left]
  refine mul_le_mul_of_nonneg_right (ENNReal.tsum_le_tsum fun p => ?_) bot_le
  exact mul_le_mul_of_nonneg_right
    (hmsosSampledUVSourceIncidence_le_sizeReserve support activity edge p (fun v => hne (p v)) E hη)
    bot_le

/-- Compare the signed regular row after inserting the centered source
products. The unweighted covariance defect is taken with the marked
occurrence pinned. The full planar row sums all common periods using
the source factor at each lift. The free-edge factor is `exp A - 1`.
The two error terms are the signed covariance defect and the cost of
evaluating the sources at their physical planar edges
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVSignedRegularHistory_le_of_pinnedCovariance
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ F.tori) {r : ℕ}
    (S : Finset (ForestPair (Fin (r + 1)))) (hS : S ∈ wickSpanningTrees)
    (src dst : Fin S.toList.length → Fin (r + 1))
    (hends : ∀ l, s(src l, dst l) = s((S.toList.get l).1.1, (S.toList.get l).1.2))
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (hE : finsetDiam torusFirstStepHexNorm ((hmsosSampledUVSourceSupport E).image Prod.fst) ≤
      (T.scale : ℝ) / (12 * F.shapeConstant))
    {I : Type*} (p : I → Fin (r + 1) → TorusFirstTreesPlanarInput)
    (hp : ∀ i v, (p i v).support.Nonempty)
    (hi : ∀ i v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((p i v).support : Set HexVertex))
    (root : Fin (r + 1)) (f : E) (hf : ∀ i, torusFirstStepSourceEdge f.val ∈ (p i root).edges)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hA : ‖A‖ ≤ ρ) (c : ℝ) (hc : 0 ≤ c)
    (p₀ : Fin (r + 1) → TorusFirstTreesPlanarInput)
    (hi₀ : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((p₀ v).support : Set HexVertex))
    (hproj : ∀ i v, (p i v).project T (hi i v) = (p₀ v).project T (hi₀ v))
    (K : ℂ) (k : I → ℂ) (hk : Summable (fun i => ‖k i‖)) :
    let site i v := (p i v).support.image Prod.fst
    let line i l := finsetPairDist torusFirstStepHexNorm (site i (src l)) (site i (dst l)) 0
    let diam i v := finsetDiam torusFirstStepHexNorm (site i v)
    let cost i := (∏ l, Real.exp (c * Real.sqrt (line i l))) *
      ∏ v, Real.exp (c * Real.sqrt (diam i v))
    let M := hmsosSampledUVProjectedSourceMajorant T E ρ p₀ hi₀
    let mass i := cost i * (M * ‖k i‖)
    Summable mass →
    let q v := (p₀ v).project T (hi₀ v)
    let torus (B : CoefficientRgFiniteSource E) := ∏ v, (q v).elim
      (fun Q => rgTorusPatternSourceMultiplier Q (torusFirstStepProjectSources T E B))
      (fun e => Complex.exp (torusFirstStepProjectSources T E B e) - 1)
    let Eₚ := E.map torusFirstTreesPlanarSourceEquiv.symm.toEmbedding
    let shifted i (z : rgPeriodLattice T.basis) (B : CoefficientRgFiniteSource E) := ∏ v,
      (hmsosSampledUVTranslateInput z.val (p i v)).sourceFactor Eₚ (B ∘ (Finset.equivMap _ E).symm)
    let planar i := (∑' z, (shifted i z A - shifted i z 0)) * k i
    let rate := Real.exp (c * Real.sqrt ((T.scale : ℝ) / (24 * F.shapeConstant)))
    Summable (fun i => ‖planar i‖) ∧
      rate * ‖(torus A - torus 0) * K - ∑' i, planar i‖ ≤
        M * (rate * ‖K - ∑' i, k i‖) +
          (((r + 1 : ℕ) : ℝ) * E.card + 2) * ∑' i, mass i := by
  intro site line diam cost M mass hm q torus Eₚ shifted planar rate
  let Δ := torus A - torus 0
  let inc := (((r + 1 : ℕ) : ℝ) * E.card + 2)
  let error i := Δ * k i - planar i
  have hrate : 0 < rate := Real.exp_pos _
  have hΔ : ‖Δ‖ ≤ M :=
    (hmsosSampledUVSourceIncrements_le_projectedMajorant T E ρ hρ A hA p₀ hi₀).1
  have hrow (i : I) : rate * ‖error i‖ ≤ inc * mass i := by
    have h := (hmsosSampledUVSourceIncrement_period_tsum_le F T hT S hS src dst hends E A hE
      (p i) (hp i) (hi i) root f (hf i) ρ hρ hA c hc).2
    dsimp only at h
    simp only [hmsosSampledUVProjectedSourceMajorant, hproj] at h
    have h' : rate * ‖Δ - ∑' z, (shifted i z A - shifted i z 0)‖ ≤ inc * (cost i * M) := by
      simpa only [rate, Δ, torus, q, Eₚ, shifted, inc, cost, line, diam, site,
        hmsosSampledUVProjectedSourceMajorant, hproj, M] using h
    dsimp only [error, planar, mass]
    rw [← sub_mul, norm_mul, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h' (norm_nonneg _)).trans_eq (by ring)
  have he : Summable (fun i => ‖error i‖) := by
    refine ((hm.mul_left inc).mul_left rate⁻¹).of_nonneg_of_le (fun _ => norm_nonneg _) fun i => ?_
    change ‖error i‖ ≤ rate⁻¹ * (inc * mass i)
    rw [← div_eq_inv_mul, le_div_iff₀ hrate, mul_comm ‖error i‖ rate]
    exact hrow i
  have ht : Summable (fun i => ‖Δ * k i‖) := by simpa only [norm_mul] using hk.mul_left ‖Δ‖
  have hp' : Summable (fun i => ‖planar i‖) := by
    refine (ht.add he).of_nonneg_of_le (fun _ => norm_nonneg _) fun i => ?_
    simpa only [error, sub_sub_cancel] using norm_sub_le (Δ * k i) (error i)
  refine ⟨hp', ?_⟩
  have herr : rate * ‖∑' i, error i‖ ≤ inc * ∑' i, mass i := calc
    _ ≤ rate * ∑' i, ‖error i‖ := mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm he) hrate.le
    _ = ∑' i, rate * ‖error i‖ := tsum_mul_left.symm
    _ ≤ ∑' i, inc * mass i := (he.mul_left rate).tsum_le_tsum hrow (hm.mul_left inc)
    _ = _ := tsum_mul_left
  have hsplit : Δ * K - (∑' i, planar i) = Δ * (K - ∑' i, k i) + ∑' i, error i := by
    rw [show (∑' i, error i) = (∑' i, Δ * k i) - ∑' i, planar i from ht.of_norm.tsum_sub hp'.of_norm,
      tsum_mul_left]
    ring
  change rate * ‖Δ * K - ∑' i, planar i‖ ≤ _
  rw [hsplit]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hrate.le).trans ?_
  rw [mul_add, norm_mul, mul_left_comm rate]
  exact add_le_add (mul_le_mul_of_nonneg_right hΔ (mul_nonneg hrate.le (norm_nonneg _))) herr

end TiltedIsing.Impl.Transfer

end
