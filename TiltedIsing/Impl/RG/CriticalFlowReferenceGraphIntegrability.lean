-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowReferenceGraphSampling
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-! # Connected reference graphs are integrable in every mixed measure -/

public section
open MeasureTheory
open scoped FourierTransform SchwartzMap
namespace TiltedIsing.Impl.RG

private noncomputable def referenceGraphDecay (x : ReferenceSamplingPlane) : ℝ :=
  ((1 + ‖x‖) ^ 4)⁻¹

private theorem referenceGraphDecay_integrable : Integrable referenceGraphDecay volume := by
  have h := integrable_one_add_norm (μ := (volume : Measure ReferenceSamplingPlane))
    (r := 4) (by rw [finrank_euclideanSpace_fin]; norm_num)
  have he (x : ReferenceSamplingPlane) : (1 + ‖x‖) ^ (-(4 : ℝ)) = referenceGraphDecay x := by
    rw [referenceGraphDecay, Real.rpow_neg (by positivity),
      show (4 : ℝ) = ((4 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
  simp only [he] at h
  exact h

private theorem referenceGraphDecay_integrable_lattice :
    Integrable referenceGraphDecay referenceSamplingCounting := by
  let g (z : ℤ) := ((1 + |(z : ℝ)|) ^ 2)⁻¹
  have hg : Summable g := by
    have hn := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ)))
    apply summable_int_iff_summable_nat_and_neg.mpr
    constructor <;> simpa [g, one_div, add_comm] using hn
  have hprod : Summable (fun z : Fin 2 → ℤ => g (z 0) * g (z 1)) :=
    (finTwoArrowEquiv ℤ).summable_iff.mpr
      (hg.mul_of_nonneg hg (fun _ => by dsimp [g]; positivity) (fun _ => by dsimp [g]; positivity))
  unfold referenceSamplingCounting
  have hgcont : Continuous referenceGraphDecay :=
    ((continuous_const.add continuous_norm).pow 4).inv₀
      (fun x => pow_ne_zero 4 (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg x))))
  apply (integrable_map_measure hgcont.aestronglyMeasurable
    (measurable_of_countable referenceLatticePoint).aemeasurable).mpr
  apply integrable_count_iff.mpr
  refine hprod.of_nonneg_of_le (fun _ => norm_nonneg _) fun z => ?_
  have h0 : |(z 0 : ℝ)| ≤ ‖referenceLatticePoint z‖ := by
    simpa [referenceLatticePoint] using PiLp.norm_apply_le (referenceLatticePoint z) 0
  have h1 : |(z 1 : ℝ)| ≤ ‖referenceLatticePoint z‖ := by
    simpa [referenceLatticePoint] using PiLp.norm_apply_le (referenceLatticePoint z) 1
  simp only [Function.comp_apply, referenceGraphDecay, g, ← mul_inv]
  rw [Real.norm_of_nonneg (by positivity)]
  apply inv_anti₀ (by positivity)
  calc
    _ ≤ (1 + ‖referenceLatticePoint z‖) ^ 2 * (1 + ‖referenceLatticePoint z‖) ^ 2 := by
      gcongr
    _ = _ := by ring

/-- Reachability from the fixed root in the undirected contraction
graph. Edge orientations still determine the fermionic propagators. -/
@[expose] def ReferenceSamplingGraphLine.RootedConnected
    {C : AdaptedCutoffConvention} {n : ℕ} {E : Type*}
    (line : E → ReferenceSamplingGraphLine C n) : Prop :=
  ∀ i : Fin n, Relation.ReflTransGen
    (fun a b => ∃ e, ((line e).tail = a ∧ (line e).head = b) ∨
      ((line e).tail = b ∧ (line e).head = a)) none (some i)

private theorem referenceGraph_path_bound {C : AdaptedCutoffConvention} {n : ℕ}
    {E : Type*} [Fintype E] (line : E → ReferenceSamplingGraphLine C n)
    (hc : ReferenceSamplingGraphLine.RootedConnected line) :
    let edge (x : Fin n → ReferenceSamplingPlane) e :=
      referenceSamplingGraphPosition x (line e).tail - referenceSamplingGraphPosition x (line e).head
    ∃ L : ℕ, ∀ x i, 1 + ‖x i‖ ≤ (∏ e, (1 + ‖edge x e‖)) ^ L := by
  classical
  intro edge
  let P (x : Fin n → ReferenceSamplingPlane) := ∏ e, (1 + ‖edge x e‖)
  have hP (x : Fin n → ReferenceSamplingPlane) : 1 ≤ P x :=
    Finset.one_le_prod₀ (fun e _ => le_add_of_nonneg_right (norm_nonneg (edge x e)))
  have hpath (i : Option (Fin n))
      (h : Relation.ReflTransGen (fun a b => ∃ e, ((line e).tail = a ∧ (line e).head = b) ∨
        ((line e).tail = b ∧ (line e).head = a)) none i) :
      ∃ k : ℕ, ∀ x, 1 + ‖referenceSamplingGraphPosition x i‖ ≤ P x ^ k := by
    induction h with
    | refl => exact ⟨0, by intro x; simp [referenceSamplingGraphPosition]⟩
    | @tail a b _ hab ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨e, he⟩ := hab
      refine ⟨k + 1, fun x => ?_⟩
      let v := referenceSamplingGraphPosition x a
      let w := referenceSamplingGraphPosition x b
      have hdis : ‖w - v‖ = ‖edge x e‖ := by
        rcases he with ⟨ht, hh⟩ | ⟨ht, hh⟩
        · simp only [edge, v, w, ht, hh, norm_sub_rev]
        · simp only [edge, v, w, ht, hh]
      have hw : ‖w‖ ≤ ‖v‖ + ‖edge x e‖ := by
        rw [← hdis]
        calc
          _ = ‖v + (w - v)‖ := by abel_nf
          _ ≤ _ := norm_add_le _ _
      have heP : 1 + ‖edge x e‖ ≤ P x :=
        calc
          _ = ∏ i ∈ ({e} : Finset E), (1 + ‖edge x i‖) := (Finset.prod_singleton _ _).symm
          _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
            (fun _ _ => by positivity) (fun j _ _ => le_add_of_nonneg_right (norm_nonneg (edge x j)))
      rw [pow_succ]
      change 1 + ‖w‖ ≤ _
      calc
        _ ≤ (1 + ‖v‖) * (1 + ‖edge x e‖) := by
          nlinarith [mul_nonneg (norm_nonneg v) (norm_nonneg (edge x e))]
        _ ≤ _ := mul_le_mul (hk x) heP (by positivity) (by positivity)
  choose k hk using fun i => hpath (some i) (hc i)
  refine ⟨∑ i, k i, fun x i => (hk i x).trans ?_⟩
  exact pow_le_pow_right₀ (hP x) (Finset.single_le_sum (fun j _ => Nat.zero_le (k j))
    (Finset.mem_univ i))

/-- Connectedness controls all relative positions by covariances on
edges of the graph. Arbitrarily high Schwartz decay then dominates
any specified polynomial Taylor weight, uniformly over the choice
of lattice or Lebesgue measure at each integrated vertex. -/
theorem referenceSampling_graph_integrable_mixed_of_connected
    {C : AdaptedCutoffConvention} {n : ℕ} {E : Type*} [Fintype E]
    (line : E → ReferenceSamplingGraphLine C n)
    (hc : ReferenceSamplingGraphLine.RootedConnected line)
    (weight : (Fin n → ReferenceSamplingPlane) → ℂ) (hweight : Measurable weight)
    (r : Fin n → ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hpoly : ∀ x, ‖weight x‖ ≤ B * ∏ i, (1 + ‖x i‖) ^ (r i))
    (S : Finset (Fin n)) :
    Integrable (fun x => weight x * ∏ e, (line e).amplitude x)
      (Measure.pi (fun i => if i ∈ S then referenceSamplingCounting else volume)) := by
  classical
  let edge (x : Fin n → ReferenceSamplingPlane) e :=
    referenceSamplingGraphPosition x (line e).tail - referenceSamplingGraphPosition x (line e).head
  obtain ⟨L, hL⟩ := referenceGraph_path_bound line hc
  let P (x : Fin n → ReferenceSamplingPlane) := ∏ e, (1 + ‖edge x e‖)
  let m := L * ∑ i, (r i + 4)
  let G (e : E) := 𝓕 ((line e).propagator.spectrum C)
  let A e : ℝ := 2 ^ m * (Finset.Iic (m, 0)).sup
    (fun b => SchwartzMap.seminorm ℝ b.1 b.2) (G e)
  have hA (e : E) (x : ReferenceSamplingPlane) :
      (1 + ‖x‖) ^ m * ‖G e x‖ ≤ A e := by
    simpa only [A, norm_iteratedFDeriv_zero] using
      (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
        (m := (m, 0)) (k := m) (n := 0) le_rfl le_rfl (G e) x)
  let K := B * ∏ e, A e
  let F (x : Fin n → ReferenceSamplingPlane) := weight x * ∏ e, (line e).amplitude x
  have hdom (x : Fin n → ReferenceSamplingPlane) :
      ‖F x‖ ≤ K * ∏ i, referenceGraphDecay (x i) := by
    let D := ∏ i, (1 + ‖x i‖) ^ 4
    have hD : 0 < D := Finset.prod_pos (fun _ _ => by positivity)
    have hpow : (∏ i, (1 + ‖x i‖) ^ (r i + 4)) ≤ P x ^ m := by
      calc
        _ ≤ ∏ i, (P x ^ L) ^ (r i + 4) := by
          exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
            (fun i _ => pow_le_pow_left₀ (by positivity) (hL x i) _)
        _ = _ := by rw [Finset.prod_pow_eq_pow_sum, ← pow_mul]
    have hG : P x ^ m * ∏ e, ‖G e (edge x e)‖ ≤ ∏ e, A e := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun e _ => hA e _)
    have hfull : ‖F x‖ * D ≤ K := by
      rw [show ‖F x‖ = ‖weight x‖ * ∏ e, ‖G e (edge x e)‖ by simp [F, norm_prod,
        G, edge, ReferenceSamplingGraphLine.amplitude]]
      calc
        _ ≤ (B * ∏ i, (1 + ‖x i‖) ^ r i) * (∏ e, ‖G e (edge x e)‖) * D :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hpoly x) (by positivity)) hD.le
        _ = B * ((∏ i, (1 + ‖x i‖) ^ (r i + 4)) * ∏ e, ‖G e (edge x e)‖) := by
          simp only [D, pow_add, Finset.prod_mul_distrib]
          ring
        _ ≤ K := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hpow (by positivity)).trans hG) hB
    change ‖F x‖ ≤ K * ∏ i, ((1 + ‖x i‖) ^ 4)⁻¹
    rw [Finset.prod_inv_distrib, ← div_eq_mul_inv]
    exact (le_div_iff₀ hD).mpr hfull
  let μ (i : Fin n) := if i ∈ S then referenceSamplingCounting else volume
  let (i : Fin n) : SigmaFinite (μ i) := by
    by_cases hi : i ∈ S <;> simp only [μ, hi, ite_true, ite_false] <;> infer_instance
  have hdecay (i : Fin n) : Integrable referenceGraphDecay (μ i) := by
    by_cases hi : i ∈ S
    · simpa only [μ, hi, ite_true] using referenceGraphDecay_integrable_lattice
    · simpa only [μ, hi, ite_false] using referenceGraphDecay_integrable
  have hF : Measurable F := by
    apply hweight.mul
    apply Finset.measurable_prod
    intro e _
    have hpos (i : Option (Fin n)) : Continuous (fun (x : Fin n → ReferenceSamplingPlane) =>
        referenceSamplingGraphPosition x i) := by
      cases i with
      | none => exact continuous_const
      | some i => exact continuous_apply i
    exact ((G e).continuous.comp ((hpos (line e).tail).sub (hpos (line e).head))).measurable
  refine ((Integrable.fintype_prod hdecay).const_mul K).mono' hF.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall hdom

end TiltedIsing.Impl.RG
