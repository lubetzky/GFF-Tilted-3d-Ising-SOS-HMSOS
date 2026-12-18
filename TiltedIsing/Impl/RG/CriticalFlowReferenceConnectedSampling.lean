-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowReferenceGraphIntegrability
import Mathlib.Tactic

/-! # All finite Taylor weights on a connected reference graph -/

public section
open MeasureTheory
namespace TiltedIsing.Impl.RG

private noncomputable def referenceVertexJetBound (vs : List ReferenceSamplingPlane) : ℝ :=
  (vs.map fun v => (2 * Real.pi) * ‖v‖).prod

private theorem referenceVertexJetBound_nonneg (vs : List ReferenceSamplingPlane) :
    0 ≤ referenceVertexJetBound vs := by
  induction vs with
  | nil => simp [referenceVertexJetBound]
  | cons v vs ih =>
    simpa only [referenceVertexJetBound, List.map_cons, List.prod_cons] using
      mul_nonneg (by positivity : 0 ≤ (2 * Real.pi) * ‖v‖) ih

private theorem referenceVertexJetWeight_continuous (vs : List ReferenceSamplingPlane) :
    Continuous (referenceVertexJetWeight vs) := by
  induction vs with
  | nil =>
    change Continuous (fun _ : ReferenceSamplingPlane => (1 : ℂ))
    exact continuous_const
  | cons v vs ih =>
    have hv : Continuous (fun x : ReferenceSamplingPlane =>
        (inner ℝ x v : ℂ)) :=
      Complex.continuous_ofReal.comp ((innerSL ℝ).flip v).continuous
    change Continuous (fun x : ReferenceSamplingPlane =>
      2 * (Real.pi : ℂ) * Complex.I * (inner ℝ x v : ℂ) * referenceVertexJetWeight vs x)
    exact (hv.const_mul (2 * (Real.pi : ℂ) * Complex.I)).mul ih

private theorem referenceVertexJetWeight_norm_le (vs : List ReferenceSamplingPlane)
    (x : ReferenceSamplingPlane) :
    ‖referenceVertexJetWeight vs x‖ ≤ referenceVertexJetBound vs * (1 + ‖x‖) ^ vs.length := by
  induction vs with
  | nil => simp [referenceVertexJetWeight, referenceVertexJetBound]
  | cons v vs ih =>
    have hline : ‖2 * (Real.pi : ℂ) * Complex.I * (inner ℝ x v : ℂ)‖ ≤
        (2 * Real.pi * ‖v‖) * (1 + ‖x‖) := by
      have hI : ‖(2 : ℂ)‖ = 2 := by norm_num
      simp only [norm_mul, hI, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      calc
        _ ≤ 2 * Real.pi * (‖x‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x v) (by positivity)
        _ ≤ _ := by
          nlinarith [mul_nonneg Real.pi_pos.le (norm_nonneg v)]
    change ‖(2 * (Real.pi : ℂ) * Complex.I * (inner ℝ x v : ℂ)) * referenceVertexJetWeight vs x‖ ≤
      ((2 * Real.pi * ‖v‖) * referenceVertexJetBound vs) * (1 + ‖x‖) ^ (vs.length + 1)
    rw [norm_mul, pow_succ]
    calc
      _ ≤ ((2 * Real.pi * ‖v‖) * (1 + ‖x‖)) *
        (referenceVertexJetBound vs * (1 + ‖x‖) ^ vs.length) :=
          mul_le_mul hline ih (norm_nonneg _) (by positivity)
      _ = _ := by ring

private theorem referenceGraph_has_incident_of_connected
    {C : AdaptedCutoffConvention} {n : ℕ} {E : Type*}
    (line : E → ReferenceSamplingGraphLine C n)
    (hc : ReferenceSamplingGraphLine.RootedConnected line) (i : Fin n) :
    ∃ e, (line e).Incident i := by
  by_contra! hn
  have havoid (v : Option (Fin n))
      (h : Relation.ReflTransGen (fun a b => ∃ e, ((line e).tail = a ∧ (line e).head = b) ∨
        ((line e).tail = b ∧ (line e).head = a)) none v) : v ≠ some i := by
    induction h with
    | refl => simp
    | @tail a b _ hab ih =>
      intro hb
      obtain ⟨e, he⟩ := hab
      rcases he with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · exact hn e (Or.inr ⟨hh.trans hb, by rw [ht]; exact ih⟩)
      · exact hn e (Or.inl ⟨ht.trans hb, by rw [hh]; exact ih⟩)
  exact havoid _ (hc i) rfl

/-- At positive infrared cutoff, a connected reference graph and
every finite external Taylor derivative have the same lattice and
continuum values. The only per-vertex bound is the valence bound
needed for the no-alias estimate. -/
theorem referenceSampling_connectedGraphTaylor_eq_integral
    (C : AdaptedCutoffConvention) {n : ℕ} {E : Type*} [Fintype E]
    (line : E → ReferenceSamplingGraphLine C (n + 1)) (weight : ℂ)
    (jets : Fin (n + 1) → List ReferenceSamplingPlane)
    (hsmall : 8 * C.s0.val * ‖(referenceEuclideanA C).symm.toContinuousLinearMap‖ < 2 * Real.pi)
    (hc : ReferenceSamplingGraphLine.RootedConnected line) :
    let F := fun x => (weight * ∏ e, (line e).amplitude x) *
      ∏ i, referenceVertexJetWeight (jets i) (x i)
    (∀ i : Fin (n + 1), ∃ S : Finset E, (∀ e, e ∈ S ↔ (line e).Incident i) ∧ S.card ≤ 4) →
    (∫ x, F x ∂Measure.pi (fun _ => referenceSamplingCounting)) = ∫ x, F x := by
  intro F hcard
  apply referenceSampling_graphProductTaylor_eq_integral C line weight jets hsmall
  · intro i
    obtain ⟨S, hS, hd⟩ := hcard i
    obtain ⟨e, he⟩ := referenceGraph_has_incident_of_connected line hc i
    exact ⟨S, hS, ⟨e, (hS e).mpr he⟩, hd⟩
  · intro S
    let W (x : Fin (n + 1) → ReferenceSamplingPlane) :=
      weight * ∏ i, referenceVertexJetWeight (jets i) (x i)
    let B := ‖weight‖ * ∏ i, referenceVertexJetBound (jets i)
    have hB : 0 ≤ B := mul_nonneg (norm_nonneg _) (Finset.prod_nonneg
      (fun i _ => referenceVertexJetBound_nonneg (jets i)))
    have hW : Measurable W := (continuous_const.mul (continuous_finsetProd _ (fun i _ =>
      (referenceVertexJetWeight_continuous (jets i)).comp (continuous_apply i)))).measurable
    have hpoly (x : Fin (n + 1) → ReferenceSamplingPlane) :
        ‖W x‖ ≤ B * ∏ i, (1 + ‖x i‖) ^ (jets i).length := by
      simp only [W, B, norm_mul, norm_prod, mul_assoc, ← Finset.prod_mul_distrib]
      exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun i _ => referenceVertexJetWeight_norm_le (jets i) (x i))) (norm_nonneg _)
    have h := referenceSampling_graph_integrable_mixed_of_connected line hc W hW
      (fun i => (jets i).length) B hB hpoly S
    convert h using 1
    funext x
    dsimp only [F, W]
    ac_rfl

/-- Fixed-order replacement written directly as a sum of actual
lattice Wick pairings. Connectedness supplies all of the mixed
integrability conditions of the coordinate-by-coordinate replacement. -/
theorem criticalReferenceWickGraph_tsum_eq_continuum_of_connected
    (D : AdaptedInfraredCutoffData)
    (hdet : 0 < (D.A (1, 0)).1 * (D.A (0, 1)).2 -
      (D.A (0, 1)).1 * (D.A (1, 0)).2)
    (z : ℕ → ℝ) (hz₀ : z 0 = 0) (hz : ∀ k, |z k| < 1)
    {n : ℕ} {E : Type*} [Fintype E] (tail head : E → Option (Fin (n + 1)))
    (shell : E → ℕ) (w : E → Fin 2) (black white : E → JetMultiIndex) (a : ℂ)
    (hsmall : 8 * D.shell.dStar.val *
      ‖(referenceEuclideanA (D.cutoffConvention hdet)).symm.toContinuousLinearMap‖ <
      2 * Real.pi) :
    let line e := criticalReferenceWickGraphLine D hdet z hz (tail e) (head e)
      (shell e) (w e) (black e) (white e)
    let F x := a * ∏ e, (line e).amplitude x
    let g := criticalCausalShells (criticalHalfCutoff D)
      (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) true)
      z (criticalCumulativeNormalization z) true
    ReferenceSamplingGraphLine.RootedConnected line →
    (∀ i : Fin (n + 1), ∃ S : Finset E, (∀ e, e ∈ S ↔ (line e).Incident i) ∧ S.card ≤ 4) →
    (∑' x : Fin (n + 1) → Fin 2 → ℤ,
      let atSite : Option (Fin (n + 1)) → ℤ × ℤ := fun i => i.elim 0 (fun j => (x j 0, x j 1))
      a * ∏ e, jetShellMultiplierJets (fun v => jetShellInverseDensity 1 (g (shell e) v))
        (black e) (white e) (w e) (atSite (tail e) - atSite (head e))) = ∫ x, F x := by
  intro line F g hc hdeg
  apply criticalReferenceWickGraph_tsum_eq_continuum_of_mixed D hdet z hz₀ hz tail head
    shell w black white a hsmall
  · intro i
    obtain ⟨S, hS, hd⟩ := hdeg i
    obtain ⟨e, he⟩ := referenceGraph_has_incident_of_connected line hc i
    exact ⟨S, hS, ⟨e, (hS e).mpr he⟩, hd⟩
  · intro S
    exact referenceSampling_graph_integrable_mixed_of_connected line hc (fun _ => a)
      measurable_const (fun _ => 0) ‖a‖ (norm_nonneg _) (by simp) S

end TiltedIsing.Impl.RG
