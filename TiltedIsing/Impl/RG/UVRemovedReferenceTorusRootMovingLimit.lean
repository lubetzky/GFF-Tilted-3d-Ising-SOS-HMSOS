-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusRootFixedAntisymmetry
public import TiltedIsing.Impl.RG.ReferenceUVTorusFamilyReanchor
public import TiltedIsing.Impl.RG.ReferenceUVTorusWrappedMeasure
public import TiltedIsing.Impl.RG.ReferenceUVTorusSteinerChart
import Mathlib.Tactic

/-! # Antisymmetry (root moved): the signed wrap re-anchoring in the UV limit

For every relabelling
`σ` of the legs (the root leg `0` may move), the coefficient of the relabelled
word, pinned at the root, is the signed wrap re-anchoring at the root of
the relabelled coefficient, which is pinned at `σ 0`:
`W(α ∘ σ⁻¹)(0) = wrap₀(sign σ • W(α)(0).map(· ∘ σ⁻¹))`
(`referenceUV_torusCoefficient_perm_wrap`). Every ultraviolet limit with the
geometric limit clause of the marks inherits this identity
(`referenceTorus_uvLimit_perm_wrap_of_limit`), because the wrap re-anchoring
and the coordinate permutation do not increase the Steiner-weighted variation
(`referenceUV_wrappedCoefficientReanchor_weighted_le`) and the limit is
unique (`referenceUV_limit_eq_of_contraction`).

For a root-fixing `σ` the wrap re-anchoring at the root is the identity on
measures pinned at the root, and the identity reduces to
`referenceTorus_uvLimit_perm_of_limit`.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- **Uniqueness of a geometric limit under a weighted contraction.** If an
additive map `Φ` of vector measures does not increase the `w`-weighted
variation (`w ≥ 1`), and `W' N = Φ (W N)`, then geometric limits of `W` and
`W'` are related by `Φ`. -/
theorem referenceUV_limit_eq_of_contraction {X : Type*} [MeasurableSpace X]
    (w : X → ℝ≥0∞) (hw1 : ∀ x, 1 ≤ w x)
    (Φ : VectorMeasure X ℂ →+ VectorMeasure X ℂ)
    (hΦ : ∀ ν, (∫⁻ x, w x ∂(Φ ν).variation) ≤ ∫⁻ x, w x ∂ν.variation)
    (W W' : ℕ → VectorMeasure X ℂ) (hW : ∀ N, W' N = Φ (W N))
    (μ μ' : VectorMeasure X ℂ) (C C' : ℝ≥0∞) (hC : C ≠ ⊤) (hC' : C' ≠ ⊤)
    (hμ : ∀ N, (∫⁻ x, w x ∂(μ - W N).variation) ≤ C * (3 / 4 : ℝ≥0∞) ^ N)
    (hμ' : ∀ N, (∫⁻ x, w x ∂(μ' - W' N).variation) ≤ C' * (3 / 4 : ℝ≥0∞) ^ N) :
    μ' = Φ μ := by
  have hzero := referenceUV_eq_zero_of_geometric_weighted (μ' - Φ μ) w hw1 (C' + C)
    (ENNReal.add_ne_top.2 ⟨hC', hC⟩) (fun N => by
      have hsplit : μ' - Φ μ = (μ' - W' N) + Φ (W N - μ) := by
        rw [hW N, map_sub]
        abel
      rw [hsplit]
      calc (∫⁻ x, w x ∂(μ' - W' N + Φ (W N - μ)).variation)
          ≤ ∫⁻ x, w x ∂((μ' - W' N).variation + (Φ (W N - μ)).variation) :=
            lintegral_mono' VectorMeasure.variation_add_le le_rfl
        _ = (∫⁻ x, w x ∂(μ' - W' N).variation) + ∫⁻ x, w x ∂(Φ (W N - μ)).variation := by
            rw [lintegral_add_measure]
        _ ≤ (∫⁻ x, w x ∂(μ' - W' N).variation) + ∫⁻ x, w x ∂(μ - W N).variation := by
            refine add_le_add le_rfl ((hΦ _).trans_eq ?_)
            rw [← VectorMeasure.variation_neg, neg_sub]
        _ ≤ C' * (3 / 4 : ℝ≥0∞) ^ N + C * (3 / 4 : ℝ≥0∞) ^ N := add_le_add (hμ' N) (hμ N)
        _ = (C' + C) * (3 / 4 : ℝ≥0∞) ^ N := by ring)
  exact sub_eq_zero.mp hzero

/-- The signed wrap re-anchoring does not increase the Steiner-weighted
variation: the sign only restricts, and the weight is a function of the torus
positions, which the re-anchoring preserves up to a common translation. -/
theorem referenceUV_wrappedCoefficientReanchor_weighted_le {f q : ℕ}
    [Nonempty (Fin f ⊕ Fin q)] (L : ℝ) [Fact (0 < L)] (κ : ℝ)
    (k : Fin f ⊕ Fin q) (ν : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ) :
    (∫⁻ x, referenceUV_torusSteinerWeight L κ x
        ∂(referenceUV_wrappedCoefficientReanchor L k ν).variation) ≤
      ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂ν.variation := by
  calc _ ≤ ∫⁻ x, referenceUV_torusSteinerWeight L κ x
          ∂(ν.variation.map (referenceUV_wrapReanchor L k)) :=
        lintegral_mono' (referenceUV_wrappedCoefficientReanchor_variation_le L k ν) le_rfl
    _ = _ := by
      rw [lintegral_map (referenceUV_torusSteinerWeight_measurable L κ)
        (referenceUV_wrapReanchor_measurable L k)]
      simp only [referenceUV_torusSteinerWeight_wrap]

/-- **Relabelling that moves the anchor, coefficient level.** The coefficient
of the relabelled word at the anchor `k` is the signed wrap re-anchoring at `k`
of the relabelled coefficient (pinned at `σ j`). -/
theorem referenceUV_torusCoefficient_perm_wrap {r q f : ℕ} [Nonempty (Fin (r + q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (σ : Equiv.Perm (Fin f)) (M : ℕ) (h : ℤ) (n : ℕ) (j k : Fin f ⊕ Fin q) :
    referenceUV_torusCoefficient (r := r) L hL v χ (α ∘ σ.symm) M h n k =
      referenceUV_wrappedCoefficientReanchor L k ((σ.sign : ℂ) •
        (referenceUV_torusCoefficient (r := r) L hL v χ α M h n j).map
          (fun x => x ∘ (σ.sumCongr (Equiv.refl (Fin q))).symm)) := by
  rw [referenceUV_torusCoefficient_wrapReanchor (r := r) L hL v hv χ (α ∘ σ.symm) M h n
    (σ.sumCongr (Equiv.refl _) j) k, referenceUV_torusCoefficient_perm]

/-- **Antisymmetry of the UV-limit family under every relabelling.** Any
family `μ` satisfying the lattice limit clause of the marks
(`referenceTorus_initialMarks_irrelevant_gaussian`) satisfies, for EVERY
permutation `σ` of the legs (the root leg `0` may move),
`μ f (α ∘ σ⁻¹) r = wrap₀ (sign σ • (μ f α r).map (· ∘ σ⁻¹))`,
with `wrap₀` the signed wrap re-anchoring at the root. -/
theorem referenceTorus_uvLimit_perm_wrap_of_limit
    (t : ℕ) (L : ℝ) (hL : 0 < L) [Fact (0 < (2 : ℝ) ^ t * L)] (hL' : 0 < (2 : ℝ) ^ t * L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (κ : ℝ) (hκ : 0 ≤ κ)
    (μ : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (bound : ℕ → ℕ → ℝ≥0∞) (hbound : ∀ f r, bound f r ≠ ⊤)
    (hlim : ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) (r N : ℕ),
      let j : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
      let W := referenceUV_torusCoefficient (r := r+1) ((2 : ℝ) ^ t * L) hL'
        (referenceUV_latticePotential L hL t v) (Fin.elim0 : Fin 0 → Bool) α N (-(t : ℤ)) N j
      (∫⁻ x, referenceUV_torusSteinerWeight ((2 : ℝ) ^ t * L) κ x ∂(μ f α r - W).variation) ≤
        bound f r * (3 / 4 : ℝ≥0∞) ^ N)
    (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) (r : ℕ)
    (σ : Equiv.Perm (Fin f)) :
    μ f (α ∘ σ.symm) r =
      referenceUV_wrappedCoefficientReanchor ((2 : ℝ) ^ t * L)
        (finSumFinEquiv.symm ⟨0, by omega⟩ : Fin f ⊕ Fin 0)
        ((σ.sign : ℂ) • (μ f α r).map
          (fun x => x ∘ (σ.sumCongr (Equiv.refl (Fin 0))).symm)) := by
  classical
  have : Nonempty (Fin f ⊕ Fin 0) := ⟨Sum.inl ⟨0, by omega⟩⟩
  have : Nonempty (Fin (r + 1 + 0)) := ⟨0⟩
  set j0 : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
  set e : (Fin f ⊕ Fin 0) ≃ (Fin f ⊕ Fin 0) := (σ.sumCongr (Equiv.refl (Fin 0))).symm
  have hEm : Measurable fun x : (Fin f ⊕ Fin 0) → ℝ × ℝ => x ∘ e :=
    Measurable.of_eval fun i => measurable_pi_apply (e i)
  set c : ℂ := (σ.sign : ℂ)
  have hc : ‖c‖ = 1 := by rcases Int.units_eq_one_or σ.sign with h | h <;> simp [c, h]
  let Φ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ →+
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ :=
    AddMonoidHom.mk' (fun ν => referenceUV_wrappedCoefficientReanchor ((2 : ℝ) ^ t * L) j0
      (c • ν.map fun x => x ∘ e)) (fun a b => by
        rw [show (a + b).map (fun x : (Fin f ⊕ Fin 0) → ℝ × ℝ => x ∘ e) =
            a.map (fun x => x ∘ e) + b.map (fun x => x ∘ e) from
          map_add (VectorMeasure.mapGm (M := ℂ) fun x : (Fin f ⊕ Fin 0) → ℝ × ℝ => x ∘ e) a b,
          smul_add, map_add])
  have hΦapply (ν : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :
      Φ ν = referenceUV_wrappedCoefficientReanchor ((2 : ℝ) ^ t * L) j0
        (c • ν.map fun x => x ∘ e) := rfl
  have hw := referenceUV_torusSteinerWeight_measurable (I := Fin f ⊕ Fin 0)
    ((2 : ℝ) ^ t * L) κ
  have hΦ (ν : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :
      (∫⁻ x, referenceUV_torusSteinerWeight ((2 : ℝ) ^ t * L) κ x ∂(Φ ν).variation) ≤
        ∫⁻ x, referenceUV_torusSteinerWeight ((2 : ℝ) ^ t * L) κ x ∂ν.variation := by
    rw [hΦapply]
    refine (referenceUV_wrappedCoefficientReanchor_weighted_le _ κ j0 _).trans ?_
    rw [VectorMeasure.variation_smul]
    have hc' : ‖c‖₊ = 1 := by ext; simpa using hc
    rw [hc', one_smul]
    calc _ ≤ ∫⁻ x, referenceUV_torusSteinerWeight ((2 : ℝ) ^ t * L) κ x
            ∂(ν.variation.map fun x => x ∘ e) :=
          lintegral_mono' VectorMeasure.variation_map_le le_rfl
      _ = _ := by
          rw [lintegral_map hw hEm]
          simp only [referenceUV_torusSteinerWeight_comp_equiv]
  have hpot : Continuous (referenceUV_latticePotential L hL t v) :=
    continuous_const.mul (hv.comp (referenceUV_torusDilationBack_continuous L hL t))
  refine referenceUV_limit_eq_of_contraction
    (referenceUV_torusSteinerWeight ((2 : ℝ) ^ t * L) κ)
    (referenceUV_torusSteinerWeight_one_le _ _ hκ) Φ hΦ
    (fun N => referenceUV_torusCoefficient (r := r+1) ((2 : ℝ) ^ t * L) hL'
        (referenceUV_latticePotential L hL t v) (Fin.elim0 : Fin 0 → Bool) α N (-(t : ℤ)) N j0)
    (fun N => referenceUV_torusCoefficient (r := r+1) ((2 : ℝ) ^ t * L) hL'
        (referenceUV_latticePotential L hL t v) (Fin.elim0 : Fin 0 → Bool) (α ∘ σ.symm) N
        (-(t : ℤ)) N j0)
    (fun N => ?_) (μ f α r) (μ f (α ∘ σ.symm) r) (bound f r) (bound f r) (hbound f r)
    (hbound f r) (fun N => hlim f hf α r N) (fun N => hlim f hf (α ∘ σ.symm) r N)
  rw [hΦapply]
  exact referenceUV_torusCoefficient_perm_wrap (r := r + 1) ((2 : ℝ) ^ t * L) hL' _ hpot
    (Fin.elim0 : Fin 0 → Bool) α σ N (-(t : ℤ)) N j0 j0

/-! ## Statement

* Source: (kernels antisymmetric, translation covariant on
 the torus), (signed re-anchoring of an external fermion argument
 by `ε(a) = (−1)^{a₁+a₂}`).
* Lean: `referenceTorus_uvLimit_perm_wrap_of_limit`:
 `∀ σ, μ f (α ∘ σ⁻¹) r = wrap₀ (sign σ • (μ f α r).map (· ∘ σ⁻¹))`.
* Quantifiers: for every `t L v κ μ bound` satisfying the limit clause
 `hlim` (verbatim the clause of `referenceTorus_uvLimit_perm_of_limit`), every
 even `f ≥ 2`, word `α`, order `r` and permutation `σ` (no root condition).
* Premises: `Continuous v` (needed by the coefficient-level wrap identity
 `referenceUV_torusCoefficient_wrapReanchor`; the Gaussian potential is
 continuous) and the limit clause, which the theorem supplies. No
 constant appears in the conclusion.
-/

end TiltedIsing.Impl.RG
