-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusRootFixedAntisymmetry
public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkDegreeSum
public import TiltedIsing.Impl.RG.ReferenceUVCoefficientLimit
import Mathlib.Tactic

/-! # Root-fixing antisymmetry of the actual mark kernel

(the `Fin f ⊕ Fin 0` / `Fin (n + 2)`
bookkeeping; characters versus unit functions). The mark kernel is
`referenceTorus_twistedMarkKernel L Γ χ k (referenceTorus_uvLimitMarkMeasure ν)`
with `ν f α = referenceUV_sumCoefficients (fun r => g ^ (r + 1) • μ f α r) _`
(`referenceTorus_initialMarks_irrelevant_gaussian`). This file transports the
root-fixing antisymmetry of the UV-limit family
(`referenceTorus_uvLimit_perm_of_limit`, stated on `Fin f ⊕ Fin 0`)

* through the coupling series (`referenceUV_sumCoefficients_smul_map`),
* through the source-dropping chart map to `Fin (n + 2)`
 (`referenceTorus_uvLimitMarkMeasure_perm`),
* to the kernel `K` itself, for twists that are characters of `Γ`
 (`referenceTorus_twistedMarkKernel_antisymm_of_rootFixed`):
 `K n (a ∘ σ⁻¹) q' = sign σ · K n a q` whenever `σ 0 = 0` and
 `cons 0 q' = (cons 0 q) ∘ σ⁻¹`.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- A common scalar and a common measurable pushforward pass through the
absolutely summable coefficient series. -/
theorem referenceUV_sumCoefficients_smul_map {X : Type*} [MeasurableSpace X]
    (ν ν' : ℕ → VectorMeasure X ℂ) (h : (∑' r, (ν r).variation Set.univ) ≠ ∞)
    (h' : (∑' r, (ν' r).variation Set.univ) ≠ ∞) (c : ℂ) (R : X → X) (hR : Measurable R)
    (hν : ∀ r, ν' r = c • (ν r).map R) :
    referenceUV_sumCoefficients ν' h' = c • (referenceUV_sumCoefficients ν h).map R := by
  ext s hs
  rw [smul_apply, VectorMeasure.map_apply _ hR hs]
  change (∑' r, ν' r s) = c • ∑' r, ν r (R ⁻¹' s)
  simp_rw [hν, smul_apply, VectorMeasure.map_apply _ hR hs, smul_eq_mul]
  exact tsum_mul_left

/-- **Root-fixing antisymmetry on the chart `Fin (n + 2)`.** If the
family `ν` on `Fin f ⊕ Fin 0` is antisymmetric under root-fixing relabellings,
so is its source-dropped mark measure. -/
theorem referenceTorus_uvLimitMarkMeasure_perm
    (ν : ∀ f : ℕ, (Fin f → Bool × Bool) → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hν : ∀ (n : ℕ) (α : Fin (n + 2) → Bool × Bool) (σ : Equiv.Perm (Fin (n + 2))),
      Even (n + 2) → σ 0 = 0 → ν (n + 2) (α ∘ σ.symm) = (σ.sign : ℂ) • (ν (n + 2) α).map
        (fun x => x ∘ (σ.sumCongr (Equiv.refl (Fin 0))).symm))
    (n : ℕ) (a : Fin (n + 2) → Fin 4) (σ : Equiv.Perm (Fin (n + 2))) (hσ : σ 0 = 0) :
    referenceTorus_uvLimitMarkMeasure ν n (a ∘ σ.symm) =
      (σ.sign : ℂ) • (referenceTorus_uvLimitMarkMeasure ν n a).map (fun x => x ∘ σ.symm) := by
  classical
  have hE : Measurable fun x : (Fin (n + 2) ⊕ Fin 0) → ℝ × ℝ =>
      x ∘ (σ.sumCongr (Equiv.refl (Fin 0))).symm :=
    Measurable.of_eval fun i => measurable_pi_apply _
  have hP : Measurable fun x : Fin (n + 2) → ℝ × ℝ => x ∘ σ.symm :=
    Measurable.of_eval fun i => measurable_pi_apply _
  have hD := referenceTorus_dropSources_measurable (n + 2)
  have hcomp : (referenceTorus_dropSources (n + 2)) ∘
      (fun x : (Fin (n + 2) ⊕ Fin 0) → ℝ × ℝ => x ∘ (σ.sumCongr (Equiv.refl (Fin 0))).symm) =
      (fun x : Fin (n + 2) → ℝ × ℝ => x ∘ σ.symm) ∘ referenceTorus_dropSources (n + 2) := by
    funext x i
    simp [referenceTorus_dropSources, Equiv.sumCongr_symm, Equiv.sumCongr_apply]
  unfold referenceTorus_uvLimitMarkMeasure
  split_ifs with hev
  · rw [show referenceTorus_jetToLabel ∘ (a ∘ σ.symm) =
        (referenceTorus_jetToLabel ∘ a) ∘ σ.symm from rfl, hν n _ σ hev hσ]
    ext s hs
    rw [VectorMeasure.map_apply _ hD hs, smul_apply, smul_apply,
      VectorMeasure.map_apply _ hE (hD hs), VectorMeasure.map_apply _ hP hs,
      VectorMeasure.map_apply _ hD (hP hs)]
    congr 2
  · ext s hs
    simp

/-- **The coupling series of the UV-limit family is antisymmetric under
root-fixing relabellings** (the hypothesis of
`referenceTorus_uvLimitMarkMeasure_perm` for the family): every family
satisfying the lattice limit clause of the marks, summed with the
couplings `g ^ (r + 1)`. -/
theorem referenceTorus_uvLimitSum_perm_of_limit
    (t : ℕ) (L : ℝ) (hL : 0 < L) [Fact (0 < (2 : ℝ) ^ t * L)] (hL' : 0 < (2 : ℝ) ^ t * L)
    (v : ReferenceUVSquareTorus L → ℂ) (κ : ℝ) (hκ : 0 ≤ κ)
    (μ : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (bound : ℕ → ℕ → ℝ≥0∞) (hbound : ∀ f r, bound f r ≠ ⊤)
    (hlim : ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) (r N : ℕ),
      let j : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
      let W := referenceUV_torusCoefficient (r := r+1) ((2 : ℝ) ^ t * L) hL'
        (referenceUV_latticePotential L hL t v) (Fin.elim0 : Fin 0 → Bool) α N (-(t : ℤ)) N j
      (∫⁻ x, referenceUV_torusSteinerWeight ((2 : ℝ) ^ t * L) κ x ∂(μ f α r - W).variation) ≤
        bound f r * (3 / 4 : ℝ≥0∞) ^ N)
    (g : ℂ) (hs : ∀ f α, (∑' r, ((g ^ (r + 1)) • μ f α r).variation Set.univ) ≠ ∞)
    (n : ℕ) (α : Fin (n + 2) → Bool × Bool) (σ : Equiv.Perm (Fin (n + 2)))
    (hev : Even (n + 2)) (hσ : σ 0 = 0) :
    referenceUV_sumCoefficients (fun r => (g ^ (r + 1)) • μ (n + 2) (α ∘ σ.symm) r)
        (hs _ _) =
      (σ.sign : ℂ) • (referenceUV_sumCoefficients (fun r => (g ^ (r + 1)) • μ (n + 2) α r)
        (hs _ _)).map (fun x => x ∘ (σ.sumCongr (Equiv.refl (Fin 0))).symm) := by
  have hE : Measurable fun x : (Fin (n + 2) ⊕ Fin 0) → ℝ × ℝ =>
      x ∘ (σ.sumCongr (Equiv.refl (Fin 0))).symm :=
    Measurable.of_eval fun i => measurable_pi_apply _
  refine referenceUV_sumCoefficients_smul_map _ _ _ _ _ _ hE (fun r => ?_)
  have hσ0 : σ ⟨0, by omega⟩ = ⟨0, by omega⟩ := hσ
  rw [referenceTorus_uvLimit_perm_of_limit t L hL hL' v κ hκ μ bound hbound hlim (n + 2)
    ⟨by omega, hev⟩ α r σ hσ0, VectorMeasure.map_smul, smul_comm]


/-- **Root-fixing antisymmetry of the mark kernel `K`.** For
leg twists given by characters `ψ l` of `Γ`, a pinned measure family that is
antisymmetric under root-fixing relabellings, and a relabelling `σ` of the
`n + 2` legs fixing the root, `K n (a ∘ σ⁻¹) q' = sign σ · K n a q` whenever
the quotient words correspond (`cons 0 q' = (cons 0 q) ∘ σ⁻¹`). -/
theorem referenceTorus_twistedMarkKernel_antisymm_of_rootFixed
    (L : ℝ) [Fact (0 < L)] (Γ : AddSubgroup (ℤ × ℤ)) (ψ : Fin 4 → AddChar Γ ℂ)
    (k : ℝ × ℝ → ℂ)
    (μ : (n : ℕ) → (Fin (n + 2) → Fin 4) → VectorMeasure (Fin (n + 2) → ℝ × ℝ) ℂ)
    (hfin : ∀ n α, IsFiniteMeasure (μ n α).variation)
    (hperm : ∀ (n : ℕ) (α : Fin (n + 2) → Fin 4) (σ : Equiv.Perm (Fin (n + 2))),
      σ 0 = 0 → μ n (α ∘ σ.symm) = (σ.sign : ℂ) • (μ n α).map (fun x => x ∘ σ.symm))
    (n : ℕ) (a : Fin (n + 2) → JetLeg) (q q' : Fin (n + 1) → (ℤ × ℤ) ⧸ Γ)
    (σ : Equiv.Perm (Fin (n + 2))) (hσ : σ 0 = 0)
    (hq : (Fin.cons 0 q' : Fin (n + 2) → (ℤ × ℤ) ⧸ Γ) = (Fin.cons 0 q) ∘ σ.symm) :
    referenceTorus_twistedMarkKernel L Γ (fun l b => ψ l b) k μ n (a ∘ σ.symm) q' =
      (σ.sign : ℂ) * referenceTorus_twistedMarkKernel L Γ (fun l b => ψ l b) k μ n a q := by
  classical
  have hσ' : σ.symm 0 = 0 := by rw [Equiv.symm_apply_eq, hσ]
  unfold referenceTorus_twistedMarkKernel
  have hiff : (∀ i, ((a ∘ σ.symm) i).2 = JetMultiIndex.zero) ↔
      ∀ i, (a i).2 = JetMultiIndex.zero :=
    ⟨fun h'' i => by simpa using h'' (σ i), fun h i => h _⟩
  split_ifs with h' h <;> try (exfalso; tauto)
  · have hfinI := hfin n (fun i => (a i).1)
    let τ : Fin (n + 2) → AddChar Γ ℂ := fun i => ψ (a i).1
    have hrow (b : Fin (n + 2) → JetLeg) (r : Fin (n + 1) → (ℤ × ℤ) ⧸ Γ) :
        referenceTorus_twistedMarkRow L Γ (n := n + 1) (fun i => fun x => ψ (b i).1 x) k
          (μ n fun i => (b i).1) r =
        referenceTorus_twistedMarkFull L Γ (fun i => ψ (b i).1) k (μ n fun i => (b i).1)
          (Fin.cons 0 r) :=
      (referenceTorus_twistedMarkFull_cons_zero L Γ _ k _ r).symm
    rw [hrow, hrow, hq]
    have hμ' : (μ n fun i => ((a ∘ σ.symm) i).1) =
        ((Equiv.Perm.sign σ.symm : ℤ) : ℂ) • (μ n fun i => (a i).1).map
          (fun x => x ∘ σ.symm) := by
      rw [Equiv.Perm.sign_symm]
      exact hperm n (fun i => (a i).1) σ hσ
    have H := referenceTorus_twistedMarkFull_antisymm_of_perm L Γ τ k
      (μ n fun i => (a i).1) _ σ.symm hσ' hμ' (Fin.cons 0 q)
    rw [Equiv.Perm.sign_symm] at H
    change ((n + 2).factorial : ℂ) * referenceTorus_twistedMarkFull L Γ (τ ∘ σ.symm) k
        (μ n fun i => ((a ∘ σ.symm) i).1) ((Fin.cons 0 q : Fin (n + 2) → (ℤ × ℤ) ⧸ Γ) ∘ σ.symm) =
      (σ.sign : ℂ) * (((n + 2).factorial : ℂ) *
        referenceTorus_twistedMarkFull L Γ τ k (μ n fun i => (a i).1) (Fin.cons 0 q))
    rw [H]
    ring
  · rw [mul_zero]

/-! ## Statement

* Source: antisymmetry of the quotient kernel, with the
 kernel semantics `(n!)⁻¹ Σ K ∏ φ`.
* Lean: `referenceTorus_uvLimitSum_perm_of_limit` (series level, on
 `Fin f ⊕ Fin 0`), `referenceTorus_uvLimitMarkMeasure_perm` (chart
 `Fin (n + 2)`), `referenceTorus_twistedMarkKernel_antisymm_of_rootFixed`
 (`K n (a ∘ σ⁻¹) q' = sign σ · K n a q`, `σ 0 = 0`,
 `cons 0 q' = (cons 0 q) ∘ σ⁻¹`).
* Premises: the limit clause (supplied by the theorem); finite
 variation of the pinned measures (as in the row-norm theorems); twists
 that are CHARACTERS `ψ l` of `Γ` (the twists `χ a` restricted to `Γ`
 are characters). Permutations moving the root are NOT covered (see
 `UVRemovedReferenceTorusTwistIdentification.lean`).
-/

end TiltedIsing.Impl.RG
