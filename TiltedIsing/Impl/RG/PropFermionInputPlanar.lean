-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PropFermionInput
public import TiltedIsing.Impl.Dimers.ExternalAdapters

import Mathlib.Tactic

/-!
# Planar labelled fermion bounds

The planar clause of Proposition 4.6 [`prop:fermion-input`],
with no periodic `C/n` term. The edge support is the existing `LozengePattern`
carrier from `DefsAdmissible`; the edge factors use the honeycomb
orientation and liquid weights.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Lozenge
open Classical

/-- Finite edge carrier of a planar RG pattern. -/
noncomputable def rgPlanarPatternEdges (P : RGPlanarPattern) : Finset (HexVertex × HexVertex) :=
  P.2.1.toFinset

/-- The finite edge carrier has the source pattern's cardinality. -/
theorem rgPlanarPatternEdges_card (P : RGPlanarPattern) :
    (rgPlanarPatternEdges P).card = rgPlanarPatternSize P := by
  simp only [rgPlanarPatternEdges, rgPlanarPatternSize]
  exact (Set.ncard_eq_toFinset_card _ P.2.1).symm

/-- The actual triangle support of a planar RG pattern as a finite set. -/
noncomputable def rgPlanarPatternSupportFinset (P : RGPlanarPattern) : Finset HexVertex :=
  (rgPlanarPatternEdges P).biUnion fun e => {e.1, e.2}

/-- The finite support carrier agrees with `rgPlanarPatternSupport` from the source definition
(Definition 4.3 [`def:rg-admissible`]). -/
theorem rgPlanarPatternSupportFinset_coe (P : RGPlanarPattern) :
    (rgPlanarPatternSupportFinset P : Set HexVertex) = rgPlanarPatternSupport P.1 := by
  ext v
  simp [rgPlanarPatternSupportFinset, rgPlanarPatternEdges, rgPlanarPatternSupport, eq_comm]

/-- Each planar lozenge contributes its two different triangles, and the matching condition
makes these pairs disjoint. This is the planar `|S(P)| = 2|P|` conversion. -/
theorem rgPlanarPatternSupportFinset_card (P : RGPlanarPattern) :
    (rgPlanarPatternSupportFinset P).card = 2 * rgPlanarPatternSize P := by
  classical
  have hdisj : ∀ e ∈ rgPlanarPatternEdges P, ∀ f ∈ rgPlanarPatternEdges P,
      e ≠ f → Disjoint ({e.1, e.2} : Finset HexVertex) {f.1, f.2} := by
    intro e he f hf hef
    rw [Finset.disjoint_left]
    intro v hvP hvQ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvP hvQ
    have hshared : e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2 := by
      rcases hvP with hP | hP <;> rcases hvQ with hQ | hQ
      · exact Or.inl (hP.symm.trans hQ)
      · exact Or.inr (Or.inl (hP.symm.trans hQ))
      · exact Or.inr (Or.inr (Or.inl (hP.symm.trans hQ)))
      · exact Or.inr (Or.inr (Or.inr (hP.symm.trans hQ)))
    have heq : e = f :=
      P.1.2.2 e (P.2.1.mem_toFinset.mp he) f (P.2.1.mem_toFinset.mp hf) hshared
    exact hef heq
  have hedgecard : (rgPlanarPatternEdges P).card = rgPlanarPatternSize P := by
    simp only [rgPlanarPatternEdges, rgPlanarPatternSize]
    exact (Set.ncard_eq_toFinset_card _ P.2.1).symm
  rw [rgPlanarPatternSupportFinset, Finset.card_biUnion hdisj]
  have hpair : ∀ e ∈ rgPlanarPatternEdges P, ({e.1, e.2} : Finset HexVertex).card = 2 := by
    intro e he
    have hadj := P.1.2.1 e (P.2.1.mem_toFinset.mp he)
    have hne : e.1 ≠ e.2 := hadj.ne
    simp [hne]
  calc
    (∑ e ∈ rgPlanarPatternEdges P, ({e.1, e.2} : Finset HexVertex).card) =
        ∑ e ∈ rgPlanarPatternEdges P, 2 := by
          apply Finset.sum_congr rfl
          intro e he
          exact hpair e he
    _ = (rgPlanarPatternEdges P).card * 2 := by simp
    _ = 2 * rgPlanarPatternSize P := by rw [hedgecard]; ring

/-- The liquid edge factor on a planar honeycomb edge, in the orientation convention of the
Berezin module. -/
noncomputable def rgPlanarBerezinEdgeCoefficient (w : LiquidHoneycombWeights)
    (y : Fin 3 → ℂ) (e : HexVertex × HexVertex) : ℂ :=
  rgBerezinLiquidEdgeWeight w (edgeOrientation e.1 e.2) * y (edgeOrientation e.1 e.2)

/-- At unit twist, the planar Berezin coefficient equals the
physical edge weight at the same black and white endpoints (§5.1 [`sec:fat-determinant`]). -/
theorem rgPlanarBerezinEdgeCoefficient_blackNeighbor (w : LiquidHoneycombWeights)
    (p : HexCoord) (r : Fin 3) :
    rgPlanarBerezinEdgeCoefficient w (fun _ => 1)
      (blackVertex p, whiteVertex (honeycombNeighborCoord p r)) =
        (planeEdgeWeight w p (honeycombNeighborCoord p r) : ℂ) := by
  simp only [rgPlanarBerezinEdgeCoefficient, edgeOrientation_blackNeighbor, mul_one]
  exact rgBerezinLiquidEdgeWeight_eq_planeEdgeWeight w p r

/-- A normalized liquid edge factor with unitary twist has modulus at most one. -/
theorem rgPlanarBerezinEdgeCoefficient_norm_le_one (w : LiquidHoneycombWeights)
    (y : Fin 3 → ℂ) (hy : ∀ r, ‖y r‖ = 1) (e : HexVertex × HexVertex) :
    ‖rgPlanarBerezinEdgeCoefficient w y e‖ ≤ 1 := by
  have ha : w.a ≤ 1 := by
    calc
      w.a ≤ max w.a (max w.b w.c) := le_max_left _ _
      _ = 1 := w.max_eq_one
  have hb : w.b ≤ 1 := by
    calc
      w.b ≤ max w.b w.c := le_max_left _ _
      _ ≤ max w.a (max w.b w.c) := le_max_of_le_right le_rfl
      _ = 1 := w.max_eq_one
  have hc : w.c ≤ 1 := by
    calc
      w.c ≤ max w.b w.c := le_max_right _ _
      _ ≤ max w.a (max w.b w.c) := le_max_of_le_right le_rfl
      _ = 1 := w.max_eq_one
  have hweight : ‖rgBerezinLiquidEdgeWeight w (edgeOrientation e.1 e.2)‖ ≤ 1 := by
    unfold rgBerezinLiquidEdgeWeight
    split_ifs with h0 h1
    · simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos w.c_pos] using hc
    · simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos w.b_pos] using hb
    · simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos w.a_pos] using ha
  rw [rgPlanarBerezinEdgeCoefficient, norm_mul, hy]
  simpa using hweight

/-- The product of normalized liquid factors over a planar pattern has modulus at most one. -/
theorem rgPlanarBerezinPatternEdgeProduct_norm_le_one (w : LiquidHoneycombWeights)
    (y : Fin 3 → ℂ) (hy : ∀ r, ‖y r‖ = 1) (P : RGPlanarPattern) :
    ‖∏ e ∈ rgPlanarPatternEdges P, rgPlanarBerezinEdgeCoefficient w y e‖ ≤ 1 := by
  classical
  rw [norm_prod]
  apply Finset.prod_le_one₀
  · intro e he
    exact norm_nonneg _
  · intro e he
    exact rgPlanarBerezinEdgeCoefficient_norm_le_one w y hy e

/-- A planar coefficient split gives the thin and fat labelled monomial bounds after inserting
the actual liquid edge factors. Planar rooted-count and fat-geometry clauses remain those in
the same certificate, with no `C/n` correction (Proposition 4.6 [`prop:fermion-input`]). -/
theorem rgPlanarLabelledCoefficient_bounds {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) :
    ∃ C : RGCoefficientSplitCertificate D β hβ ξ hξ,
      ∀ (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
        (hy : ∀ r, ‖y r‖ = 1) (P : RGPlanarPattern),
        ‖((C.planarThinPart P : ℝ) : ℂ) *
          ∏ e ∈ rgPlanarPatternEdges P, rgPlanarBerezinEdgeCoefficient w y e‖ ≤
            rgFermionThinRate D β ^ (rgPlanarPatternSupportFinset P).card ∧
        ‖((C.planarFatPart P : ℝ) : ℂ) *
          ∏ e ∈ rgPlanarPatternEdges P, rgPlanarBerezinEdgeCoefficient w y e‖ ≤
            Real.exp (D.epsilon β * ((rgPlanarPatternSupportFinset P).card : ℝ)) := by
  classical
  obtain ⟨C⟩ := propFermionInputCoefficientSplitting D β hβ ξ hξ
  refine ⟨C, ?_⟩
  intro w y hy P
  constructor
  · rw [norm_mul]
    have hcoeff : |C.planarThinPart P| ≤
        Real.exp (-D.c₀ * Real.rpow β (2 / 5) * (rgPlanarPatternSize P : ℝ)) := by
      simpa [rgSplitCutoff] using C.planar_thin_bound P
    have hprod := rgPlanarBerezinPatternEdgeProduct_norm_le_one w y hy P
    have hrate :
        Real.exp (-D.c₀ * Real.rpow β (2 / 5) * (rgPlanarPatternSize P : ℝ)) =
          rgFermionThinRate D β ^ (rgPlanarPatternSupportFinset P).card := by
      rw [rgPlanarPatternSupportFinset_card]
      calc
        Real.exp (-D.c₀ * Real.rpow β (2 / 5) * (rgPlanarPatternSize P : ℝ)) =
            Real.exp (((2 * rgPlanarPatternSize P : ℕ) : ℝ) *
              (-D.c₀ * Real.rpow β (2 / 5) / 2)) := by
                congr 1
                push_cast
                ring
        _ = Real.exp (-D.c₀ * Real.rpow β (2 / 5) / 2) ^
            (2 * rgPlanarPatternSize P) := by rw [Real.exp_nat_mul]
        _ = rgFermionThinRate D β ^ (2 * rgPlanarPatternSize P) := by
          simp [rgFermionThinRate]
    have hcoeff' : ‖((C.planarThinPart P : ℝ) : ℂ)‖ ≤
        Real.exp (-D.c₀ * Real.rpow β (2 / 5) * (rgPlanarPatternSize P : ℝ)) := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hcoeff
    calc
      ‖((C.planarThinPart P : ℝ) : ℂ)‖ *
          ‖∏ e ∈ rgPlanarPatternEdges P, rgPlanarBerezinEdgeCoefficient w y e‖ ≤
          Real.exp (-D.c₀ * Real.rpow β (2 / 5) * (rgPlanarPatternSize P : ℝ)) * 1 :=
        mul_le_mul hcoeff' hprod (norm_nonneg _) (by positivity)
      _ = rgFermionThinRate D β ^ (rgPlanarPatternSupportFinset P).card := by
        rw [hrate]
        simp
  · rw [norm_mul]
    have hcoeff := C.planar_fat_bound P
    have hprod := rgPlanarBerezinPatternEdgeProduct_norm_le_one w y hy P
    have hsize : (rgPlanarPatternSize P : ℝ) ≤
        ((rgPlanarPatternSupportFinset P).card : ℝ) := by
      rw [rgPlanarPatternSupportFinset_card]
      have hm : rgPlanarPatternSize P ≤ 2 * rgPlanarPatternSize P := by omega
      exact_mod_cast hm
    have heps := D.epsilon_pos β hβ
    have hcoeff' : ‖((C.planarFatPart P : ℝ) : ℂ)‖ ≤ D.planarFatEnvelope β ξ P := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hcoeff
    have hnonneg : 0 ≤ D.planarFatEnvelope β ξ P :=
      (D.planar_envelopes_nonneg β hβ ξ hξ P).2
    calc
      ‖((C.planarFatPart P : ℝ) : ℂ)‖ *
          ‖∏ e ∈ rgPlanarPatternEdges P, rgPlanarBerezinEdgeCoefficient w y e‖ ≤
          D.planarFatEnvelope β ξ P * 1 :=
        mul_le_mul hcoeff' hprod (norm_nonneg _) hnonneg
      _ ≤ Real.exp (D.epsilon β * ((rgPlanarPatternSupportFinset P).card : ℝ)) := by
        have henv := D.planar_fat_envelope β hβ ξ hξ P
        calc
          D.planarFatEnvelope β ξ P * 1 = D.planarFatEnvelope β ξ P := by ring
          _ ≤ Real.exp (D.epsilon β * (rgPlanarPatternSize P : ℝ)) := henv
          _ ≤ Real.exp (D.epsilon β * ((rgPlanarPatternSupportFinset P).card : ℝ)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsize (le_of_lt heps))

/-- Source multiplier for a planar labelled pattern, supported on the finite edge set `F`. -/
noncomputable def rgPlanarPatternSourceMultiplier (P : RGPlanarPattern)
    (A : HexVertex × HexVertex → ℂ) : ℂ :=
  ∏ e ∈ rgPlanarPatternEdges P, Complex.exp (A e)

/-- The source Taylor factor on the actual planar pattern edges. -/
theorem rgPlanarPatternSourceMultiplier_norm_le (P : RGPlanarPattern)
    (A : HexVertex × HexVertex → ℂ) (F : Finset (HexVertex × HexVertex)) (ρ : ℝ)
    (hA : ∀ e ∈ rgPlanarPatternEdges P ∩ F, ‖A e‖ ≤ ρ)
    (hzero : ∀ e ∈ rgPlanarPatternEdges P, e ∉ F → A e = 0) :
    ‖rgPlanarPatternSourceMultiplier P A‖ ≤
      Real.exp (ρ * ((rgPlanarPatternEdges P ∩ F).card : ℝ)) := by
  classical
  unfold rgPlanarPatternSourceMultiplier
  rw [norm_prod]
  have hprod :
      (∏ e ∈ rgPlanarPatternEdges P, ‖Complex.exp (A e)‖) =
        ∏ e ∈ rgPlanarPatternEdges P ∩ F, ‖Complex.exp (A e)‖ := by
    symm
    apply Finset.prod_subset (Finset.inter_subset_left)
    intro e he hnot
    have hf : e ∉ F := fun hf => hnot (Finset.mem_inter.mpr ⟨he, hf⟩)
    simp [hzero e he hf]
  rw [hprod]
  have hTaylor :
      (∏ e ∈ rgPlanarPatternEdges P ∩ F, ‖Complex.exp (A e)‖) ≤
        ∏ _e ∈ rgPlanarPatternEdges P ∩ F, Real.exp ρ := by
    apply Finset.prod_le_prod₀
    · intro e he
      exact norm_nonneg _
    · intro e he
      exact (Complex.norm_exp_le_exp_norm _).trans
        (Real.exp_le_exp.mpr (hA e he))
  calc
    (∏ e ∈ rgPlanarPatternEdges P ∩ F, ‖Complex.exp (A e)‖) ≤
        ∏ _e ∈ rgPlanarPatternEdges P ∩ F, Real.exp ρ := hTaylor
    _ = Real.exp (ρ * ((rgPlanarPatternEdges P ∩ F).card : ℝ)) := by
      rw [Finset.prod_const, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring

/-- The source Taylor exponent on a finite planar pattern is bounded by the smaller of the
pattern size and source-set size, as in §4 [`sec:model-grassmann`]. -/
theorem rgPlanarPatternSourceFactor_min_bound (P : RGPlanarPattern)
    (F : Finset (HexVertex × HexVertex)) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    Real.exp (ρ * ((rgPlanarPatternEdges P ∩ F).card : ℝ)) ≤
      Real.exp (ρ * (min (rgPlanarPatternSize P) F.card : ℝ)) := by
  apply Real.exp_le_exp.mpr
  have hP : (rgPlanarPatternEdges P ∩ F).card ≤ rgPlanarPatternSize P := by
    rw [← rgPlanarPatternEdges_card]
    exact Finset.card_mono Finset.inter_subset_left
  have hF : (rgPlanarPatternEdges P ∩ F).card ≤ F.card :=
    Finset.card_mono Finset.inter_subset_right
  have hmin : (rgPlanarPatternEdges P ∩ F).card ≤ min (rgPlanarPatternSize P) F.card :=
    le_min hP hF
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmin) hρ

/-- The proof of Corollary 4.9 [`prop:hmsos-fermions`], planar clause, §4 [`sec:model-grassmann`]. -/
theorem eqDirectSourceFactorPlanar (P : RGPlanarPattern)
    (A : HexVertex × HexVertex → ℂ) (F : Finset (HexVertex × HexVertex)) (ρ : ℝ)
    (hA : ∀ e ∈ F, ‖A e‖ ≤ ρ) :
    Real.exp (ρ * ((rgPlanarPatternEdges P ∩ F).card : ℝ)) ≤
      Real.exp (ρ * (min (rgPlanarPatternSize P) F.card : ℝ)) := by
  by_cases hF : F.Nonempty
  · obtain ⟨e, he⟩ := hF
    have hρ : 0 ≤ ρ := le_trans (norm_nonneg (A e)) (hA e he)
    exact rgPlanarPatternSourceFactor_min_bound P F ρ hρ
  · have hEmpty : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    simp [hEmpty]

/-- The source contribution changes each planar labelled coefficient only by the exact Taylor
factor from the proof of Corollary 4.9 [`prop:hmsos-fermions`] (§4 [`sec:model-grassmann`]). -/
theorem directSourceFactorPlanar {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) :
    ∃ C : RGCoefficientSplitCertificate D β hβ ξ hξ,
      ∀ (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
        (hy : ∀ r, ‖y r‖ = 1) (P : RGPlanarPattern)
        (A : HexVertex × HexVertex → ℂ) (F : Finset (HexVertex × HexVertex)) (ρ : ℝ),
        0 ≤ ρ →
        (∀ e ∈ rgPlanarPatternEdges P ∩ F, ‖A e‖ ≤ ρ) →
        (∀ e ∈ rgPlanarPatternEdges P, e ∉ F → A e = 0) →
        ‖(((C.planarThinPart P : ℝ) : ℂ) *
            ∏ e ∈ rgPlanarPatternEdges P, rgPlanarBerezinEdgeCoefficient w y e) *
          rgPlanarPatternSourceMultiplier P A‖ ≤
          (rgFermionThinRate D β ^ (rgPlanarPatternSupportFinset P).card) *
            Real.exp (ρ * (min (rgPlanarPatternSize P) F.card : ℝ)) ∧
        ‖(((C.planarFatPart P : ℝ) : ℂ) *
            ∏ e ∈ rgPlanarPatternEdges P, rgPlanarBerezinEdgeCoefficient w y e) *
          rgPlanarPatternSourceMultiplier P A‖ ≤
          Real.exp (D.epsilon β * ((rgPlanarPatternSupportFinset P).card : ℝ)) *
            Real.exp (ρ * (min (rgPlanarPatternSize P) F.card : ℝ)) := by
  obtain ⟨C, hC⟩ := rgPlanarLabelledCoefficient_bounds D β hβ ξ hξ
  refine ⟨C, ?_⟩
  intro w y hy P A F ρ hρ hA hzero
  have hthin := (hC w y hy P).1
  have hfat := (hC w y hy P).2
  have hsrc := rgPlanarPatternSourceMultiplier_norm_le P A F ρ hA hzero
  have hsrcMin := hsrc.trans (rgPlanarPatternSourceFactor_min_bound P F ρ hρ)
  constructor
  · rw [norm_mul]
    have hrate : 0 ≤ rgFermionThinRate D β ^
        (rgPlanarPatternSupportFinset P).card := by
      apply pow_nonneg
      unfold rgFermionThinRate
      exact le_of_lt (Real.exp_pos _)
    exact (mul_le_mul hthin hsrcMin (norm_nonneg _) hrate)
  · rw [norm_mul]
    exact mul_le_mul hfat hsrcMin (norm_nonneg _) (le_of_lt (Real.exp_pos _))

/-! ### Statement — planar coefficient and source clauses

`rgPlanarLabelledCoefficient_bounds` is the planar coefficient clause of
`prop:fermion-input`, with the thin rate and fat envelope expressed in the actual triangle
support cardinality. `directSourceFactorPlanar` propagates the actual source multiplier through
those bounds. `eqDirectSourceFactorPlanar` is the source display itself, with edge cardinality
for `|P ∩ F|` and `rgPlanarPatternSize P` for `|P|`.

Statement — the proof of Corollary 4.9 [`prop:hmsos-fermions`]

Lean statement, verbatim:

```lean
theorem eqDirectSourceFactorPlanar (P : RGPlanarPattern)
    (A : HexVertex × HexVertex → ℂ) (F : Finset (HexVertex × HexVertex)) (ρ : ℝ)
    (hA : ∀ e ∈ F, ‖A e‖ ≤ ρ) :
    Real.exp (ρ * ((rgPlanarPatternEdges P ∩ F).card : ℝ)) ≤
      Real.exp (ρ * (min (rgPlanarPatternSize P) F.card : ℝ))
```

* Source is bounded by the radius on the finite edge set: `A`, `F`, and `hA`.
* Interaction pattern and source set: `P` and `F`.
* `|P ∩ F|`: cardinality of `rgPlanarPatternEdges P ∩ F`.
* `|P|`: `rgPlanarPatternSize P`.
* Displayed exponential inequality: conclusion.
-/

end TiltedIsing.Impl.RG

end

