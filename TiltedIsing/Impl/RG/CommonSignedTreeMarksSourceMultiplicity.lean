-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Tactic

/-! # Source multiplicities in the fixed-scale UV transfer -/

public section

namespace TiltedIsing.Impl.RG.P188

open scoped BigOperators ENNReal

private theorem toFinsupp_ofFn_eq_sum {A : Type*} [DecidableEq A]
    {m : ℕ} (e : Fin m → A) :
    (↑(List.ofFn e) : Multiset A).toFinsupp = ∑ i, Finsupp.single (e i) 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    change (({e 0} : Multiset A) + ↑(List.ofFn (fun i => e i.succ))).toFinsupp = _
    rw [Multiset.toFinsupp_add, Multiset.toFinsupp_singleton, ih]

/-- Counting the labelled orderings of a source multiplicity cancels the
factorial weight of the outer UV term. This also covers coincident marks. -/
theorem sourceMultiplicity_factorial_sum {A : Type*} [Fintype A] [DecidableEq A]
    {m : ℕ} (μ : A →₀ ℕ) (hμ : μ.sum (fun _ k => k) = m) :
    (∑ e : Fin m → A, if (↑(List.ofFn e) : Multiset A).toFinsupp = μ then
        (∏ b ∈ μ.support, ((μ b).factorial : ℝ)) / (m.factorial : ℝ) else 0) = 1 := by
  have hprod (e : Fin m → A) :
      (∏ i, MvPolynomial.X (e i) : MvPolynomial A ℕ) =
        MvPolynomial.monomial (↑(List.ofFn e) : Multiset A).toFinsupp 1 := by
    rw [toFinsupp_ofFn_eq_sum, MvPolynomial.monomial_sum_one]
    rfl
  have hpoly : ((∑ b : A, MvPolynomial.X b : MvPolynomial A ℕ) ^ m) =
      ∑ e : Fin m → A, MvPolynomial.monomial (↑(List.ofFn e) : Multiset A).toFinsupp 1 := by
    calc
      _ = ∏ _ : Fin m, (∑ b : A, MvPolynomial.X b : MvPolynomial A ℕ) := by simp
      _ = ∑ e : Fin m → A, ∏ i, MvPolynomial.X (e i) := Fintype.prod_sum _
      _ = _ := Finset.sum_congr rfl fun e _ => hprod e
  have hcount : (∑ e : Fin m → A, if (↑(List.ofFn e) : Multiset A).toFinsupp = μ then
      1 else 0) = μ.multinomial := by
    have h := congrArg (fun p : MvPolynomial A ℕ => p.coeff μ) hpoly
    rw [MvPolynomial.coeff_sum_X_pow_of_fintype, ite_eq_left hμ, MvPolynomial.coeff_sum] at h
    simpa only [MvPolynomial.coeff_monomial, Nat.cast_id] using h.symm
  have hmul : (∏ b ∈ μ.support, ((μ b).factorial : ℝ)) * (μ.multinomial : ℝ) =
      (m.factorial : ℝ) := by
    have h := Nat.multinomial_spec μ.support μ
    rw [← Finsupp.multinomial_eq] at h
    change _ * _ = (μ.sum (fun _ k => k)).factorial at h
    rw [hμ] at h
    exact_mod_cast h
  have hcast : (∑ e : Fin m → A, if (↑(List.ofFn e) : Multiset A).toFinsupp = μ then
      (1 : ℝ) else 0) = μ.multinomial := by
    exact_mod_cast hcount
  calc
    _ = (∑ e : Fin m → A, if (↑(List.ofFn e) : Multiset A).toFinsupp = μ then
          (1 : ℝ) else 0) * ((∏ b ∈ μ.support, ((μ b).factorial : ℝ)) / (m.factorial : ℝ)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e _
      split <;> simp_all only [one_mul, zero_mul]
    _ = 1 := by
      rw [hcast, ← mul_div_assoc, mul_comm (μ.multinomial : ℝ), hmul]
      exact div_self (by positivity)

/-- Reindex the absolute ordered sum by its source multiplicities.
The alphabet may be the entire lattice. Each multiplicity fibre only
uses labels from its own finite support. -/
theorem tsum_sourceMultiplicity_factorial {A : Type*} [DecidableEq A]
    (m : ℕ) (f : (A →₀ ℕ) → ℝ≥0∞) :
    (∑' e : Fin m → A,
      let μ := (↑(List.ofFn e) : Multiset A).toFinsupp
      ENNReal.ofReal ((∏ b ∈ μ.support, ((μ b).factorial : ℝ)) / (m.factorial : ℝ)) * f μ) =
    ∑' μ : A →₀ ℕ, if μ.sum (fun _ k => k) = m then f μ else 0 := by
  classical
  let D (e : Fin m → A) := (↑(List.ofFn e) : Multiset A).toFinsupp
  have hD (e : Fin m → A) : (D e).sum (fun _ k => k) = m := by
    change (↑(List.ofFn e) : Multiset A).toFinsupp.sum (fun _ => id) = m
    rw [Multiset.toFinsupp_sum_eq]
    simp
  rw [← ENNReal.tsum_fiberwise _ D]
  apply tsum_congr
  intro μ
  by_cases hμ : μ.sum (fun _ k => k) = m
  · rw [ite_eq_left hμ]
    let B := {b : A // b ∈ μ.support}
    let j : B ↪ A := ⟨Subtype.val, Subtype.val_injective⟩
    let ν := Finsupp.comapDomain j μ j.injective.injOn
    have hν : ν.embDomain j = μ :=
      Finsupp.embDomain_comapDomain fun b hb => ⟨⟨b, hb⟩, rfl⟩
    have hdeg : ν.sum (fun _ k => k) = m := by
      simpa only [Finsupp.sum_embDomain] using
        (show (ν.embDomain j).sum (fun _ k => k) = m by rw [hν, hμ])
    have hprod : (∏ b ∈ ν.support, ((ν b).factorial : ℝ)) =
        ∏ b ∈ μ.support, ((μ b).factorial : ℝ) := by
      rw [← hν]
      exact (Finsupp.prod_embDomain (g := fun (_ : A) (k : ℕ) => (k.factorial : ℝ))).symm
    let D' (e : Fin m → B) := (↑(List.ofFn e) : Multiset B).toFinsupp
    have hmap (e : Fin m → B) : (D' e).embDomain j = D (j ∘ e) := by
      dsimp only [D, D']
      simp only [toFinsupp_ofFn_eq_sum, Finsupp.embDomain_eq_mapDomain,
        Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single, Function.comp_apply]
    have hs (u : Fin m → A) (i : Fin m) : u i ∈ (D u).support := by
      rw [Finsupp.mem_support_iff]
      change (↑(List.ofFn u) : Multiset A).count (u i) ≠ 0
      apply Multiset.count_ne_zero.mpr
      change u i ∈ List.ofFn u
      exact List.mem_ofFn.mpr ⟨i, rfl⟩
    let restrict (e : D ⁻¹' {μ}) (i : Fin m) : B :=
      ⟨e.val i, by
        have he : D e.val = μ := e.property
        exact (congrArg (fun v : A →₀ ℕ => e.val i ∈ v.support) he).mp (hs e.val i)⟩
    let E : (D ⁻¹' {μ}) ≃ {e : Fin m → B // D' e = ν} :=
      { toFun := fun e => ⟨restrict e, Finsupp.embDomain_injective j (by
          rw [hν, hmap]
          exact e.property)⟩
        invFun := fun e => ⟨j ∘ e.val, by
          change D (j ∘ e.val) = μ
          rw [← hmap, e.property, hν]⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun e => Subtype.ext (funext fun i => Subtype.ext rfl) }
    calc
      _ = ∑' e : (D ⁻¹' {μ}),
          ENNReal.ofReal ((∏ b ∈ μ.support, ((μ b).factorial : ℝ)) / (m.factorial : ℝ)) * f μ := by
        apply tsum_congr
        intro e
        have he : D e.val = μ := e.property
        change ENNReal.ofReal ((∏ b ∈ (D e.val).support, (((D e.val) b).factorial : ℝ)) /
          (m.factorial : ℝ)) * f (D e.val) = _
        rw [he]
      _ = ∑' e : {e : Fin m → B // D' e = ν},
          ENNReal.ofReal ((∏ b ∈ ν.support, ((ν b).factorial : ℝ)) / (m.factorial : ℝ)) * f μ := by
        rw [hprod]
        exact E.tsum_eq (fun _ =>
          ENNReal.ofReal ((∏ b ∈ μ.support, ((μ b).factorial : ℝ)) / (m.factorial : ℝ)) * f μ)
      _ = f μ := by
        rw [ENNReal.tsum_mul_right]
        let weight : (Fin m → B) → ℝ≥0∞ := fun _ =>
          ENNReal.ofReal ((∏ b ∈ ν.support, ((ν b).factorial : ℝ)) / (m.factorial : ℝ))
        change (∑' e : ↑{e : Fin m → B | D' e = ν}, weight e.val) * f μ = f μ
        rw [tsum_subtype]
        unfold weight
        rw [tsum_fintype]
        let g (e : Fin m → B) : ℝ := if D' e = ν then
          (∏ b ∈ ν.support, ((ν b).factorial : ℝ)) / (m.factorial : ℝ) else 0
        have hsum : (∑ e : Fin m → B, g e) = 1 :=
          sourceMultiplicity_factorial_sum ν hdeg
        have hnonneg (e : Fin m → B) (_ : e ∈ Finset.univ) : 0 ≤ g e := by
          unfold g
          split <;> positivity
        have hind (e : Fin m → B) :
            ({u | D' u = ν} : Set (Fin m → B)).indicator
              (fun _ => ENNReal.ofReal ((∏ b ∈ ν.support, ((ν b).factorial : ℝ)) /
                (m.factorial : ℝ))) e = ENNReal.ofReal (g e) := by
          by_cases he : D' e = ν <;> simp [g, he]
        simp_rw [hind]
        rw [← ENNReal.ofReal_sum_of_nonneg hnonneg, hsum, ENNReal.ofReal_one, one_mul]
  · rw [ite_eq_right hμ]
    let : IsEmpty (D ⁻¹' {μ}) := ⟨fun e => hμ ((congrArg (fun v : A →₀ ℕ =>
      v.sum (fun _ k => k)) (show D e.val = μ from e.property)).symm.trans (hD e.val))⟩
    exact tsum_empty

/-- Tuples with the same multiplicities are in one orbit of the
occurrence permutation group, including tuples with repeated labels. -/
theorem sourceMultiplicity_exists_perm {A : Type*} [DecidableEq A] {m : ℕ}
    (e e' : Fin m → A)
    (h : (↑(List.ofFn e) : Multiset A).toFinsupp = (↑(List.ofFn e') : Multiset A).toFinsupp) :
    ∃ σ : Equiv.Perm (Fin m), e' ∘ σ = e := by
  classical
  have hcard (v : Fin m → A) (b : A) :
      Fintype.card {i // v i = b} = (↑(List.ofFn v) : Multiset A).toFinsupp b := by
    rw [Fintype.card_subtype, toFinsupp_ofFn_eq_sum, Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply, Finset.sum_boole, Nat.cast_id]
  let E (b : A) : {i // e i = b} ≃ {i // e' i = b} :=
    Fintype.equivOfCardEq (by rw [hcard, hcard, h])
  exact ⟨Equiv.ofFiberEquiv E, funext fun i => Equiv.ofFiberEquiv_map E i⟩

end TiltedIsing.Impl.RG.P188
