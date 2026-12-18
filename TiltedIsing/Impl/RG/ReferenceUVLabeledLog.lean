-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

/-! # The square-free coefficient of the logarithmic series -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Classical MvPowerSeries

/-- The multi-index using each member of a finite set exactly once. -/
@[expose] noncomputable def referenceUV_labelIndex {V : Type*} (S : Finset V) : V →₀ ℕ :=
  Finsupp.onFinset S (fun i => if i ∈ S then 1 else 0)
    (fun i hi => by by_contra h; simp [h] at hi)

@[simp] theorem referenceUV_labelIndex_apply {V : Type*} (S : Finset V) (i : V) :
    referenceUV_labelIndex S i = if i ∈ S then 1 else 0 := rfl

/-- The nonconstant square-free part of the partition series. -/
@[expose] noncomputable def referenceUV_labeledIncrement {V A : Type*}
    [Fintype V] [CommRing A] (moment : Finset V → A) : MvPowerSeries V A :=
  ∑ S ∈ (Finset.univ : Finset V).powerset.erase ∅,
    monomial (referenceUV_labelIndex S) (moment S)

/-- The Taylor polynomial for the logarithm of one plus an increment. -/
@[expose] noncomputable def referenceUV_finiteLog {A : Type*} [CommRing A] [Algebra ℂ A]
    (m : ℕ) (x : A) : A :=
  ∑ r ∈ (Finset.range (m + 1)).erase 0, (((-1 : ℂ) ^ (r - 1)) / (r : ℂ)) • x ^ r

private theorem sum_labelIndex_eq_iff {V : Type*} [Fintype V] {r : ℕ}
    (blocks : Fin r → Finset V) :
    (∑ j, referenceUV_labelIndex (blocks j)) = referenceUV_labelIndex Finset.univ ↔
      ∀ i : V, ∃! j, i ∈ blocks j := by
  rw [Finsupp.ext_iff]
  simp only [Finsupp.finsetSum_apply, referenceUV_labelIndex_apply, Finset.mem_univ, ite_true]
  apply forall_congr'
  intro i
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_eq_one]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_, ?_⟩
    · have h : j ∈ Finset.univ.filter (fun k => i ∈ blocks k) := by rw [hj]; simp
      exact (Finset.mem_filter.mp h).2
    · intro k hk
      have h : k ∈ Finset.univ.filter (fun k => i ∈ blocks k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
      simpa [hj] using h
  · rintro ⟨j, hj, hu⟩
    exact ⟨j, by ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]; exact ⟨hu k, fun h => h ▸ hj⟩⟩

private noncomputable def labelBlocksEquiv (V : Type*) [Fintype V] (r : ℕ) :
    {blocks : Fin r → Finset V // (∀ j, blocks j ≠ ∅) ∧
      (∑ j, referenceUV_labelIndex (blocks j)) = referenceUV_labelIndex Finset.univ} ≃
    {f : V → Fin r // Function.Surjective f} where
  toFun blocks :=
    let h := (sum_labelIndex_eq_iff blocks.val).mp blocks.property.2
    ⟨fun i => (h i).choose, fun j => by
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr (blocks.property.1 j)
      exact ⟨i, ((h i).choose_spec.2 j hi).symm⟩⟩
  invFun f :=
    ⟨fun j => Finset.univ.filter fun i => f.val i = j,
      fun j => Finset.nonempty_iff_ne_empty.mp <| by
        obtain ⟨i, hi⟩ := f.property j
        exact ⟨i, by simp [hi]⟩,
      (sum_labelIndex_eq_iff _).mpr fun i => ⟨f.val i, by simp, by simp +contextual⟩⟩
  left_inv blocks := by
    apply Subtype.ext
    funext j
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    let h := (sum_labelIndex_eq_iff blocks.val).mp blocks.property.2 i
    change h.choose = j ↔ i ∈ blocks.val j
    exact ⟨fun hj => hj ▸ h.choose_spec.1, fun hi => (h.choose_spec.2 j hi).symm⟩
  right_inv f := by
    apply Subtype.ext
    funext i
    let B : Fin r → Finset V := fun j => Finset.univ.filter fun i => f.val i = j
    have h : ∃! j, i ∈ B j := ⟨f.val i, by simp [B], by simp +contextual [B]⟩
    change h.choose = f.val i
    exact (Finset.mem_filter.mp h.choose_spec.1).2.symm

/-- Ordered, nonempty blocks account for all contributions of the indicated power. -/
theorem referenceUV_labeledIncrement_coeff_pow {V A : Type*}
    [Fintype V] [CommRing A] (moment : Finset V → A) (r : ℕ) :
    coeff (referenceUV_labelIndex (Finset.univ : Finset V))
        (referenceUV_labeledIncrement moment ^ r) =
      ∑ f : V → Fin r, if Function.Surjective f then
        ∏ j, moment (Finset.univ.filter fun i => f i = j) else 0 := by
  let T := (Finset.univ : Finset V).powerset.erase ∅
  change coeff _ ((∑ S ∈ T, monomial (referenceUV_labelIndex S) (moment S)) ^ r) = _
  have hpow : (∑ S ∈ T, monomial (referenceUV_labelIndex S) (moment S)) ^ r =
      ∏ _ : Fin r, ∑ S ∈ T, monomial (referenceUV_labelIndex S) (moment S) := by
    simp [Finset.prod_const]
  rw [hpow, Finset.prod_sum, map_sum]
  simp only [MvPowerSeries.prod_monomial, coeff_monomial, Finset.sum_attach_univ, Finset.prod_attach_univ]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  let U := ((Finset.univ : Finset (Fin r)).pi (fun _ => T)).filter
    (fun b => referenceUV_labelIndex Finset.univ =
      ∑ j, referenceUV_labelIndex (b j (Finset.mem_univ j)))
  let W := (Finset.univ : Finset (V → Fin r)).filter Function.Surjective
  change ∑ b ∈ U, ∏ j, moment (b j (Finset.mem_univ j)) =
    ∑ f ∈ W, ∏ j, moment (Finset.univ.filter fun i => f i = j)
  have hU (b : U) : (∀ j, b.val j (Finset.mem_univ j) ≠ ∅) ∧
      (∑ j, referenceUV_labelIndex (b.val j (Finset.mem_univ j))) =
        referenceUV_labelIndex Finset.univ := by
    rcases Finset.mem_filter.mp b.property with ⟨hb, he⟩
    exact ⟨fun j => (Finset.mem_erase.mp (Finset.mem_pi.mp hb j (Finset.mem_univ j))).1, he.symm⟩
  let e := labelBlocksEquiv V r
  let toBlocks (b : U) :
      {blocks : Fin r → Finset V // (∀ j, blocks j ≠ ∅) ∧
        (∑ j, referenceUV_labelIndex (blocks j)) = referenceUV_labelIndex Finset.univ} :=
    ⟨fun j => b.val j (Finset.mem_univ j), hU b⟩
  rw [← Finset.sum_attach U]
  apply Finset.sum_bij (fun b _ => (e (toBlocks b)).val)
  · intro b _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e (toBlocks b)).property⟩
  · intro a _ b _ hab
    have h := congrArg Subtype.val (e.injective (Subtype.ext hab))
    apply Subtype.ext
    funext j hj
    exact congrFun h j
  · intro f hf
    let f' : {f : V → Fin r // Function.Surjective f} := ⟨f, (Finset.mem_filter.mp hf).2⟩
    let B := e.symm f'
    let b : U := ⟨fun j _ => B.val j, Finset.mem_filter.mpr
      ⟨Finset.mem_pi.mpr (fun j _ => Finset.mem_erase.mpr
        ⟨B.property.1 j, Finset.mem_powerset.mpr (Finset.subset_univ _)⟩), B.property.2.symm⟩⟩
    exact ⟨b, Finset.mem_attach _ _, congrArg Subtype.val (e.apply_symm_apply f')⟩
  · intro b _
    exact congrArg (fun a : Fin r → Finset V => ∏ j, moment (a j))
      (congrArg Subtype.val (e.symm_apply_apply (toBlocks b))).symm

/-- The full labeled coefficient of the finite log is the ordered-block
moment–cumulant polynomial. -/
theorem referenceUV_labeledLog_coeff {V A : Type*}
    [Fintype V] [CommRing A] [Algebra ℂ A] (moment : Finset V → A) :
    coeff (referenceUV_labelIndex (Finset.univ : Finset V))
      (referenceUV_finiteLog (Fintype.card V) (referenceUV_labeledIncrement moment)) =
      ∑ r ∈ (Finset.range (Fintype.card V + 1)).erase 0,
        (((-1 : ℂ) ^ (r - 1)) / (r : ℂ)) •
          ∑ f : V → Fin r, if Function.Surjective f then
            ∏ j, moment (Finset.univ.filter fun i => f i = j) else 0 := by
  simp only [referenceUV_finiteLog, map_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [LinearMap.map_smul_of_tower, referenceUV_labeledIncrement_coeff_pow]

end TiltedIsing.Impl.RG
