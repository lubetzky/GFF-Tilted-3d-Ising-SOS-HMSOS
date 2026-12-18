-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourCollectionDeletion
import Mathlib.Tactic

/-! # Product factorization for separated finite contour gases

The finite hard-core gas factors over disjoint allowed type sets when every cross pair is
compatible.  This is the algebraic product-law step used in the mixing proof
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).
-/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising.ContourGas

open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

private theorem finiteGasAllowedFamilyFinite {G : ContourGasCarrier}
    (C : Finset G.Carrier) : Finite (GasAllowedFamily (G := G) (C : Set G.Carrier)) := by
  let f : GasAllowedFamily (G := G) (C : Set G.Carrier) → C.powerset := fun F =>
    ⟨F.val.val, Finset.mem_powerset.mpr F.property⟩
  have hf : Function.Injective f := by
    intro F H h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun X : C.powerset => X.val) h
  exact Finite.of_injective f hf

/-- Split a compatible family on a disjoint union into its two restrictions. -/
@[expose] def splitGasFamily {G : ContourGasCarrier}
    (S T : Finset G.Carrier) (hST : Disjoint S T)
    (hcross : ∀ a ∈ S, ∀ b ∈ T, Compatible G a b) :
    GasAllowedFamily (G := G) ((S ∪ T : Finset G.Carrier) : Set G.Carrier) ≃
      GasAllowedFamily (G := G) (S : Set G.Carrier) ×
        GasAllowedFamily (G := G) (T : Set G.Carrier) where
  toFun F := by
    let left : Finset G.Carrier := F.val.val.filter (fun a => a ∈ S)
    let right : Finset G.Carrier := F.val.val.filter (fun a => a ∈ T)
    have hleft : left ⊆ S := by
      intro a ha
      exact (Finset.mem_filter.mp ha).2
    have hright : right ⊆ T := by
      intro a ha
      exact (Finset.mem_filter.mp ha).2
    have hleftFam : (left : Set G.Carrier).Pairwise (Compatible G) :=
      F.val.property.mono (by
        intro a ha
        exact (Finset.mem_filter.mp ha).1)
    have hrightFam : (right : Set G.Carrier).Pairwise (Compatible G) :=
      F.val.property.mono (by
        intro a ha
        exact (Finset.mem_filter.mp ha).1)
    exact (⟨⟨left, hleftFam⟩, hleft⟩, ⟨⟨right, hrightFam⟩, hright⟩)
  invFun P := by
    let left := P.1.val.val
    let right := P.2.val.val
    let joined := left ∪ right
    have hpair : (joined : Set G.Carrier).Pairwise (Compatible G) := by
      intro a ha b hb hab
      rcases Finset.mem_union.mp ha with ha | ha
      · rcases Finset.mem_union.mp hb with hb | hb
        · exact P.1.val.property ha hb hab
        · exact hcross a (P.1.property ha) b (P.2.property hb)
      · rcases Finset.mem_union.mp hb with hb | hb
        · exact compatible_symm (hcross b (P.1.property hb) a (P.2.property ha))
        · exact P.2.val.property ha hb hab
    have hsub : joined ⊆ S ∪ T := by
      intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact Finset.mem_union.mpr (Or.inl (P.1.property ha))
      · exact Finset.mem_union.mpr (Or.inr (P.2.property ha))
    exact ⟨⟨joined, hpair⟩, hsub⟩
  left_inv F := by
    apply Subtype.ext
    apply Subtype.ext
    ext a
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨ha, _⟩ | ⟨ha, _⟩)
      · exact ha
      · exact ha
    · intro ha
      rcases Finset.mem_union.mp (F.property ha) with hs | ht
      · exact Or.inl ⟨ha, hs⟩
      · exact Or.inr ⟨ha, ht⟩
  right_inv P := by
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      ext a
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨ha | ha, hs⟩
        · exact ha
        · exact False.elim ((Finset.disjoint_left.mp hST hs) (P.2.property ha))
      · intro ha
        exact ⟨Or.inl ha, P.1.property ha⟩
    · apply Subtype.ext
      apply Subtype.ext
      ext a
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨ha | ha, ht⟩
        · exact False.elim ((Finset.disjoint_left.mp hST (P.1.property ha)) ht)
        · exact ha
      · intro ha
        exact ⟨Or.inr ha, P.2.property ha⟩

/- Statement — `splitGasFamily` (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
@[expose] def splitGasFamily {G : ContourGasCarrier}
    (S T : Finset G.Carrier) (hST : Disjoint S T)
    (hcross : ∀ a ∈ S, ∀ b ∈ T, Compatible G a b) :
    GasAllowedFamily (G := G) ((S ∪ T : Finset G.Carrier) : Set G.Carrier) ≃
      GasAllowedFamily (G := G) (S : Set G.Carrier) ×
        GasAllowedFamily (G := G) (T : Set G.Carrier)
```

- Source’s first restricted contour gas: the left `GasAllowedFamily` on `S`.
- Source’s second restricted contour gas: the right `GasAllowedFamily` on `T`.
- Disjoint support classes: `hST`.
- No mutual incompatibilities: `hcross`.
- Every compatible family on the union splits uniquely: the equivalence.
-/

private theorem splitGasFamily_partition_mul {G : ContourGasCarrier}
    (S T : Finset G.Carrier) (hST : Disjoint S T)
    (hcross : ∀ a ∈ S, ∀ b ∈ T, Compatible G a b)
    (z : G.Carrier → NNReal) :
    partition z ((S ∪ T : Finset G.Carrier) : Set G.Carrier) =
      partition z (S : Set G.Carrier) * partition z (T : Set G.Carrier) := by
  classical
  let e := splitGasFamily S T hST hcross
  letI : Finite (GasAllowedFamily (G := G) ((S ∪ T : Finset G.Carrier) : Set G.Carrier)) :=
    finiteGasAllowedFamilyFinite (S ∪ T)
  letI : Fintype (GasAllowedFamily (G := G) ((S ∪ T : Finset G.Carrier) : Set G.Carrier)) :=
    Fintype.ofFinite _
  letI : Finite (GasAllowedFamily (G := G) (S : Set G.Carrier)) :=
    finiteGasAllowedFamilyFinite S
  letI : Fintype (GasAllowedFamily (G := G) (S : Set G.Carrier)) := Fintype.ofFinite _
  letI : Finite (GasAllowedFamily (G := G) (T : Set G.Carrier)) :=
    finiteGasAllowedFamilyFinite T
  letI : Fintype (GasAllowedFamily (G := G) (T : Set G.Carrier)) := Fintype.ofFinite _
  have hweight (P : GasAllowedFamily (G := G) (S : Set G.Carrier) ×
      GasAllowedFamily (G := G) (T : Set G.Carrier)) :
      familyWeight G z (e.symm P).val =
        familyWeight G z P.1.val * familyWeight G z P.2.val := by
    let left := P.1.val.val
    let right := P.2.val.val
    have hdis : Disjoint left right := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      exact (Finset.disjoint_left.mp hST (P.1.property ha) (P.2.property hb))
    change (∏ a ∈ left ∪ right, (z a : ENNReal)) =
      (∏ a ∈ left, (z a : ENNReal)) * (∏ a ∈ right, (z a : ENNReal))
    rw [Finset.prod_union hdis]
  have hsum : (∑ F : GasAllowedFamily (G := G)
      ((S ∪ T : Finset G.Carrier) : Set G.Carrier), familyWeight G z F.val) =
      ∑ P : GasAllowedFamily (G := G) (S : Set G.Carrier) ×
        GasAllowedFamily (G := G) (T : Set G.Carrier),
        familyWeight G z (e.symm P).val := by
    exact Fintype.sum_equiv e _ _ (by intro F; simp [e])
  unfold partition
  rw [tsum_fintype, tsum_fintype, tsum_fintype]
  rw [hsum]
  simp_rw [hweight]
  simp only [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- For disjoint mutually compatible type sets, the normalized gas on their union has the
pointwise product law after splitting each sampled family. -/
theorem splitGasFamily_lawPMF_apply {G : ContourGasCarrier}
    (S T : Finset G.Carrier) (hST : Disjoint S T)
    (hcross : ∀ a ∈ S, ∀ b ∈ T, Compatible G a b)
    (z : G.Carrier → NNReal)
    (A : GasAllowedFamily (G := G) (S : Set G.Carrier))
    (B : GasAllowedFamily (G := G) (T : Set G.Carrier)) :
    lawPMF (finiteLaw z (S ∪ T)) ((splitGasFamily S T hST hcross).symm (A, B)) =
      lawPMF (finiteLaw z S) A * lawPMF (finiteLaw z T) B := by
  classical
  rw [lawPMF_apply, lawPMF_apply, lawPMF_apply,
    splitGasFamily_partition_mul S T hST hcross z]
  have hweight : familyWeight G z
      ((splitGasFamily S T hST hcross).symm (A, B)).val =
        familyWeight G z A.val * familyWeight G z B.val := by
    let left := A.val.val
    let right := B.val.val
    have hdis : Disjoint left right := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      exact (Finset.disjoint_left.mp hST (A.property ha) (B.property hb))
    change (∏ a ∈ left ∪ right, (z a : ENNReal)) =
      (∏ a ∈ left, (z a : ENNReal)) * (∏ a ∈ right, (z a : ENNReal))
    rw [Finset.prod_union hdis]
  have hpartS0 : partition z (S : Set G.Carrier) ≠ 0 := partition_ne_zero z _
  have hpartT0 : partition z (T : Set G.Carrier) ≠ 0 := partition_ne_zero z _
  have hinv : (partition z (S : Set G.Carrier) *
      partition z (T : Set G.Carrier))⁻¹ =
      (partition z (S : Set G.Carrier))⁻¹ *
        (partition z (T : Set G.Carrier))⁻¹ :=
    ENNReal.mul_inv (Or.inl hpartS0) (Or.inr hpartT0)
  rw [hweight, hinv]
  simp [ENNReal.mul_inv, mul_assoc, mul_left_comm, mul_comm]

/-- Expectations of observables confined to opposite classes factor under the union gas. -/
theorem splitGasFamily_expectation_mul {G : ContourGasCarrier}
    (S T : Finset G.Carrier) (hST : Disjoint S T)
    (hcross : ∀ a ∈ S, ∀ b ∈ T, Compatible G a b)
    (z : G.Carrier → NNReal) (f g : Finset G.Carrier → ℝ)
    (hf : ∀ (X : Finset G.Carrier), X ⊆ S →
      ∀ (Y : Finset G.Carrier), Y ⊆ T → f (X ∪ Y) = f X)
    (hg : ∀ (X : Finset G.Carrier), X ⊆ S →
      ∀ (Y : Finset G.Carrier), Y ⊆ T → g (X ∪ Y) = g Y) :
    expectation (finiteLaw z (S ∪ T)) (fun X => f X * g X) =
      expectation (finiteLaw z S) f * expectation (finiteLaw z T) g := by
  classical
  let e := splitGasFamily S T hST hcross
  let π := finiteLaw z (S ∪ T)
  let πS := finiteLaw z S
  let πT := finiteLaw z T
  letI : Finite (GasAllowedFamily (G := G) ((S ∪ T : Finset G.Carrier) : Set G.Carrier)) :=
    finiteGasAllowedFamilyFinite (S ∪ T)
  letI : Fintype (GasAllowedFamily (G := G) ((S ∪ T : Finset G.Carrier) : Set G.Carrier)) :=
    Fintype.ofFinite _
  letI : Finite (GasAllowedFamily (G := G) (S : Set G.Carrier)) :=
    finiteGasAllowedFamilyFinite S
  letI : Fintype (GasAllowedFamily (G := G) (S : Set G.Carrier)) := Fintype.ofFinite _
  letI : Finite (GasAllowedFamily (G := G) (T : Set G.Carrier)) :=
    finiteGasAllowedFamilyFinite T
  letI : Fintype (GasAllowedFamily (G := G) (T : Set G.Carrier)) := Fintype.ofFinite _
  have hprob (P : GasAllowedFamily (G := G) (S : Set G.Carrier) ×
      GasAllowedFamily (G := G) (T : Set G.Carrier)) :
      probability π (e.symm P) = probability πS P.1 * probability πT P.2 := by
    have hmass : lawPMF (finiteLaw z (S ∪ T)) (e.symm P) =
        lawPMF (finiteLaw z S) P.1 * lawPMF (finiteLaw z T) P.2 := by
      simpa [e] using splitGasFamily_lawPMF_apply S T hST hcross z P.1 P.2
    have hreal := congrArg ENNReal.toReal hmass
    simpa [probability, π, πS, πT, ENNReal.toReal_mul] using hreal
  have hunion (P : GasAllowedFamily (G := G) (S : Set G.Carrier) ×
      GasAllowedFamily (G := G) (T : Set G.Carrier)) :
      (e.symm P).val.val = P.1.val.val ∪ P.2.val.val := by
    apply Finset.ext
    intro a
    simp [e, splitGasFamily]
  unfold expectation
  rw [tsum_fintype, tsum_fintype, tsum_fintype]
  calc
    (∑ F : GasAllowedFamily (G := G) ((S ∪ T : Finset G.Carrier) : Set G.Carrier),
        probability π F * (f F.val.val * g F.val.val)) =
      ∑ P : GasAllowedFamily (G := G) (S : Set G.Carrier) ×
        GasAllowedFamily (G := G) (T : Set G.Carrier),
        probability π (e.symm P) *
          (f (e.symm P).val.val * g (e.symm P).val.val) := by
      exact Fintype.sum_equiv e _ _ (by intro F; simp [e])
    _ = ∑ P : GasAllowedFamily (G := G) (S : Set G.Carrier) ×
        GasAllowedFamily (G := G) (T : Set G.Carrier),
        (probability πS P.1 * f P.1.val.val) *
          (probability πT P.2 * g P.2.val.val) := by
      apply Finset.sum_congr rfl
      intro P hP
      rw [hprob P, hunion P,
        hf P.1.val.val P.1.property P.2.val.val P.2.property,
        hg P.1.val.val P.1.property P.2.val.val P.2.property]
      ring
    _ = (∑ A : GasAllowedFamily (G := G) (S : Set G.Carrier),
        probability πS A * f A.val.val) *
      (∑ B : GasAllowedFamily (G := G) (T : Set G.Carrier),
        probability πT B * g B.val.val) := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]

/-- The product PMF of two independent finite gas samples. -/
@[expose] def independentPMF {α β : Type*} (p : PMF α) (q : PMF β) : PMF (α × β) :=
  p.bind fun a => q.map fun b => (a, b)

@[simp] theorem independentPMF_apply {α β : Type*} (p : PMF α) (q : PMF β)
    (a : α) (b : β) : independentPMF p q (a, b) = p a * q b := by
  simp only [independentPMF, PMF.bind_apply, PMF.map_apply, Prod.mk.injEq]
  have hinner (x : α) :
      (∑' y : β, if a = x ∧ b = y then q y else 0) = if a = x then q b else 0 := by
    by_cases hax : a = x
    · subst x
      have hsum : (∑' y : β, if b = y then q y else 0) = q b := by
        rw [tsum_eq_single b]
        · simp
        · intro y hy
          simp [Ne.symm hy]
      simpa using hsum
    · simp [hax]
  calc
    _ = ∑' x : α, p x * (if a = x then q b else 0) := by
      congr 1
      funext x
      rw [hinner x]
    _ = p a * q b := by
      rw [tsum_eq_single a]
      · simp
      · intro x hx
        simp [Ne.symm hx]

/- Statement — `splitGasFamily_lawPMF_apply` (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem splitGasFamily_lawPMF_apply {G : ContourGasCarrier}
    (S T : Finset G.Carrier) (hST : Disjoint S T)
    (hcross : ∀ a ∈ S, ∀ b ∈ T, Compatible G a b)
    (z : G.Carrier → NNReal)
    (A : GasAllowedFamily (G := G) (S : Set G.Carrier))
    (B : GasAllowedFamily (G := G) (T : Set G.Carrier)) :
    lawPMF (finiteLaw z (S ∪ T)) ((splitGasFamily S T hST hcross).symm (A, B)) =
      lawPMF (finiteLaw z S) A * lawPMF (finiteLaw z T) B
```

- The two local contour gases are the pointwise factors on `S` and `T`.
- Mutual compatibility is `hcross`; disjointness is `hST`.
- `splitGasFamily` identifies every union-gas configuration with its unique local pair.
- The conclusion is exact product probabilities for every pair of allowed configurations.
-/

/- Statement — `independentPMF_apply` (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
@[simp] theorem independentPMF_apply {α β : Type*} (p : PMF α) (q : PMF β)
    (a : α) (b : β) : independentPMF p q (a, b) = p a * q b
```

- The laws `p` and `q` describe the two independent local gas samples.
- Their joint point mass at `(a, b)` is the product of the local point masses.
-/

/- Statement — `splitGasFamily_expectation_mul` (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem splitGasFamily_expectation_mul {G : ContourGasCarrier}
    (S T : Finset G.Carrier) (hST : Disjoint S T)
    (hcross : ∀ a ∈ S, ∀ b ∈ T, Compatible G a b)
    (z : G.Carrier → NNReal) (f g : Finset G.Carrier → ℝ)
    (hf : ∀ (X : Finset G.Carrier), X ⊆ S →
      ∀ (Y : Finset G.Carrier), Y ⊆ T → f (X ∪ Y) = f X)
    (hg : ∀ (X : Finset G.Carrier), X ⊆ S →
      ∀ (Y : Finset G.Carrier), Y ⊆ T → g (X ∪ Y) = g Y) :
    expectation (finiteLaw z (S ∪ T)) (fun X => f X * g X) =
      expectation (finiteLaw z S) f * expectation (finiteLaw z T) g
```

- `S`, `T`, `hST`, and `hcross` specify disjoint, mutually compatible contour classes.
- `f` and `g` depend only on the first and second class, respectively.
- The union gas expectation of their product factors exactly.
-/

end TiltedIsing.Impl.Ising.ContourGas
end
