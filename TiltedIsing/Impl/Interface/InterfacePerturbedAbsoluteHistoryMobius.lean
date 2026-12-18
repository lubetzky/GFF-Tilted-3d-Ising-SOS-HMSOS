-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Data.Nat.Choose.Sum

/-! # Finite inversion for the interaction marks

The source's mark coefficient is the Boolean-lattice Möbius transform of the contact indicator
(the proof of Proposition 3.33 [`prop:interface-perturbed-absolute-history`]). This module proves the finite inversion identity without
any assumptions on the function being transformed. The model-specific localization and absolute
mark envelope are separate obligations. -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open scoped BigOperators

/-- The Boolean-lattice Möbius coefficient of a function at a finite set. -/
def interfacePerturbedMobiusCoefficient {α : Type*} [DecidableEq α]
    (f : Finset α → ℤ) (V : Finset α) : ℤ :=
  ∑ T ∈ V.powerset, (-1 : ℤ) ^ (V.card - T.card) * f T

private theorem interfacePerturbedMobius_insert_injective {α : Type*} [DecidableEq α]
    (s : Finset α) (a : α) (ha : a ∉ s) :
    Set.InjOn (insert a) (s.powerset : Set (Finset α)) := by
  intro u hu v hv huv
  ext x
  by_cases hxa : x = a
  · subst x
    have hau : a ∉ u := Finset.notMem_mono (Finset.mem_powerset.mp hu) ha
    have hav : a ∉ v := Finset.notMem_mono (Finset.mem_powerset.mp hv) ha
    simp [hau, hav]
  · have hx : x ∈ insert a u ↔ x ∈ insert a v := by rw [huv]
    simpa [Finset.mem_insert, hxa] using hx

/-- The powerset weight `2^|T|` sums to `3^|R|`. -/
theorem interfacePerturbedMobius_powerset_two_pow_eq_three_pow {α : Type*} [DecidableEq α]
    (R : Finset α) :
    (∑ T ∈ R.powerset, 2 ^ T.card) = 3 ^ R.card := by
  classical
  induction R using Finset.induction_on with
  | empty => simp
  | @insert a R ha ih =>
      have hdisj : Disjoint R.powerset (R.powerset.image (insert a)) := by
        refine Finset.disjoint_left.mpr ?_
        intro T hT hTimage
        obtain ⟨S, hS, hEq⟩ := Finset.mem_image.mp hTimage
        have haT : a ∈ insert a S := Finset.mem_insert_self a S
        have haT' : a ∈ T := hEq ▸ haT
        have haT'' : a ∉ T := Finset.notMem_mono (Finset.mem_powerset.mp hT) ha
        exact haT'' haT'
      rw [Finset.powerset_insert, Finset.sum_union hdisj,
        Finset.sum_image (interfacePerturbedMobius_insert_injective R a ha)]
      have hsecond :
          (∑ T ∈ R.powerset, 2 ^ (insert a T).card) =
            ∑ T ∈ R.powerset, 2 ^ T.card * 2 := by
        apply Finset.sum_congr rfl
        intro T hT
        have haT : a ∉ T := Finset.notMem_mono (Finset.mem_powerset.mp hT) ha
        rw [Finset.card_insert_of_notMem haT, pow_succ]
      rw [hsecond, ← Finset.sum_mul, ih, Finset.card_insert_of_notMem ha, pow_succ]
      ring

/-- A Boolean-valued contact function has Möbius coefficient magnitude at most `2^|V|`.
This is the term-count estimate used at §3.3.8 [`sec:interface-perturbed-absolute-history`]. -/
theorem interfacePerturbedMobiusCoefficient_natAbs_le_pow {α : Type*} [DecidableEq α]
    (f : Finset α → ℤ) (hf : ∀ T, f T = 0 ∨ f T = 1) (V : Finset α) :
    Int.natAbs (interfacePerturbedMobiusCoefficient f V) ≤ 2 ^ V.card := by
  classical
  unfold interfacePerturbedMobiusCoefficient
  calc
    Int.natAbs (∑ T ∈ V.powerset, (-1 : ℤ) ^ (V.card - T.card) * f T) ≤
        ∑ T ∈ V.powerset, Int.natAbs ((-1 : ℤ) ^ (V.card - T.card) * f T) :=
          Int.natAbs_sum_le _ _
    _ ≤ ∑ T ∈ V.powerset, 1 := by
          apply Finset.sum_le_sum
          intro T hT
          rcases hf T with hT0 | hT1
          · simp [hT0]
          · simp [hT1]
    _ = 2 ^ V.card := by simp [Finset.card_powerset]

/-- Once Möbius coefficients are localized to `R` and each satisfies the subset bound
`|D(V)| ≤ 2^|V|`, their total absolute sum is at most `3^|R|-1` (§3.3.8 [`sec:interface-perturbed-absolute-history`]). -/
theorem interfacePerturbedMobius_absSum_le_three_pow_sub_one {α : Type*} [DecidableEq α]
    (R : Finset α) (D : Finset α → ℤ)
    (hD : ∀ V ∈ R.powerset.erase ∅, Int.natAbs (D V) ≤ 2 ^ V.card) :
    (∑ V ∈ R.powerset.erase ∅, Int.natAbs (D V)) ≤ 3 ^ R.card - 1 := by
  classical
  have htotal := interfacePerturbedMobius_powerset_two_pow_eq_three_pow R
  have hbound :
      (∑ V ∈ R.powerset.erase ∅, Int.natAbs (D V)) ≤
        ∑ V ∈ R.powerset.erase ∅, 2 ^ V.card := by
    apply Finset.sum_le_sum
    intro V hV
    exact hD V hV
  have hremove := Finset.sum_erase_add R.powerset (fun V => 2 ^ V.card)
    (Finset.mem_powerset.mpr (Finset.empty_subset R))
  have hempty : 2 ^ (∅ : Finset α).card = 1 := by simp
  rw [hempty] at hremove
  rw [htotal] at hremove
  omega

/-- If a Boolean contact function is insensitive to every component outside a finite local set
`R`, its nonempty Möbius coefficients over a larger compatible set `X` have the same local
`3^|R|-1` envelope. This packages the support-localization step of the proof of Proposition 3.33 [`prop:interface-perturbed-absolute-history`] while leaving
the geometric estimate `|R| ≤ C m_X` to the expanded-footprint argument. -/
theorem interfacePerturbedMobius_absSum_le_three_pow_sub_one_of_localized
    {α : Type*} [DecidableEq α] (R X : Finset α) (D : Finset α → ℤ)
    (hRX : R ⊆ X)
    (hzero : ∀ V ∈ X.powerset.erase ∅, ¬ V ⊆ R → D V = 0)
    (hD : ∀ V ∈ R.powerset.erase ∅, Int.natAbs (D V) ≤ 2 ^ V.card) :
    (∑ V ∈ X.powerset.erase ∅, Int.natAbs (D V)) ≤ 3 ^ R.card - 1 := by
  classical
  have hsub : R.powerset.erase ∅ ⊆ X.powerset.erase ∅ := by
    intro V hV
    simp only [Finset.mem_erase, Finset.mem_powerset] at hV ⊢
    exact ⟨hV.1, hV.2.trans hRX⟩
  have hsum :
      (∑ V ∈ X.powerset.erase ∅, Int.natAbs (D V)) =
        ∑ V ∈ R.powerset.erase ∅, Int.natAbs (D V) := by
    symm
    apply Finset.sum_subset hsub
    intro V hV hnot
    have hnotSub : ¬ V ⊆ R := by
      intro hVR
      exact hnot (by
        simp only [Finset.mem_erase, Finset.mem_powerset]
        exact ⟨(Finset.mem_erase.mp hV).1, hVR⟩)
    simp [hzero V hV hnotSub]
  rw [hsum]
  exact interfacePerturbedMobius_absSum_le_three_pow_sub_one R D hD

/-- The sum of all Möbius coefficients indexed by subsets of `X` recovers `f X`. -/
theorem interfacePerturbedMobius_total_eq {α : Type*} [DecidableEq α]
    (f : Finset α → ℤ) (X : Finset α) :
    (∑ V ∈ X.powerset, interfacePerturbedMobiusCoefficient f V) = f X := by
  classical
  induction X using Finset.induction_on generalizing f with
  | empty => simp [interfacePerturbedMobiusCoefficient]
  | @insert a s ha ih =>
      have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
        refine Finset.disjoint_left.mpr ?_
        intro V hV hVimage
        obtain ⟨T, hT, hEq⟩ := Finset.mem_image.mp hVimage
        have haV : a ∈ insert a T := Finset.mem_insert_self a T
        have haV' : a ∈ V := hEq ▸ haV
        have haV'' : a ∉ V := Finset.notMem_mono (Finset.mem_powerset.mp hV) ha
        exact haV'' haV'
      rw [Finset.powerset_insert, Finset.sum_union hdisj]
      rw [Finset.sum_image (interfacePerturbedMobius_insert_injective s a ha)]
      rw [← Finset.sum_add_distrib]
      calc
        (∑ V ∈ s.powerset,
            (interfacePerturbedMobiusCoefficient f V +
              interfacePerturbedMobiusCoefficient f (insert a V))) =
          ∑ V ∈ s.powerset,
            interfacePerturbedMobiusCoefficient (fun T => f (insert a T)) V := by
              apply Finset.sum_congr rfl
              intro V hV
              have hsubset : V ⊆ s := Finset.mem_powerset.mp hV
              have haV : a ∉ V := Finset.notMem_mono hsubset ha
              let A : ℤ := ∑ T ∈ V.powerset,
                (-1 : ℤ) ^ ((insert a V).card - T.card) * f T
              let B : ℤ := ∑ T ∈ V.powerset,
                (-1 : ℤ) ^ (V.card - T.card) * f (insert a T)
              have hdisjV : Disjoint V.powerset (V.powerset.image (insert a)) := by
                refine Finset.disjoint_left.mpr ?_
                intro T hT hTimage
                obtain ⟨T', hT', hEq⟩ := Finset.mem_image.mp hTimage
                have haT : a ∈ insert a T' := Finset.mem_insert_self a T'
                have haT' : a ∈ T := hEq ▸ haT
                have haT'' : a ∉ T := Finset.notMem_mono (Finset.mem_powerset.mp hT) haV
                exact haT'' haT'
              have hinsert :
                  interfacePerturbedMobiusCoefficient f (insert a V) = A + B := by
                unfold interfacePerturbedMobiusCoefficient
                rw [Finset.powerset_insert, Finset.sum_union hdisjV,
                  Finset.sum_image (interfacePerturbedMobius_insert_injective V a haV)]
                have hsecond :
                    (∑ T ∈ V.powerset,
                      (-1 : ℤ) ^ ((insert a V).card - (insert a T).card) *
                        f (insert a T)) = B := by
                  dsimp [B]
                  apply Finset.sum_congr rfl
                  intro T hT
                  have hTV : T ⊆ V := Finset.mem_powerset.mp hT
                  have haT : a ∉ T := Finset.notMem_mono hTV haV
                  rw [Finset.card_insert_of_notMem haV, Finset.card_insert_of_notMem haT]
                  congr 2
                  omega
                rw [hsecond]
              have hcancel : A + interfacePerturbedMobiusCoefficient f V = 0 := by
                dsimp [A, interfacePerturbedMobiusCoefficient]
                rw [← Finset.sum_add_distrib]
                apply Finset.sum_eq_zero
                intro T hT
                have hTV : T ⊆ V := Finset.mem_powerset.mp hT
                have hcard : T.card ≤ V.card := Finset.card_le_card hTV
                have hpow : (insert a V).card - T.card = (V.card - T.card) + 1 := by
                  rw [Finset.card_insert_of_notMem haV]
                  omega
                rw [hpow, pow_succ]
                ring
              have hB : B =
                  interfacePerturbedMobiusCoefficient (fun T => f (insert a T)) V := by
                rfl
              rw [hinsert, hB]
              dsimp [A]
              omega
        _ = f (insert a s) := ih (fun T => f (insert a T))

/-- Removing the empty-set coefficient from finite inversion gives the source's nonempty-mark
identity `∑_{∅ ≠ V ⊆ X} D(V) = f(X)-f(∅)` (the proof of Proposition 3.33 [`prop:interface-perturbed-absolute-history`]). -/
theorem interfacePerturbedMobius_nonempty_eq {α : Type*} [DecidableEq α]
    (f : Finset α → ℤ) (X : Finset α) :
    (∑ V ∈ X.powerset.erase ∅, interfacePerturbedMobiusCoefficient f V) =
      f X - f ∅ := by
  classical
  have htotal := interfacePerturbedMobius_total_eq f X
  have hempty : interfacePerturbedMobiusCoefficient f ∅ = f ∅ := by
    simp [interfacePerturbedMobiusCoefficient]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_powerset.mpr (Finset.empty_subset X))] at htotal
  rw [hempty] at htotal
  omega

/-- A component that does not affect the contact predicate has zero coefficient in every mark
containing it. This is the abstract subset-pairing clause in the proof of Proposition 3.33 [`prop:interface-perturbed-absolute-history`]. -/
theorem interfacePerturbedMobiusCoefficient_eq_zero_of_irrelevant
    {α : Type*} [DecidableEq α] (f : Finset α → ℤ) (V : Finset α)
    (a : α) (ha : a ∈ V)
    (hinv : ∀ T ⊆ V.erase a, f (insert a T) = f T) :
    interfacePerturbedMobiusCoefficient f V = 0 := by
  classical
  have haV : a ∉ V.erase a := Finset.notMem_erase a V
  let S := V.erase a
  have hVS : V = insert a S := by
    dsimp [S]
    exact (Finset.insert_erase ha).symm
  rw [hVS]
  unfold interfacePerturbedMobiusCoefficient
  rw [Finset.powerset_insert S a]
  have hdisj : Disjoint S.powerset (S.powerset.image (insert a)) := by
    refine Finset.disjoint_left.mpr ?_
    intro T hT hTimage
    obtain ⟨T', hT', hEq⟩ := Finset.mem_image.mp hTimage
    have haT : a ∈ insert a T' := Finset.mem_insert_self a T'
    have haT' : a ∈ T := hEq ▸ haT
    have haT'' : a ∉ T := Finset.notMem_mono (Finset.mem_powerset.mp hT) haV
    exact haT'' haT'
  rw [Finset.sum_union hdisj,
    Finset.sum_image (interfacePerturbedMobius_insert_injective S a haV),
    ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro T hT
  have hTS : T ⊆ S := Finset.mem_powerset.mp hT
  have haT : a ∉ T := Finset.notMem_mono hTS haV
  have hcard : T.card ≤ S.card := Finset.card_le_card hTS
  have hcard₁ : (insert a S).card - T.card = (S.card - T.card) + 1 := by
    rw [Finset.card_insert_of_notMem haV]
    simp only [S] at hcard ⊢
    omega
  have hcard₂ : (insert a S).card - (insert a T).card = S.card - T.card := by
    rw [Finset.card_insert_of_notMem haV, Finset.card_insert_of_notMem haT]
    simp only [S] at hcard ⊢
    omega
  rw [hcard₁, hcard₂, pow_succ, hinv T hTS]
  ring

/-- Pairwise-disjoint nonempty changed-face sets that each touch a finite contact carrier can
involve at most one component per carrier face. This is the finite incidence argument used for
`|R_X| ≤ C m_X` in the proof of Proposition 3.33 [`prop:interface-perturbed-absolute-history`]. -/
theorem interfacePerturbedContactingComponents_card_le_contactCarrier
    {ι α : Type*} [DecidableEq ι] [DecidableEq α] [Nonempty α]
    (I : Finset ι) (changed : ι → Finset α) (carrier : Finset α)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (changed i) (changed j))
    (htouch : ∀ i ∈ I, (changed i ∩ carrier).Nonempty) :
    I.card ≤ carrier.card := by
  classical
  let pick : ι → α := fun i =>
    if hi : i ∈ I then Classical.choose (htouch i hi) else Classical.choice ‹Nonempty α›
  have hpick (i : ι) (hi : i ∈ I) : pick i ∈ changed i ∧ pick i ∈ carrier := by
    simp only [pick, dif_pos hi]
    exact Finset.mem_inter.mp (Classical.choose_spec (htouch i hi))
  apply Finset.card_le_card_of_injOn pick
  · intro i hi
    exact (hpick i hi).2
  · intro i hi j hj hij
    by_contra hne
    have hji : pick i ∈ changed j := by rw [hij]; exact (hpick j hj).1
    exact (Finset.disjoint_left.mp (hdisj i hi j hj hne))
      (hpick i hi).1 hji

/-- For a Boolean contact indicator, if adjoining any component outside `R` leaves the indicator
unchanged, all Möbius marks involving such components cancel. The remaining absolute coefficient
sum is bounded by `3^|R|-1` (the proof of Proposition 3.33 [`prop:interface-perturbed-absolute-history`]). -/
theorem interfacePerturbedMobius_absSum_le_three_pow_sub_one_of_irrelevantOutside
    {α : Type*} [DecidableEq α] (R X : Finset α) (f : Finset α → ℤ)
    (hRX : R ⊆ X)
    (hf : ∀ T, f T = 0 ∨ f T = 1)
    (hinv : ∀ a ∈ X, a ∉ R → ∀ T ⊆ X.erase a, f (insert a T) = f T) :
    (∑ V ∈ X.powerset.erase ∅,
      Int.natAbs (interfacePerturbedMobiusCoefficient f V)) ≤ 3 ^ R.card - 1 := by
  classical
  have hzero : ∀ V ∈ X.powerset.erase ∅,
      ¬ V ⊆ R → interfacePerturbedMobiusCoefficient f V = 0 := by
    intro V hV hnot
    obtain ⟨a, haV, haR⟩ := Finset.not_subset.mp hnot
    have hVX : V ⊆ X := Finset.mem_powerset.mp (Finset.mem_erase.mp hV).2
    apply interfacePerturbedMobiusCoefficient_eq_zero_of_irrelevant f V a haV
    intro T hTV
    apply hinv a (hVX haV) haR T
    intro x hx
    have hx' := hTV hx
    exact Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp hx').1, hVX (Finset.mem_erase.mp hx').2⟩
  have hD : ∀ V ∈ R.powerset.erase ∅,
      Int.natAbs (interfacePerturbedMobiusCoefficient f V) ≤ 2 ^ V.card := by
    intro V hV
    exact interfacePerturbedMobiusCoefficient_natAbs_le_pow f hf V
  exact interfacePerturbedMobius_absSum_le_three_pow_sub_one_of_localized
    R X (interfacePerturbedMobiusCoefficient f) hRX hzero hD

end TiltedIsing.Impl.Interface
end

/-!
## Finite Boolean-lattice inversion

```lean
theorem interfacePerturbedMobius_nonempty_eq {α : Type*} [DecidableEq α]
    (f : Finset α → ℤ) (X : Finset α) :
    (∑ V ∈ X.powerset.erase ∅, interfacePerturbedMobiusCoefficient f V) =
      f X - f ∅
```

- Function and finite family: `f` is the Boolean-lattice function and `X` is the finite family
  of expanded components.
- Coefficient: `interfacePerturbedMobiusCoefficient f V` is exactly the alternating subset sum
  from the proof of Proposition 3.33 [`prop:interface-perturbed-absolute-history`].
- Nonempty subsets: `X.powerset.erase ∅` encodes `V ≠ ∅` and `V ⊆ X`.
- Difference of endpoint values: the conclusion is `f X - f ∅`, as in the proof of Proposition 3.33 [`prop:interface-perturbed-absolute-history`].
- This is the finite inversion clause only. Exponentiation, contact-label summability, mark
  envelopes, and history regrouping are not included.
- `interfacePerturbedMobiusCoefficient_eq_zero_of_irrelevant` states the cancellation clause: if
  inserting `a` does not change `f` on every subset of `V \ {a}`, the coefficient vanishes.
- `interfacePerturbedMobius_absSum_le_three_pow_sub_one` sums the elementary `2^|V|` bound over
  nonempty subsets and gives the source's `3^|R|-1` envelope after support localization.
- `interfacePerturbedMobiusCoefficient_natAbs_le_pow` derives `|D(V)| ≤ 2^|V|` when the contact
  predicate is Boolean valued, as it is in the source.
- `interfacePerturbedMobius_absSum_le_three_pow_sub_one_of_localized` combines the subset-pairing
  cancellation with the Boolean coefficient estimate to localize the absolute sum to `R`.
- `interfacePerturbedContactingComponents_card_le_contactCarrier` proves the disjoint-incidence
  count used to bound the number of contact components by the carrier size.
- `interfacePerturbedMobius_absSum_le_three_pow_sub_one_of_irrelevantOutside` derives the local
  coefficient envelope directly from Boolean-valuedness and subset-pairing invariance outside R.
-/

/-!
### `interfacePerturbedContactingComponents_card_le_contactCarrier`

```lean
theorem interfacePerturbedContactingComponents_card_le_contactCarrier
    {ι α : Type*} [DecidableEq ι] [DecidableEq α] [Nonempty α]
    (I : Finset ι) (changed : ι → Finset α) (carrier : Finset α)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (changed i) (changed j))
    (htouch : ∀ i ∈ I, (changed i ∩ carrier).Nonempty) :
    I.card ≤ carrier.card
```

- Contact-component family and changed faces: `I` and `changed`.
- Disjoint changed-face condition: `hdisj`, corresponding to the disjoint face allocation from
  Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`].
- Contact-carrier condition: `htouch`, corresponding to the definition of `R_X` in the proof of Proposition 3.33 [`prop:interface-perturbed-absolute-history`].
- Conclusion: the count of components in `R_X` is at most the carrier cardinality. Combined with
  the source mass bound `|N_X| ≤ C₀ m_X`, this gives `|R_X| ≤ C₀m_X`.
- The extra typeclass `[Nonempty α]` is satisfied by the ambient plaquette type.
-/

/-!
### `interfacePerturbedMobius_absSum_le_three_pow_sub_one_of_irrelevantOutside`

```lean
theorem interfacePerturbedMobius_absSum_le_three_pow_sub_one_of_irrelevantOutside
    {α : Type*} [DecidableEq α] (R X : Finset α) (f : Finset α → ℤ)
    (hRX : R ⊆ X)
    (hf : ∀ T, f T = 0 ∨ f T = 1)
    (hinv : ∀ a ∈ X, a ∉ R → ∀ T ⊆ X.erase a, f (insert a T) = f T) :
    (∑ V ∈ X.powerset.erase ∅,
      Int.natAbs (interfacePerturbedMobiusCoefficient f V)) ≤ 3 ^ R.card - 1
```

- Full component family and local contact set: `X` and `R` with `hRX : R ⊆ X`.
- Boolean contact indicator: `hf` states each subset value is zero or one.
- Irrelevant-component clause: `hinv` says inserting any component outside `R` leaves the contact value unchanged; subset pairing then makes its Möbius coefficients vanish.
- Conclusion: the absolute sum over all nonempty marks is bounded by `3^|R|-1`.
- Source: the proof of Proposition 3.33 [`prop:interface-perturbed-absolute-history`].
-/
