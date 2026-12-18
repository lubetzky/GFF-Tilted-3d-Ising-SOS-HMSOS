-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitDisplacementDecoder
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPlanarKernelStatement

/-! # Rigidity ingredients for anchoring admissible common-list classes

§6.3.1 [`sec:hmsos-reconstruction`]; the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. Charge is strictly ordered on ended
fibers: pointwise order and equality of charges force equality of fibers.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- Ended Boolean fibers of equal charge cannot be strictly ordered.
The proof uses the two finite charge sets, without a signed infinite sum. -/
theorem hmsosFiber_eq_of_le_of_charge_eq
    (ω ν : ℤ → Bool) (hω : HasEnds ω) (hν : HasEnds ν)
    (hle : ∀ k, ω k ≤ ν k) (hq : charge ω = charge ν) : ω = ν := by
  let A (f : ℤ → Bool) : Set ℤ := {k | 0 ≤ k ∧ f k = true}
  let B (f : ℤ → Bool) : Set ℤ := {k | k < 0 ∧ f k = false}
  have hAf (f : ℤ → Bool) (hf : HasEnds f) : (A f).Finite := by
    obtain ⟨R, hR⟩ := hf.2
    apply (Set.finite_Ico 0 R).subset
    rintro k ⟨hk, hv⟩
    exact ⟨hk, by by_contra hn; have := hR k (by omega); simp_all⟩
  have hBf (f : ℤ → Bool) (hf : HasEnds f) : (B f).Finite := by
    obtain ⟨L, hL⟩ := hf.1
    apply (Set.finite_Ico L 0).subset
    rintro k ⟨hk, hv⟩
    exact ⟨by by_contra hn; have := hL k (by omega); simp_all, hk⟩
  have hA : A ω ⊆ A ν := by
    rintro k ⟨hk, hv⟩
    exact ⟨hk, le_antisymm le_top (hv ▸ hle k)⟩
  have hB : B ν ⊆ B ω := by
    rintro k ⟨hk, hv⟩
    exact ⟨hk, le_antisymm (hv ▸ hle k) bot_le⟩
  have hAn := Set.ncard_le_ncard hA (hAf ν hν)
  have hBn := Set.ncard_le_ncard hB (hBf ω hω)
  change (A ω).ncard - ((B ω).ncard : ℤ) =
    (A ν).ncard - ((B ν).ncard : ℤ) at hq
  have hAe : A ω = A ν := Set.eq_of_subset_of_ncard_le hA (by omega) (hAf ν hν)
  have hBe : B ν = B ω := Set.eq_of_subset_of_ncard_le hB (by omega) (hBf ω hω)
  funext k
  by_cases hk : 0 ≤ k
  · have hm : k ∈ A ω ↔ k ∈ A ν := by rw [hAe]
    have he : ω k = true ↔ ν k = true := by simpa only [A, Set.mem_setOf_eq, hk, true_and] using hm
    cases h₁ : ω k <;> cases h₂ : ν k <;> simp_all
  · have hm : k ∈ B ν ↔ k ∈ B ω := by rw [hBe]
    have he : ν k = false ↔ ω k = false := by
      simpa only [B, Set.mem_setOf_eq, show k < 0 by omega, true_and] using hm
    cases h₁ : ω k <;> cases h₂ : ν k <;> simp_all

/-- Every nonempty admissible mark removes an occupied reference cube.
Pure additions would strictly increase a sorting charge. -/
theorem hmsosPlanarMark_has_removed_cube
    (φ : PlanarFootprintReference) (d : HmsosPlanarDefectMark)
    (hd : HmsosPlanarMarkAdmissible φ d) :
    ∃ c ∈ d.2, φ.spin c = true := by
  by_contra hn
  have hfalse : ∀ c ∈ d.2, φ.spin c = false := by
    intro c hc
    cases hv : φ.spin c
    · rfl
    · exact (hn ⟨c, hc, hv⟩).elim
  have horder (c : Cube) : φ.spin c ≤ hmsosPlanarMarkedSpin φ d c := by
    by_cases hc : c ∈ d.2
    · simp [hmsosPlanarMarkedSpin, hc, hfalse c hc]
    · simp [hmsosPlanarMarkedSpin, hc]
  have heq : φ.spin = hmsosPlanarMarkedSpin φ d := by
    funext c
    have he := tetris_preserves_charge 2 (hmsosPlanarMarkedSpin φ d)
      (fun q => hd.2.2.2.1.1 (q.1, q.2.1)) c
    rw [hd.2.2.2.2.2] at he
    have hf := hmsosFiber_eq_of_le_of_charge_eq
      (fiber 2 φ.spin c) (fiber 2 (hmsosPlanarMarkedSpin φ d) c)
      (φ.ends 2 c) (hd.2.2.2.1.1 (c.1, c.2.1))
      (fun k => horder (setCubeCoord c 2 k)) he
    exact congrFun hf c.2.2
  obtain ⟨x, hx⟩ := hd.1
  rw [← hd.2.2.1] at hx
  obtain ⟨c, hc, _⟩ := Finset.mem_image.mp hx
  have h := congrFun heq c
  rw [hmsosPlanarMarkedSpin, if_pos hc, hfalse c hc] at h
  cases h

/-- Coordinatewise order of cubes reverses the reference spin order. -/
theorem hmsosPlanarReference_antitone_cube (φ : PlanarFootprintReference) :
    Antitone φ.spin := by
  intro a b hab
  have h₀ : Antitone (fun x : ℤ => φ.spin (x, b.2.1, b.2.2)) :=
    antitone_int_of_succ_le (fun x => hmsosPlanarReference_antitone φ 0 (x, b.2.1, b.2.2))
  have h₁ : Antitone (fun x : ℤ => φ.spin (a.1, x, b.2.2)) :=
    antitone_int_of_succ_le (fun x => hmsosPlanarReference_antitone φ 1 (a.1, x, b.2.2))
  have h₂ : Antitone (fun x : ℤ => φ.spin (a.1, a.2.1, x)) :=
    antitone_int_of_succ_le (fun x => hmsosPlanarReference_antitone φ 2 (a.1, a.2.1, x))
  exact (h₀ hab.1).trans ((h₁ hab.2.1).trans (h₂ hab.2.2))

/-- A positive common diagonal shift of a nonempty admissible mark
cannot still be admissible over the same reference. A removed cube and
the topmost change in its retained graph column give a contradiction. -/
theorem hmsosPlanarMarkShift_not_admissible_of_pos
    (φ : PlanarFootprintReference) (d : HmsosPlanarDefectMark)
    (hd : HmsosPlanarMarkAdmissible φ d) (k : ℤ) (hk : 0 < k) :
    ¬ HmsosPlanarMarkAdmissible φ (hmsosPlanarMarkShift k d) := by
  intro hs
  obtain ⟨c, hc, hφc⟩ := hmsosPlanarMark_has_removed_cube φ d hd
  let S := d.2.filter fun p => p.1 = c.1 ∧ p.2.2 = c.2.2
  let F := S.image (fun p => p.2.1)
  have hcF : c.2.1 ∈ F := Finset.mem_image.mpr ⟨c, by simp [S, hc], rfl⟩
  have hF : F.Nonempty := ⟨_, hcF⟩
  let m := F.max' hF
  have hcm : c.2.1 ≤ m := Finset.le_max' F _ hcF
  have hmF : m ∈ F := Finset.max'_mem _ _
  obtain ⟨p, hp, hpm⟩ := Finset.mem_image.mp hmF
  have hp' := Finset.mem_filter.mp hp
  have hpEq : p = (c.1, m, c.2.2) := by
    exact Prod.ext hp'.2.1 (Prod.ext hpm hp'.2.2)
  have htop : (c.1, m, c.2.2) ∈ d.2 := by simpa [hpEq] using hp'.1
  have hanti : Antitone (fun z : ℤ => hmsosPlanarMarkedSpin φ d (c.1, z, c.2.2)) :=
    antitone_int_of_succ_le (fun z => hd.2.2.2.2.1.2 (c.1, z, c.2.2))
  have hstateC : hmsosPlanarMarkedSpin φ d c = false := by
    rw [hmsosPlanarMarkedSpin, if_pos hc, hφc]
    rfl
  have hstateTop : hmsosPlanarMarkedSpin φ d (c.1, m, c.2.2) = false := by
    exact le_antisymm (hstateC ▸ hanti hcm) bot_le
  have hφtop : φ.spin (c.1, m, c.2.2) = true := by
    rw [hmsosPlanarMarkedSpin, if_pos htop] at hstateTop
    cases hv : φ.spin (c.1, m, c.2.2) <;> simp_all
  let low : Cube := (c.1 - k, c.2.1 - k, c.2.2 - k)
  let high : Cube := (c.1 - k, m - k + 1, c.2.2 - k)
  have hφlow : φ.spin low = true := by
    have hh := hmsosPlanarReference_antitone_cube φ
      (show low ≤ c by
        change c.1 - k ≤ c.1 ∧ c.2.1 - k ≤ c.2.1 ∧ c.2.2 - k ≤ c.2.2
        exact ⟨by omega, by omega, by omega⟩)
    exact le_antisymm le_top (hφc ▸ hh)
  have hφhigh : φ.spin high = true := by
    have hh := hmsosPlanarReference_antitone_cube φ
      (show high ≤ (c.1, m, c.2.2) by
        change c.1 - k ≤ c.1 ∧ m - k + 1 ≤ m ∧ c.2.2 - k ≤ c.2.2
        exact ⟨by omega, by omega, by omega⟩)
    exact le_antisymm le_top (hφtop ▸ hh)
  have hlow : low ∈ (hmsosPlanarMarkShift k d).2 := by
    exact Finset.mem_image.mpr ⟨c, hc, rfl⟩
  have hhigh : high ∉ (hmsosPlanarMarkShift k d).2 := by
    intro hh
    obtain ⟨q, hq, hqhigh⟩ := Finset.mem_image.mp hh
    have h₀ := congrArg Prod.fst hqhigh
    have h₁ := congrArg (fun p : Cube => p.2.1) hqhigh
    have h₂ := congrArg (fun p : Cube => p.2.2) hqhigh
    change q.1 - k = c.1 - k at h₀
    change q.2.1 - k = m - k + 1 at h₁
    change q.2.2 - k = c.2.2 - k at h₂
    have hqF : q.2.1 ∈ F := Finset.mem_image.mpr
      ⟨q, Finset.mem_filter.mpr ⟨hq, by constructor <;> omega⟩, rfl⟩
    have hmax := Finset.le_max' F _ hqF
    change q.2.1 ≤ m at hmax
    omega
  have hshiftLow : hmsosPlanarMarkedSpin φ (hmsosPlanarMarkShift k d) low = false := by
    rw [hmsosPlanarMarkedSpin, if_pos hlow, hφlow]
    rfl
  have hshiftHigh : hmsosPlanarMarkedSpin φ (hmsosPlanarMarkShift k d) high = true := by
    rw [hmsosPlanarMarkedSpin, if_neg hhigh, hφhigh]
  have hshiftAnti : Antitone (fun z : ℤ =>
      hmsosPlanarMarkedSpin φ (hmsosPlanarMarkShift k d) (c.1 - k, z, c.2.2 - k)) :=
    antitone_int_of_succ_le (fun z => hs.2.2.2.2.1.2 (c.1 - k, z, c.2.2 - k))
  have hh := hshiftAnti (show c.2.1 - k ≤ m - k + 1 by omega)
  change hmsosPlanarMarkedSpin φ (hmsosPlanarMarkShift k d) high ≤
    hmsosPlanarMarkedSpin φ (hmsosPlanarMarkShift k d) low at hh
  rw [hshiftHigh, hshiftLow] at hh
  exact Bool.false_ne_true (hh rfl)

/-- The reference lift uniquely fixes the common shift of every actual
admissible mark. No minimum-coordinate anchor is supplied as a premise. -/
theorem hmsosPlanarMarkShift_eq_zero_of_admissible
    (φ : PlanarFootprintReference) (d : HmsosPlanarDefectMark)
    (hd : HmsosPlanarMarkAdmissible φ d) (k : ℤ)
    (hs : HmsosPlanarMarkAdmissible φ (hmsosPlanarMarkShift k d)) : k = 0 := by
  rcases lt_trichotomy k 0 with hk | hk | hk
  · have hback : HmsosPlanarMarkAdmissible φ
        (hmsosPlanarMarkShift (-k) (hmsosPlanarMarkShift k d)) := by
      simpa only [hmsosPlanarMarkShift_add, add_neg_cancel, hmsosPlanarMarkShift_zero] using hd
    exact (hmsosPlanarMarkShift_not_admissible_of_pos φ _ hs (-k) (by omega) hback).elim
  · exact hk
  · exact (hmsosPlanarMarkShift_not_admissible_of_pos φ d hd k hk hs).elim

/-- Equal common-list classes of actual admissible marks over one fixed
reference lift have exactly the same anchored lists. Empty lists are
included. This is the required quotient anchoring, not an extra datum. -/
theorem hmsosCommonList_eq_of_admissible
    (φ : PlanarFootprintReference) (F G : Finset HmsosPlanarDefectMark)
    (hF : ∀ d ∈ F, HmsosPlanarMarkAdmissible φ d)
    (hG : ∀ d ∈ G, HmsosPlanarMarkAdmissible φ d)
    (hq : (Quotient.mk hmsosPlanarCommonListSetoid F : HmsosPlanarCommonList) =
      Quotient.mk _ G) : F = G := by
  obtain ⟨k, rfl⟩ := Quotient.exact hq
  by_cases hne : F.Nonempty
  · obtain ⟨d, hd⟩ := hne
    have hs := hG (hmsosPlanarMarkShift k d) (Finset.mem_image.mpr ⟨d, hd, rfl⟩)
    have hk := hmsosPlanarMarkShift_eq_zero_of_admissible φ d (hF d hd) k hs
    simp [hk]
  · have hnil : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [hnil, hmsosPlanarListShift]

/-- A common-list class that is realized by actual admissible marks over
the specified reference lift. The whole carrier has a valid realization;
there is no arbitrary value on unrealizable classes. -/
abbrev HmsosAdmissibleCommonList (φ : PlanarFootprintReference) :=
  {q : HmsosPlanarCommonList // ∃ F : Finset HmsosPlanarDefectMark,
    (∀ d ∈ F, HmsosPlanarMarkAdmissible φ d) ∧ Quotient.mk _ F = q}

/-- Recover the unique anchored list from its common-lift class and the
actual reference lift. Rigidity proves that the choice has no ambiguity. -/
def hmsosAnchorCommonList (φ : PlanarFootprintReference)
    (q : HmsosAdmissibleCommonList φ) : Finset HmsosPlanarDefectMark :=
  q.property.choose

theorem hmsosAnchorCommonList_eq
    (φ : PlanarFootprintReference) (q : HmsosAdmissibleCommonList φ)
    (F : Finset HmsosPlanarDefectMark)
    (hF : ∀ d ∈ F, HmsosPlanarMarkAdmissible φ d) (hq : Quotient.mk _ F = q.val) :
    hmsosAnchorCommonList φ q = F := by
  exact hmsosCommonList_eq_of_admissible φ _ F q.property.choose_spec.1 hF
    (q.property.choose_spec.2.trans hq.symm)

/-- The actual local observation, on the fully realizable common-list
carrier. Complete marks and their relative offsets are retained. -/
def hmsosAdmissiblePlanarObservation (φ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) (A : Finset HexVertex) :
    HmsosAdmissibleCommonList φ :=
  ⟨hmsosPlanarMarkedObservation φ σ A,
    hmsosPlanarDefectList φ σ A,
    fun d hd => σ.admissible d ((mem_hmsosPlanarDefectList φ σ A d).mp hd).1, rfl⟩

/-- Anchoring the actual quotient observation recovers exactly its
original list, without an externally supplied coordinate anchor. -/
theorem hmsosAnchorCommonList_observation
    (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ)
    (A : Finset HexVertex) :
    hmsosAnchorCommonList φ (hmsosAdmissiblePlanarObservation φ σ A) =
      hmsosPlanarDefectList φ σ A := by
  apply hmsosAnchorCommonList_eq φ _ _
  · intro d hd
    exact σ.admissible d ((mem_hmsosPlanarDefectList φ σ A d).mp hd).1
  · rfl

/-- Physical displacement decoder on the source common-list quotient,
once the common reference lift is fixed. -/
def hmsosCommonListPhysicalDisplacement (φ : PlanarFootprintReference)
    (q : HmsosAdmissibleCommonList φ) (z : Square) : ℤ :=
  hmsosPhysicalListDisplacement φ (hmsosAnchorCommonList φ q) z

/-- The common-list quotient decoder is the actual physical height
displacement at every reference face. -/
theorem hmsosCommonListPhysicalDisplacement_observation
    (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ)
    (z : Square) :
    hmsosCommonListPhysicalDisplacement φ
        (hmsosAdmissiblePlanarObservation φ σ {(hmsosPhysicalReferenceTile φ z).1}) z =
      hmsosPhysicalHeightOfSpin (hmsosPlanarDecodedSpin φ σ) z -
        hmsosReferencePhysicalHeight φ z := by
  rw [hmsosCommonListPhysicalDisplacement, hmsosAnchorCommonList_observation]
  exact (hmsosPlanarDecodedSpin_physical_displacement φ σ z).symm

/-- At each fixed reference lift, the quotient displacement decoder is
measurable on its entire countable realizable carrier. -/
theorem hmsosCommonListPhysicalDisplacement_measurable
    (φ : PlanarFootprintReference) (z : Square) :
    Measurable (fun q : HmsosAdmissibleCommonList φ =>
      hmsosCommonListPhysicalDisplacement φ q z) := measurable_of_countable _

/-- The whole decoded spin configuration is independent of the chosen
admissible planar realization of all common-list observations over one
fixed reference lift. -/
theorem hmsosPlanarDecodedSpin_eq_of_commonObservations
    (φ : PlanarFootprintReference) (σ τ : HmsosPlanarDefectConfiguration φ)
    (hq : ∀ A : Finset HexVertex,
      hmsosPlanarMarkedObservation φ σ A = hmsosPlanarMarkedObservation φ τ A) :
    hmsosPlanarDecodedSpin φ σ = hmsosPlanarDecodedSpin φ τ := by
  have hlist (A : Finset HexVertex) :
      hmsosPlanarDefectList φ σ A = hmsosPlanarDefectList φ τ A := by
    apply hmsosCommonList_eq_of_admissible φ _ _
    · intro d hd
      exact σ.admissible d ((mem_hmsosPlanarDefectList φ σ A d).mp hd).1
    · intro d hd
      exact τ.admissible d ((mem_hmsosPlanarDefectList φ τ A d).mp hd).1
    · exact hq A
  funext c
  have hσ := hmsosPlanarDecodedSpin_physical_column_finite_list φ σ (c.2.2, c.1) c.2.1
  have hτ := hmsosPlanarDecodedSpin_physical_column_finite_list φ τ (c.2.2, c.1) c.2.1
  rw [hlist] at hσ
  exact hσ.trans hτ.symm

end
end TiltedIsing.Impl.Transfer
end

/-!
## Statements for this provider

These are construction or explicitly named conditional helpers, not a
registration of the parent physical-local-limit or physical-GFF theorem.
The docstring immediately above each declaration gives its tex location.

* Reference/family hypotheses: `φ` is the actual ended monotone reference;
  `σ`, `τ`, and admissible marks have their complete source meanings.
* Windows and coordinates: all displayed `A`, `z`, `c`, `k`, and other
  local data are universally quantified exactly in the Lean statement.
* Quotient hypotheses: equality is of a whole common-list class; no mark
  is quotiented or anchored independently of the rest of its list.
* Law hypotheses: each named `...Statement` or variance input is retained
  verbatim. Thresholds and witnesses occur in the displayed order.
* Convergence and physical-law conditions: where present, `hQ`, `hL`,
  Palm, gradient and displacement conditions are explicit. They are not
  silently discharged by a deterministic decoder identity.
* Conclusions: the final type of each displayed declaration is its exact
  proved conclusion. `..._of_...` declarations remain conditional helpers.

### `hmsosFiber_eq_of_le_of_charge_eq`

```lean
theorem hmsosFiber_eq_of_le_of_charge_eq
    (ω ν : ℤ → Bool) (hω : HasEnds ω) (hν : HasEnds ν)
    (hle : ∀ k, ω k ≤ ν k) (hq : charge ω = charge ν) : ω = ν
```

### `hmsosPlanarMark_has_removed_cube`

```lean
theorem hmsosPlanarMark_has_removed_cube
    (φ : PlanarFootprintReference) (d : HmsosPlanarDefectMark)
    (hd : HmsosPlanarMarkAdmissible φ d) :
    ∃ c ∈ d.2, φ.spin c = true
```

### `hmsosPlanarReference_antitone_cube`

```lean
theorem hmsosPlanarReference_antitone_cube (φ : PlanarFootprintReference) :
    Antitone φ.spin
```

### `hmsosPlanarMarkShift_not_admissible_of_pos`

```lean
theorem hmsosPlanarMarkShift_not_admissible_of_pos
    (φ : PlanarFootprintReference) (d : HmsosPlanarDefectMark)
    (hd : HmsosPlanarMarkAdmissible φ d) (k : ℤ) (hk : 0 < k) :
    ¬ HmsosPlanarMarkAdmissible φ (hmsosPlanarMarkShift k d)
```

### `hmsosPlanarMarkShift_eq_zero_of_admissible`

```lean
theorem hmsosPlanarMarkShift_eq_zero_of_admissible
    (φ : PlanarFootprintReference) (d : HmsosPlanarDefectMark)
    (hd : HmsosPlanarMarkAdmissible φ d) (k : ℤ)
    (hs : HmsosPlanarMarkAdmissible φ (hmsosPlanarMarkShift k d)) : k = 0
```

### `hmsosCommonList_eq_of_admissible`

```lean
theorem hmsosCommonList_eq_of_admissible
    (φ : PlanarFootprintReference) (F G : Finset HmsosPlanarDefectMark)
    (hF : ∀ d ∈ F, HmsosPlanarMarkAdmissible φ d)
    (hG : ∀ d ∈ G, HmsosPlanarMarkAdmissible φ d)
    (hq : (Quotient.mk hmsosPlanarCommonListSetoid F : HmsosPlanarCommonList) =
      Quotient.mk _ G) : F = G
```

### `hmsosAnchorCommonList_eq`

```lean
theorem hmsosAnchorCommonList_eq
    (φ : PlanarFootprintReference) (q : HmsosAdmissibleCommonList φ)
    (F : Finset HmsosPlanarDefectMark)
    (hF : ∀ d ∈ F, HmsosPlanarMarkAdmissible φ d) (hq : Quotient.mk _ F = q.val) :
    hmsosAnchorCommonList φ q = F
```

### `hmsosAnchorCommonList_observation`

```lean
theorem hmsosAnchorCommonList_observation
    (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ)
    (A : Finset HexVertex) :
    hmsosAnchorCommonList φ (hmsosAdmissiblePlanarObservation φ σ A) =
      hmsosPlanarDefectList φ σ A
```

### `hmsosCommonListPhysicalDisplacement_observation`

```lean
theorem hmsosCommonListPhysicalDisplacement_observation
    (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ)
    (z : Square) :
    hmsosCommonListPhysicalDisplacement φ
        (hmsosAdmissiblePlanarObservation φ σ {(hmsosPhysicalReferenceTile φ z).1}) z =
      hmsosPhysicalHeightOfSpin (hmsosPlanarDecodedSpin φ σ) z -
        hmsosReferencePhysicalHeight φ z
```

### `hmsosCommonListPhysicalDisplacement_measurable`

```lean
theorem hmsosCommonListPhysicalDisplacement_measurable
    (φ : PlanarFootprintReference) (z : Square) :
    Measurable (fun q : HmsosAdmissibleCommonList φ =>
      hmsosCommonListPhysicalDisplacement φ q z)
```

### `hmsosPlanarDecodedSpin_eq_of_commonObservations`

```lean
theorem hmsosPlanarDecodedSpin_eq_of_commonObservations
    (φ : PlanarFootprintReference) (σ τ : HmsosPlanarDefectConfiguration φ)
    (hq : ∀ A : Finset HexVertex,
      hmsosPlanarMarkedObservation φ σ A = hmsosPlanarMarkedObservation φ τ A) :
    hmsosPlanarDecodedSpin φ σ = hmsosPlanarDecodedSpin φ τ
```

-/
