-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitAnchoringRigidity

/-! # Finite reference certificates for common-list anchoring

See the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. These construction helpers compare references that
agree on the fixed mark's finite changed-cube set. They require no
agreement of the references outside that finite set.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- Finite reference agreement on an admissible mark excludes every
positive common lift shift of a retained-monotone competing mark. -/
theorem hmsosPlanarMarkShift_not_monotone_of_pos_of_referenceAgreement
    (φ τ : PlanarFootprintReference) (d : HmsosPlanarDefectMark)
    (hd : HmsosPlanarMarkAdmissible φ d)
    (href : ∀ c ∈ d.2, τ.spin c = φ.spin c) (k : ℤ) (hk : 0 < k) :
    ¬ HMSOSLocalMonotonicity (hmsosPlanarMarkedSpin τ (hmsosPlanarMarkShift k d)) := by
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
  have hφlow : τ.spin low = true := by
    have hh := hmsosPlanarReference_antitone_cube τ
      (show low ≤ c by
        change c.1 - k ≤ c.1 ∧ c.2.1 - k ≤ c.2.1 ∧ c.2.2 - k ≤ c.2.2
        exact ⟨by omega, by omega, by omega⟩)
    exact le_antisymm le_top ((href c hc).trans hφc ▸ hh)
  have hφhigh : τ.spin high = true := by
    have hh := hmsosPlanarReference_antitone_cube τ
      (show high ≤ (c.1, m, c.2.2) by
        change c.1 - k ≤ c.1 ∧ m - k + 1 ≤ m ∧ c.2.2 - k ≤ c.2.2
        exact ⟨by omega, by omega, by omega⟩)
    exact le_antisymm le_top ((href _ htop).trans hφtop ▸ hh)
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
  have hshiftLow : hmsosPlanarMarkedSpin τ (hmsosPlanarMarkShift k d) low = false := by
    rw [hmsosPlanarMarkedSpin, if_pos hlow, hφlow]
    rfl
  have hshiftHigh : hmsosPlanarMarkedSpin τ (hmsosPlanarMarkShift k d) high = true := by
    rw [hmsosPlanarMarkedSpin, if_neg hhigh, hφhigh]
  have hshiftAnti : Antitone (fun z : ℤ =>
      hmsosPlanarMarkedSpin τ (hmsosPlanarMarkShift k d) (c.1 - k, z, c.2.2 - k)) :=
    antitone_int_of_succ_le (fun z => hs.2 (c.1 - k, z, c.2.2 - k))
  have hh := hshiftAnti (show c.2.1 - k ≤ m - k + 1 by omega)
  change hmsosPlanarMarkedSpin τ (hmsosPlanarMarkShift k d) high ≤
    hmsosPlanarMarkedSpin τ (hmsosPlanarMarkShift k d) low at hh
  rw [hshiftHigh, hshiftLow] at hh
  exact Bool.false_ne_true (hh rfl)

/-- Every nonempty admissible balanced mark also adds a cube. -/
theorem hmsosPlanarMark_has_added_cube
    (φ : PlanarFootprintReference) (d : HmsosPlanarDefectMark)
    (hd : HmsosPlanarMarkAdmissible φ d) :
    ∃ c ∈ d.2, φ.spin c = false := by
  by_contra hn
  have htrue : ∀ c ∈ d.2, φ.spin c = true := by
    intro c hc
    cases hv : φ.spin c
    · exact (hn ⟨c, hc, hv⟩).elim
    · rfl
  have horder (c : Cube) : hmsosPlanarMarkedSpin φ d c ≤ φ.spin c := by
    by_cases hc : c ∈ d.2
    · simp [hmsosPlanarMarkedSpin, hc, htrue c hc]
    · simp [hmsosPlanarMarkedSpin, hc]
  have heq : hmsosPlanarMarkedSpin φ d = φ.spin := by
    funext c
    have he := tetris_preserves_charge 2 (hmsosPlanarMarkedSpin φ d)
      (fun q => hd.2.2.2.1.1 (q.1, q.2.1)) c
    rw [hd.2.2.2.2.2] at he
    have hf := hmsosFiber_eq_of_le_of_charge_eq
      (fiber 2 (hmsosPlanarMarkedSpin φ d) c) (fiber 2 φ.spin c)
      (hd.2.2.2.1.1 (c.1, c.2.1)) (φ.ends 2 c)
      (fun k => horder (setCubeCoord c 2 k)) he.symm
    exact congrFun hf c.2.2
  obtain ⟨x, hx⟩ := hd.1
  rw [← hd.2.2.1] at hx
  obtain ⟨c, hc, _⟩ := Finset.mem_image.mp hx
  have h := congrFun heq c
  rw [hmsosPlanarMarkedSpin, if_pos hc, htrue c hc] at h
  cases h

/-- Finite reference agreement also excludes negative common shifts.
An added cube and the lowest change of its physical column supply the
finite certificate, dual to the removed-cube argument above. -/
theorem hmsosPlanarMarkShift_not_monotone_of_neg_of_referenceAgreement
    (φ τ : PlanarFootprintReference) (d : HmsosPlanarDefectMark)
    (hd : HmsosPlanarMarkAdmissible φ d)
    (href : ∀ c ∈ d.2, τ.spin c = φ.spin c) (k : ℤ) (hk : k < 0) :
    ¬ HMSOSLocalMonotonicity (hmsosPlanarMarkedSpin τ (hmsosPlanarMarkShift k d)) := by
  intro hs
  obtain ⟨c, hc, hφc⟩ := hmsosPlanarMark_has_added_cube φ d hd
  let S := d.2.filter fun p => p.1 = c.1 ∧ p.2.2 = c.2.2
  let F := S.image (fun p => p.2.1)
  have hcF : c.2.1 ∈ F := Finset.mem_image.mpr ⟨c, by simp [S, hc], rfl⟩
  have hF : F.Nonempty := ⟨_, hcF⟩
  let m := F.min' hF
  have hmc : m ≤ c.2.1 := Finset.min'_le F _ hcF
  obtain ⟨p, hp, hpm⟩ := Finset.mem_image.mp (Finset.min'_mem F hF)
  have hp' := Finset.mem_filter.mp hp
  have hpEq : p = (c.1, m, c.2.2) :=
    Prod.ext hp'.2.1 (Prod.ext hpm hp'.2.2)
  have hbottom : (c.1, m, c.2.2) ∈ d.2 := by simpa [hpEq] using hp'.1
  have hanti : Antitone (fun z : ℤ => hmsosPlanarMarkedSpin φ d (c.1, z, c.2.2)) :=
    antitone_int_of_succ_le (fun z => hd.2.2.2.2.1.2 (c.1, z, c.2.2))
  have hstateC : hmsosPlanarMarkedSpin φ d c = true := by
    rw [hmsosPlanarMarkedSpin, if_pos hc, hφc]
    rfl
  have hstateBottom : hmsosPlanarMarkedSpin φ d (c.1, m, c.2.2) = true := by
    exact le_antisymm le_top (hstateC ▸ hanti hmc)
  have hφbottom : φ.spin (c.1, m, c.2.2) = false := by
    rw [hmsosPlanarMarkedSpin, if_pos hbottom] at hstateBottom
    cases hv : φ.spin (c.1, m, c.2.2) <;> simp_all
  let high : Cube := (c.1 - k, c.2.1 - k, c.2.2 - k)
  let low : Cube := (c.1 - k, m - k - 1, c.2.2 - k)
  have hτhigh : τ.spin high = false := by
    have hh := hmsosPlanarReference_antitone_cube τ
      (show c ≤ high by
        change c.1 ≤ c.1 - k ∧ c.2.1 ≤ c.2.1 - k ∧ c.2.2 ≤ c.2.2 - k
        exact ⟨by omega, by omega, by omega⟩)
    exact le_antisymm (((href c hc).trans hφc) ▸ hh) bot_le
  have hτlow : τ.spin low = false := by
    have hh := hmsosPlanarReference_antitone_cube τ
      (show (c.1, m, c.2.2) ≤ low by
        change c.1 ≤ c.1 - k ∧ m ≤ m - k - 1 ∧ c.2.2 ≤ c.2.2 - k
        exact ⟨by omega, by omega, by omega⟩)
    exact le_antisymm (((href _ hbottom).trans hφbottom) ▸ hh) bot_le
  have hhigh : high ∈ (hmsosPlanarMarkShift k d).2 :=
    Finset.mem_image.mpr ⟨c, hc, rfl⟩
  have hlow : low ∉ (hmsosPlanarMarkShift k d).2 := by
    intro hh
    obtain ⟨q, hq, hqlow⟩ := Finset.mem_image.mp hh
    have h₀ := congrArg Prod.fst hqlow
    have h₁ := congrArg (fun p : Cube => p.2.1) hqlow
    have h₂ := congrArg (fun p : Cube => p.2.2) hqlow
    change q.1 - k = c.1 - k at h₀
    change q.2.1 - k = m - k - 1 at h₁
    change q.2.2 - k = c.2.2 - k at h₂
    have hqF : q.2.1 ∈ F := Finset.mem_image.mpr
      ⟨q, Finset.mem_filter.mpr ⟨hq, by constructor <;> omega⟩, rfl⟩
    have hmin := Finset.min'_le F _ hqF
    change m ≤ q.2.1 at hmin
    omega
  have hshiftHigh : hmsosPlanarMarkedSpin τ (hmsosPlanarMarkShift k d) high = true := by
    rw [hmsosPlanarMarkedSpin, if_pos hhigh, hτhigh]
    rfl
  have hshiftLow : hmsosPlanarMarkedSpin τ (hmsosPlanarMarkShift k d) low = false := by
    rw [hmsosPlanarMarkedSpin, if_neg hlow, hτlow]
  have hshiftAnti : Antitone (fun z : ℤ =>
      hmsosPlanarMarkedSpin τ (hmsosPlanarMarkShift k d) (c.1 - k, z, c.2.2 - k)) :=
    antitone_int_of_succ_le (fun z => hs.2 (c.1 - k, z, c.2.2 - k))
  have hh := hshiftAnti (show m - k - 1 ≤ c.2.1 - k by omega)
  change hmsosPlanarMarkedSpin τ (hmsosPlanarMarkShift k d) high ≤
    hmsosPlanarMarkedSpin τ (hmsosPlanarMarkShift k d) low at hh
  rw [hshiftHigh, hshiftLow] at hh
  exact Bool.false_ne_true (hh rfl)

/-- A finite reference certificate pins the common lift uniquely. -/
theorem hmsosPlanarMarkShift_eq_zero_of_referenceAgreement
    (φ τ : PlanarFootprintReference) (d : HmsosPlanarDefectMark)
    (hd : HmsosPlanarMarkAdmissible φ d)
    (href : ∀ c ∈ d.2, τ.spin c = φ.spin c) (k : ℤ)
    (hs : HMSOSLocalMonotonicity (hmsosPlanarMarkedSpin τ (hmsosPlanarMarkShift k d))) :
    k = 0 := by
  rcases lt_trichotomy k 0 with hk | hk | hk
  · exact (hmsosPlanarMarkShift_not_monotone_of_neg_of_referenceAgreement
      φ τ d hd href k hk hs).elim
  · exact hk
  · exact (hmsosPlanarMarkShift_not_monotone_of_pos_of_referenceAgreement
      φ τ d hd href k hk hs).elim

/-- Quotient lists over locally agreeing references have the same
anchored value. The required reference agreement is only on the finite
union of changed cubes of the fixed first list. Competing marks need
only the retained local monotonicities, not a global admissibility
certificate transported between references. -/
theorem hmsosCommonList_eq_of_finiteReferenceAgreement
    (φ τ : PlanarFootprintReference) (F G : Finset HmsosPlanarDefectMark)
    (hF : ∀ d ∈ F, HmsosPlanarMarkAdmissible φ d)
    (hG : ∀ d ∈ G, HMSOSLocalMonotonicity (hmsosPlanarMarkedSpin τ d))
    (href : ∀ d ∈ F, ∀ c ∈ d.2, τ.spin c = φ.spin c)
    (hq : (Quotient.mk hmsosPlanarCommonListSetoid F : HmsosPlanarCommonList) =
      Quotient.mk _ G) : F = G := by
  obtain ⟨k, rfl⟩ := Quotient.exact hq
  by_cases hne : F.Nonempty
  · obtain ⟨d, hd⟩ := hne
    have hs := hG (hmsosPlanarMarkShift k d) (Finset.mem_image.mpr ⟨d, hd, rfl⟩)
    have hk := hmsosPlanarMarkShift_eq_zero_of_referenceAgreement
      φ τ d (hF d hd) (href d hd) k hs
    simp [hk]
  · have hnil : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [hnil, hmsosPlanarListShift]

end
end TiltedIsing.Impl.Transfer
end

/-!
## Construction statements

These are construction helpers for the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`] and the source
Palm identification at §6.2.3 [`sec:hmsos-rooting`], not registrations of the parent
physical-local-limit or GFF theorem.

- Reference hypotheses: `φ`, `τ`, and `M`, `N` range over the displayed
  whole carriers; `hends`/`hN` are the coordinate-end conclusions of the
  proved positive-density proper-lift lemma.
- Defect hypotheses: `σ`, `η` are actual compatible families, or the
  displayed complete quotient-fiber states. No trace-only list is used.
- Finite target and input quantifiers: every displayed `F`, `W`, `A`,
  `S`, `V`, patch, and cube is quantified as in its exact statement.
- Reference and list agreement: `href`, `hq`, and patch realization
  predicates are finite input comparison conditions, not hypotheses
  added to the source parent. They are discharged at the deterministic
  construction layer where the statements say so.
- Palm and Gibbs normalization: `β`, `hβ`, and the positive sector
  parameters use the actual complete physical partition function; the
  finite-volume representation keeps the complete orbit data.
- The helper `...finiteVolumeRepresentation_of_decoder` retains its
  explicit pathwise `hdecode` premise. It is not a proof that the actual
  quotient-list decoder has that premise.
- Exact decoded values, finite patch existence, full-measure covers,
  finite-volume identities, and clopen/finite-dependence conclusions
  appear verbatim below. Every existential finite patch is constructed,
  with no tail bound or uniform defect-size cutoff as a premise.

### `hmsosPlanarMarkShift_not_monotone_of_pos_of_referenceAgreement`

```lean
theorem hmsosPlanarMarkShift_not_monotone_of_pos_of_referenceAgreement
    (φ τ : PlanarFootprintReference) (d : HmsosPlanarDefectMark)
    (hd : HmsosPlanarMarkAdmissible φ d)
    (href : ∀ c ∈ d.2, τ.spin c = φ.spin c) (k : ℤ) (hk : 0 < k) :
    ¬ HMSOSLocalMonotonicity (hmsosPlanarMarkedSpin τ (hmsosPlanarMarkShift k d))
```

### `hmsosPlanarMark_has_added_cube`

```lean
theorem hmsosPlanarMark_has_added_cube
    (φ : PlanarFootprintReference) (d : HmsosPlanarDefectMark)
    (hd : HmsosPlanarMarkAdmissible φ d) :
    ∃ c ∈ d.2, φ.spin c = false
```

### `hmsosPlanarMarkShift_not_monotone_of_neg_of_referenceAgreement`

```lean
theorem hmsosPlanarMarkShift_not_monotone_of_neg_of_referenceAgreement
    (φ τ : PlanarFootprintReference) (d : HmsosPlanarDefectMark)
    (hd : HmsosPlanarMarkAdmissible φ d)
    (href : ∀ c ∈ d.2, τ.spin c = φ.spin c) (k : ℤ) (hk : k < 0) :
    ¬ HMSOSLocalMonotonicity (hmsosPlanarMarkedSpin τ (hmsosPlanarMarkShift k d))
```

### `hmsosPlanarMarkShift_eq_zero_of_referenceAgreement`

```lean
theorem hmsosPlanarMarkShift_eq_zero_of_referenceAgreement
    (φ τ : PlanarFootprintReference) (d : HmsosPlanarDefectMark)
    (hd : HmsosPlanarMarkAdmissible φ d)
    (href : ∀ c ∈ d.2, τ.spin c = φ.spin c) (k : ℤ)
    (hs : HMSOSLocalMonotonicity (hmsosPlanarMarkedSpin τ (hmsosPlanarMarkShift k d))) :
    k = 0
```

### `hmsosCommonList_eq_of_finiteReferenceAgreement`

```lean
theorem hmsosCommonList_eq_of_finiteReferenceAgreement
    (φ τ : PlanarFootprintReference) (F G : Finset HmsosPlanarDefectMark)
    (hF : ∀ d ∈ F, HmsosPlanarMarkAdmissible φ d)
    (hG : ∀ d ∈ G, HMSOSLocalMonotonicity (hmsosPlanarMarkedSpin τ d))
    (href : ∀ d ∈ F, ∀ c ∈ d.2, τ.spin c = φ.spin c)
    (hq : (Quotient.mk hmsosPlanarCommonListSetoid F : HmsosPlanarCommonList) =
      Quotient.mk _ G) : F = G
```
-/
