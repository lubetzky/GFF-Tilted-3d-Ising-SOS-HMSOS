-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.QuotientEstimates

import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Conditioning a discrete quotient law on finite truncations

This module proves the abstract finite-truncation step used in the proof of Lemma 2.15 [`lem:quotient-one-step`]. Applying it to the quotient fiber requires its actual summable Boltzmann
weight and an exhaustive finite family of cutoff fibers; those are not identified by the
cardinality-only budget model in a module not included in this release.
-/

@[expose] public section

open Filter Topology

namespace TiltedIsing.Impl.Tetris

/-- The source cutoff event on a quotient-periodic one-step fiber: each sorting column agrees
with its reference step outside distance `J` (§2.2 [`sec:enumeration`]). -/
def QuotientFiberTruncation (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (J : ℕ) (σ : Cube → Bool) : Prop :=
  ∀ x : Square, ∀ k : ℤ,
    J < (k - h.1 x).natAbs → column σ x k = decide (k < h.1 x)

/-- The cutoff condition is compatible with every prescribed period offset: translating both
the column level and its reference height preserves the event from the proof of Lemma 2.15 [`lem:quotient-one-step`]. -/
theorem quotientFiberTruncation_periodic_translation (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (J : ℕ) (σ : Cube → Bool)
    (hσ : IsQuotientPeriodicConfig Q σ) (hcut : QuotientFiberTruncation Q h J σ)
    (p : Q.periods) (x : Square) (k : ℤ)
    (hfar : J < (k - h.1 x).natAbs) :
    column σ (x + (p.1 : Square)) (k + Q.heightOffset p) =
      decide (k + Q.heightOffset p < h.1 (x + (p.1 : Square))) := by
  have hconfig : column σ (x + (p.1 : Square))
      (k + Q.heightOffset p) = column σ x k := by
    change σ (x.1 + p.1.1, x.2 + p.1.2, k + Q.heightOffset p) =
      σ (x.1, x.2, k)
    exact hσ p (x.1, x.2, k)
  have hoff := h.2 x p
  have hheight : h.1 (x + (p.1 : Square)) = h.1 x + Q.heightOffset p := hoff
  have hstep : decide (k < h.1 x) =
      decide (k + Q.heightOffset p < h.1 (x + (p.1 : Square))) := by
    rw [hheight]
    exact Bool.decide_congr (by omega)
  rw [hconfig, hcut x k hfar, hstep]

/-- A state in the unrestricted one-step quotient fiber: it is periodic under the prescribed
physical periods, satisfies the no-bubble condition, and has the prescribed charge in every
sorting column (the proof of Lemma 2.15 [`lem:quotient-one-step`]). -/
abbrev QuotientOneStepFiber (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) :=
  {σ : Cube → Bool // IsQuotientPeriodicConfig Q σ ∧ PlaneNoBubble σ ∧
    ∀ x, charge (column σ x) = h.1 x}

/-- Relative heights in the finite cutoff window, paired with a transverse quotient class. -/
abbrev QuotientCutoffIndex (Q : FiniteTransverseQuotient) (J : ℕ) :=
  TransverseQuotientSites Q × {r : ℤ // r.natAbs ≤ J}

private theorem quotientNatAbsWindow_finite (J : ℕ) :
    Finite {r : ℤ // r.natAbs ≤ J} := by
  have hsub : {r : ℤ | r.natAbs ≤ J} ⊆ Set.Icc (-(J : ℤ)) (J : ℤ) := by
    intro r hr
    have hr' : r.natAbs ≤ (J : ℤ).natAbs := by simpa using hr
    have hsquare : r ^ 2 ≤ (J : ℤ) ^ 2 := by
      have h := (Int.natAbs_le_iff_sq_le).mp hr'
      simpa using h
    have hlo : -(J : ℤ) ≤ r := by nlinarith
    have hhi : r ≤ J := by nlinarith
    exact ⟨hlo, hhi⟩
  let hfinite : {r : ℤ | r.natAbs ≤ J}.Finite :=
    (Set.finite_Icc (-(J : ℤ)) (J : ℤ)).subset hsub
  exact hfinite.to_subtype

/-- There are finitely many relative-height samples in a quotient cutoff. -/
theorem quotientCutoffIndex_finite (Q : FiniteTransverseQuotient) (J : ℕ) :
    Finite (QuotientCutoffIndex Q J) := by
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Finite {r : ℤ // r.natAbs ≤ J} := quotientNatAbsWindow_finite J
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  letI : Fintype {r : ℤ // r.natAbs ≤ J} := Fintype.ofFinite _
  exact Finite.of_fintype _

/-- The cutoff code records each state at one representative of each transverse class and at
each relative height in the cutoff interval. -/
noncomputable def quotientCutoffCode (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q)
    (J : ℕ) (σ : Cube → Bool) : QuotientCutoffIndex Q J → Bool :=
  fun i =>
    let x := quotientSiteRepresentative Q i.1
    σ (x.1, x.2, h.1 x + i.2.1)

theorem quotientRepresentative_period (Q : FiniteTransverseQuotient)
    (x : Square) : ∃ p : Q.periods,
      x = quotientSiteRepresentative Q (QuotientAddGroup.mk x) + (p.1 : Square) := by
  have hclass : QuotientAddGroup.mk x =
      QuotientAddGroup.mk (quotientSiteRepresentative Q (QuotientAddGroup.mk x)) :=
    (quotientSiteRepresentative_spec Q (QuotientAddGroup.mk x)).symm
  have hmem := (QuotientAddGroup.eq_iff_sub_mem).mp hclass
  let p : Q.periods := ⟨x - quotientSiteRepresentative Q (QuotientAddGroup.mk x), hmem⟩
  refine ⟨p, ?_⟩
  change x = quotientSiteRepresentative Q (QuotientAddGroup.mk x) +
    (x - quotientSiteRepresentative Q (QuotientAddGroup.mk x))
  ext <;> dsimp <;> omega

/-- Two quotient-periodic states in the same distance-`J` cutoff are equal if their finite
representative codes agree. This includes cutoff windows crossing a chosen fundamental-domain
seam because the representative period translates both height and spin. -/
theorem quotientCutoffCode_injective_on_states (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (J : ℕ)
    (σ τ : QuotientOneStepFiber Q h)
    (hσcut : QuotientFiberTruncation Q h J σ.1)
    (hτcut : QuotientFiberTruncation Q h J τ.1)
    (hcode : quotientCutoffCode Q h J σ.1 = quotientCutoffCode Q h J τ.1) :
    σ = τ := by
  apply Subtype.ext
  funext c
  rcases c with ⟨a, b, z⟩
  let x : Square := (a, b)
  let v : TransverseQuotientSites Q := QuotientAddGroup.mk x
  let rep : Square := quotientSiteRepresentative Q v
  obtain ⟨p, hp⟩ := quotientRepresentative_period Q x
  let z₀ : ℤ := z - Q.heightOffset p
  have hc : quotientTranslateCube Q p (rep.1, rep.2, z₀) = (a, b, z) := by
    change (rep.1 + p.1.1, rep.2 + p.1.2,
      z₀ + Q.heightOffset p) = (a, b, z)
    apply Prod.ext
    · exact (congrArg Prod.fst hp).symm
    · apply Prod.ext
      · exact (congrArg Prod.snd hp).symm
      · change z₀ + Q.heightOffset p = z
        dsimp [z₀]
        omega
  have hheight : h.1 x = h.1 rep + Q.heightOffset p := by
    rw [hp]
    exact h.2 rep p
  let r : ℤ := z₀ - h.1 rep
  have hrel : h.1 rep + r = z₀ := by dsimp [r]; omega
  have hdist : z - h.1 x = r := by
    dsimp [z₀, r]
    omega
  have htranslateσ : σ.1 (a, b, z) = σ.1 (rep.1, rep.2, z₀) := by
    rw [← hc]
    exact σ.2.1 p (rep.1, rep.2, z₀)
  have htranslateτ : τ.1 (a, b, z) = τ.1 (rep.1, rep.2, z₀) := by
    rw [← hc]
    exact τ.2.1 p (rep.1, rep.2, z₀)
  by_cases hfar : J < r.natAbs
  · have hσfar := hσcut rep z₀ (by simpa [hdist] using hfar)
    have hτfar := hτcut rep z₀ (by simpa [hdist] using hfar)
    have hσref : σ.1 (rep.1, rep.2, z₀) = decide (z₀ < h.1 rep) := by
      simpa [column, fiber, setCubeCoord] using hσfar
    have hτref : τ.1 (rep.1, rep.2, z₀) = decide (z₀ < h.1 rep) := by
      simpa [column, fiber, setCubeCoord] using hτfar
    rw [htranslateσ, htranslateτ, hσref, hτref]
  · have hr : r.natAbs ≤ J := Nat.le_of_not_gt hfar
    have hsample := congrFun hcode (v, ⟨r, hr⟩)
    change σ.1 (rep.1, rep.2, h.1 rep + r) =
      τ.1 (rep.1, rep.2, h.1 rep + r) at hsample
    rw [hrel] at hsample
    rw [htranslateσ, htranslateτ]
    exact hsample

/-- The set of quotient one-step states obeying a fixed distance cutoff is finite. The finite
code proof uses only the finite transverse carrier and the prescribed periodicity. -/
theorem quotientOneStepFiber_cutoff_finite (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (J : ℕ) :
    Finite {σ : QuotientOneStepFiber Q h // QuotientFiberTruncation Q h J σ.1} := by
  classical
  letI : Finite (QuotientCutoffIndex Q J) := quotientCutoffIndex_finite Q J
  letI : Fintype (QuotientCutoffIndex Q J) := Fintype.ofFinite _
  apply Finite.of_injective (quotientCutoffCode Q h J ∘ fun σ => σ.1.1)
  intro σ τ hcode
  exact Subtype.ext (quotientCutoffCode_injective_on_states Q h J
    σ.1 τ.1 σ.2 τ.2 hcode)

private def quotientColumnMismatches {Q : FiniteTransverseQuotient}
    (σ : Cube → Bool) (h : QuotientPeriodicHeight Q)
    (x : Square) : Set ℤ :=
  {k | column σ x k ≠ decide (k < h.1 x)}

private theorem quotientColumnMismatches_finite {Q : FiniteTransverseQuotient}
    (σ : Cube → Bool) (h : QuotientPeriodicHeight Q) (x : Square)
    (hends : HasEnds (column σ x)) : (quotientColumnMismatches σ h x).Finite := by
  rcases hends with ⟨⟨L, hL⟩, ⟨R, hR⟩⟩
  apply (Set.finite_Icc (min L (h.1 x)) (max R (h.1 x))).subset
  intro k hk
  simp only [quotientColumnMismatches, Set.mem_setOf_eq, Set.mem_Icc]
  constructor
  · by_contra hnot
    have hklo : k < min L (h.1 x) := lt_of_not_ge hnot
    have hkL : k < L := lt_of_lt_of_le hklo (min_le_left _ _)
    have hkh : k < h.1 x := lt_of_lt_of_le hklo (min_le_right _ _)
    exact hk (by rw [hL k hkL]; simp [hkh])
  · by_contra hnot
    have hkhi : max R (h.1 x) < k := lt_of_not_ge hnot
    have hkR : R ≤ k := le_trans (le_max_left _ _) (le_of_lt hkhi)
    have hhk : h.1 x ≤ k := le_trans (le_max_right _ _) (le_of_lt hkhi)
    exact hk (by rw [hR k hkR]; simp [not_lt.mpr hhk])

/-- Every state in the quotient fiber satisfies some finite distance cutoff. Each representative
column has ends by no-bubble, hence only finitely many disagreements with its prescribed graph;
there are finitely many quotient columns and periodicity transfers the common bound across all
representatives. -/
theorem quotientOneStepFiber_eventually_cutoff (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (σ : QuotientOneStepFiber Q h) :
    ∃ J, QuotientFiberTruncation Q h J σ.1 := by
  classical
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  let mismatchDistances : (TransverseQuotientSites Q) → Set ℕ := fun v =>
    (quotientColumnMismatches σ.1 h (quotientSiteRepresentative Q v)).image
      (fun k => (k - h.1 (quotientSiteRepresentative Q v)).natAbs)
  have hdistancesFinite (v : TransverseQuotientSites Q) : (mismatchDistances v).Finite := by
    exact (quotientColumnMismatches_finite σ.1 h (quotientSiteRepresentative Q v)
      (σ.2.2.1.1 (quotientSiteRepresentative Q v))).image _
  let mismatchBounds : TransverseQuotientSites Q → ℕ := fun v =>
    (hdistancesFinite v).toFinset.sum id
  let J : ℕ := ∑ v : TransverseQuotientSites Q, mismatchBounds v
  have hbound (v : TransverseQuotientSites Q) : mismatchBounds v ≤ J := by
    dsimp [J]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  refine ⟨J, ?_⟩
  intro x k hfar
  obtain ⟨p, hp⟩ := quotientRepresentative_period Q x
  let v : TransverseQuotientSites Q := QuotientAddGroup.mk x
  let rep : Square := quotientSiteRepresentative Q v
  let k₀ : ℤ := k - Q.heightOffset p
  have hrepEq : rep = quotientSiteRepresentative Q (QuotientAddGroup.mk x) := rfl
  have hxEq : x = rep + (p.1 : Square) := hp
  have hh : h.1 x = h.1 rep + Q.heightOffset p := by
    rw [hxEq]
    exact h.2 rep p
  have hdist : k₀ - h.1 rep = k - h.1 x := by
    dsimp [k₀]
    omega
  have hlocal : J < (k₀ - h.1 rep).natAbs := by simpa [hdist] using hfar
  have hcutRep : column σ.1 rep k₀ = decide (k₀ < h.1 rep) := by
    by_contra hne
    have hmem : k₀ ∈ quotientColumnMismatches σ.1 h rep := by
      exact hne
    have hdistMem : (k₀ - h.1 rep).natAbs ∈ mismatchDistances v := by
      change ∃ q ∈ quotientColumnMismatches σ.1 h
        (quotientSiteRepresentative Q v),
          (q - h.1 (quotientSiteRepresentative Q v)).natAbs = _
      exact ⟨k₀, hmem, rfl⟩
    have hdistFin : (k₀ - h.1 rep).natAbs ∈ (hdistancesFinite v).toFinset := by
      simpa using hdistMem
    have hsum : (k₀ - h.1 rep).natAbs ≤ mismatchBounds v := by
      dsimp [mismatchBounds]
      exact Finset.single_le_sum (s := (hdistancesFinite v).toFinset) (f := id)
        (fun _ _ => Nat.zero_le _) hdistFin
    exact (Nat.not_lt_of_ge (Nat.le_trans hsum (hbound v))) hlocal
  change column σ.1 x k = decide (k < h.1 x)
  calc
    column σ.1 x k = column σ.1 rep k₀ := by
      rw [hxEq]
      have hk₀ : k₀ + Q.heightOffset p = k := by dsimp [k₀]; omega
      rw [← hk₀]
      change σ.1 (rep.1 + p.1.1, rep.2 + p.1.2,
        k₀ + Q.heightOffset p) = σ.1 (rep.1, rep.2, k₀)
      exact σ.2.1 p (rep.1, rep.2, k₀)
    _ = decide (k₀ < h.1 rep) := hcutRep
    _ = decide (k < h.1 x) := by
      apply Bool.decide_congr
      omega

/-- Increasing finite truncations of a discrete state space which exhaust every state. -/
structure QuotientFiniteCutoffs (α : Type*) where
  sets : ℕ → Finset α
  nonempty : ∀ j, (sets j).Nonempty
  increasing : ∀ j, sets j ⊆ sets (j + 1)
  exhausting : ∀ x : α, ∃ j, x ∈ sets j

/-- The actual finite set of one-step quotient states satisfying a distance cutoff. -/
noncomputable def quotientOneStepFiber_cutoffFinset (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (J : ℕ) :
    Finset (QuotientOneStepFiber Q h) := by
  classical
  letI : Finite {σ : QuotientOneStepFiber Q h // QuotientFiberTruncation Q h J σ.1} :=
    quotientOneStepFiber_cutoff_finite Q h J
  letI : Fintype {σ : QuotientOneStepFiber Q h // QuotientFiberTruncation Q h J σ.1} :=
    Fintype.ofFinite _
  exact Finset.univ.image
    (Subtype.val : {σ : QuotientOneStepFiber Q h // QuotientFiberTruncation Q h J σ.1} →
      QuotientOneStepFiber Q h)

/-- Membership in the finite cutoff set is exactly the source restriction `eq:fiber-truncation`.
-/
theorem mem_quotientOneStepFiber_cutoffFinset (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (J : ℕ) (σ : QuotientOneStepFiber Q h) :
    σ ∈ quotientOneStepFiber_cutoffFinset Q h J ↔ QuotientFiberTruncation Q h J σ.1 := by
  classical
  letI : Finite {τ : QuotientOneStepFiber Q h // QuotientFiberTruncation Q h J τ.1} :=
    quotientOneStepFiber_cutoff_finite Q h J
  letI : Fintype {τ : QuotientOneStepFiber Q h // QuotientFiberTruncation Q h J τ.1} :=
    Fintype.ofFinite _
  constructor
  · intro hs
    change σ ∈ Finset.univ.image
      (Subtype.val : {τ : QuotientOneStepFiber Q h //
        QuotientFiberTruncation Q h J τ.1} → QuotientOneStepFiber Q h) at hs
    rcases Finset.mem_image.mp hs with ⟨τ, _, hτ⟩
    simpa [hτ] using τ.2
  · intro hcut
    change σ ∈ Finset.univ.image
      (Subtype.val : {τ : QuotientOneStepFiber Q h //
        QuotientFiberTruncation Q h J τ.1} → QuotientOneStepFiber Q h)
    apply Finset.mem_image.mpr
    exact ⟨⟨σ, hcut⟩, Finset.mem_univ _, rfl⟩

private theorem quotientFiberTruncation_mono (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) {J K : ℕ} (hJK : J ≤ K)
    {σ : Cube → Bool} (hcut : QuotientFiberTruncation Q h J σ) :
    QuotientFiberTruncation Q h K σ := by
  intro x k hfar
  apply hcut x k
  exact lt_of_le_of_lt hJK hfar

/-- The reference graph is an element of the quotient one-step fiber. -/
noncomputable def quotientGraphFiberState (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) : QuotientOneStepFiber Q h := by
  refine ⟨sosSpin h.1, ?_, ?_, ?_⟩
  · intro p c
    change decide (c.2.2 + Q.heightOffset p <
      h.1 (c.1 + p.1.1, c.2.1 + p.1.2)) = decide (c.2.2 < h.1 (c.1, c.2.1))
    have hh : h.1 (c.1 + p.1.1, c.2.1 + p.1.2) =
        h.1 (c.1, c.2.1) + Q.heightOffset p := by
      exact h.2 (c.1, c.2.1) p
    rw [hh]
    exact Bool.decide_congr (by omega)
  · refine ⟨sosSpin_hasVerticalEnds h.1, ?_, ?_⟩
    · intro c hc
      exact ⟨c, Relation.ReflTransGen.refl, sosSpin_occupiedTail h.1 hc⟩
    · intro c hc
      exact ⟨c, Relation.ReflTransGen.refl, sosSpin_vacantTail h.1 hc⟩
  · intro x
    change charge (fun z : ℤ => decide (z < h.1 x)) = h.1 x
    exact charge_graphColumn (h.1 x)

private theorem quotientGraphFiberState_cutoff (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (J : ℕ) :
    QuotientFiberTruncation Q h J (quotientGraphFiberState Q h).1 := by
  intro x k _
  rfl

/-- The source cutoffs form an increasing exhaustive sequence of nonempty finite subsets of the
actual quotient fiber. Exhaustion uses the finite vertical disagreement intervals on each
of the finitely many quotient column orbits. -/
noncomputable def quotientOneStepFiber_cutoffs (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) :
    QuotientFiniteCutoffs (QuotientOneStepFiber Q h) where
  sets := quotientOneStepFiber_cutoffFinset Q h
  nonempty := by
    intro J
    refine ⟨quotientGraphFiberState Q h, ?_⟩
    exact (mem_quotientOneStepFiber_cutoffFinset Q h J _).2
      (quotientGraphFiberState_cutoff Q h J)
  increasing := by
    intro J σ hσ
    apply (mem_quotientOneStepFiber_cutoffFinset Q h (J + 1) σ).2
    apply quotientFiberTruncation_mono Q h (Nat.le_succ J)
    exact (mem_quotientOneStepFiber_cutoffFinset Q h J σ).1 hσ
  exhausting := by
    intro σ
    obtain ⟨J, hJ⟩ := quotientOneStepFiber_eventually_cutoff Q h σ
    exact ⟨J, (mem_quotientOneStepFiber_cutoffFinset Q h J σ).2 hJ⟩

/-- The actual quotient one-step fiber is countable: it is exhausted by its finite distance
cutoffs. -/
theorem quotientOneStepFiber_countable (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) : Countable (QuotientOneStepFiber Q h) := by
  classical
  let β : ℕ → Type := fun J =>
    {σ : QuotientOneStepFiber Q h // QuotientFiberTruncation Q h J σ.1}
  haveI hβ : ∀ J, Countable (β J) := by
    intro J
    letI : Finite (β J) := quotientOneStepFiber_cutoff_finite Q h J
    infer_instance
  let encode (σ : QuotientOneStepFiber Q h) : Sigma β := by
    let J := Classical.choose (quotientOneStepFiber_eventually_cutoff Q h σ)
    exact ⟨J, ⟨σ, Classical.choose_spec (quotientOneStepFiber_eventually_cutoff Q h σ)⟩⟩
  have hencode : Function.Injective encode := by
    intro σ τ hστ
    have hval := congrArg (fun e : Sigma β => e.2.1) hστ
    exact hval
  exact hencode.countable

private theorem quotientCutoffs_subset_of_le {α : Type*}
    (C : QuotientFiniteCutoffs α) {i j : ℕ} (hij : i ≤ j) :
    C.sets i ⊆ C.sets j := by
  induction hij with
  | refl => exact Finset.Subset.rfl
  | @step j hij ih => exact ih.trans (C.increasing j)

/-- An exhaustive increasing finite cutoff eventually contains any prescribed finite set. -/
theorem quotientCutoffs_tendsto_atTop {α : Type*} (C : QuotientFiniteCutoffs α) :
    Tendsto C.sets atTop atTop := by
  classical
  apply Filter.tendsto_atTop.2
  intro s
  let first : α → ℕ := fun x => Classical.choose (C.exhausting x)
  have hfirst (x : α) : x ∈ C.sets (first x) := Classical.choose_spec (C.exhausting x)
  let bound : ℕ := ∑ x ∈ s, first x
  have hbelow {x} (hx : x ∈ s) : first x ≤ bound := by
    dsimp [bound]
    exact Finset.single_le_sum (s := s) (f := first)
      (fun _ _ => Nat.zero_le _) hx
  filter_upwards [Filter.eventually_ge_atTop bound] with j hj
  intro x hx
  exact quotientCutoffs_subset_of_le C (Nat.le_trans (hbelow hx) hj) (hfirst x)

/-- The unnormalized weight of a finite quotient-fiber cutoff. -/
noncomputable def quotientCutoffPartition {α : Type*} (w : α → ℝ)
    (F : Finset α) : ℝ := ∑ x ∈ F, w x

/-- The unrestricted partition function of a discrete quotient fiber. -/
noncomputable def quotientAtomPartition {α : Type*} (w : α → ℝ) : ℝ := ∑' x, w x

/-- The normalized unrestricted atom mass. -/
noncomputable def quotientAtomMass {α : Type*} (w : α → ℝ) (x : α) : ℝ :=
  w x / quotientAtomPartition w

/-- The normalized law restricted to a finite cutoff. -/
noncomputable def quotientCutoffAtomMass {α : Type*} (w : α → ℝ)
    (F : Finset α) (x : α) : ℝ :=
  by
    classical
    exact if x ∈ F then w x / quotientCutoffPartition w F else 0

/-- Full `ℓ¹` total variation between the normalized cutoff law and the unrestricted law. -/
noncomputable def quotientCutoffTV {α : Type*} (w : α → ℝ) (F : Finset α) : ℝ :=
  (1 / 2 : ℝ) * ∑' x,
    |quotientCutoffAtomMass w F x - quotientAtomMass w x|

/-- Probability of the states omitted by a finite quotient-fiber cutoff. -/
noncomputable def quotientOmittedMass {α : Type*} (w : α → ℝ)
    (F : Finset α) : ℝ :=
  ∑' x : {x : α // x ∉ F}, quotientAtomMass w x.1

private theorem quotientCutoffTV_eq_omitted {α : Type*} [Countable α]
    (w : α → ℝ) (hw : Summable w) (hwpos : ∀ x, 0 < w x)
    (F : Finset α) (hF : F.Nonempty) :
    quotientCutoffTV w F = quotientOmittedMass w F := by
  classical
  let Z := ∑' x, w x
  let S := ∑ x ∈ F, w x
  have hSpos : 0 < S := by
    apply Finset.sum_pos
    · intro x hx
      exact hwpos x
    · exact hF
  have hSleZ : S ≤ Z := by
    dsimp [S, Z]
    exact hw.sum_le_tsum F (fun x _ => (hwpos x).le)
  have hZpos : 0 < Z := lt_of_lt_of_le hSpos hSleZ
  have hdecomp : S + ∑' x : {x : α // x ∉ F}, w x.1 = Z := by
    dsimp [S, Z]
    exact hw.sum_add_tsum_subtype_compl F
  have hcomplement : (∑' x : {x : α // x ∉ F}, w x.1) = Z - S := by
    linarith
  have hdiffSummable : Summable (fun x : α =>
      |(if x ∈ F then w x / S else 0) - w x / Z|) := by
    have hmajor : Summable (fun x : α => w x * (1 / S + 1 / Z)) := hw.mul_right _
    apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) ?_ hmajor
    intro x
    have hxpos : 0 ≤ w x := (hwpos x).le
    have hp : 0 ≤ w x / Z := div_nonneg hxpos hZpos.le
    have hq : 0 ≤ (if x ∈ F then w x / S else 0) := by
      split_ifs <;> positivity
    have hqle : (if x ∈ F then w x / S else 0) ≤ w x / S := by
      by_cases hmem : x ∈ F
      · simp [hmem]
      · simp [hmem]
        positivity
    calc
      |(if x ∈ F then w x / S else 0) - w x / Z|
          ≤ |(if x ∈ F then w x / S else 0)| + |w x / Z| := abs_sub _ _
      _ = (if x ∈ F then w x / S else 0) + w x / Z := by
        rw [abs_of_nonneg hq, abs_of_nonneg hp]
      _ ≤ w x / S + w x / Z := add_le_add hqle le_rfl
      _ = w x * (1 / S + 1 / Z) := by ring
  have hin : (∑ x ∈ F, |(if x ∈ F then w x / S else 0) - w x / Z|) =
      (Z - S) / Z := by
    calc
      (∑ x ∈ F, |(if x ∈ F then w x / S else 0) - w x / Z|) =
          ∑ x ∈ F, w x * ((Z - S) / (S * Z)) := by
            apply Finset.sum_congr rfl
            intro x hx
            have hdiff : w x / S - w x / Z = w x * ((Z - S) / (S * Z)) := by
              field_simp <;> ring
            have hcoef : 0 ≤ (Z - S) / (S * Z) :=
              div_nonneg (sub_nonneg.mpr hSleZ) (by positivity)
            rw [if_pos hx, abs_of_nonneg]
            · exact hdiff
            · rw [hdiff]
              exact mul_nonneg (hwpos x).le hcoef
      _ = S * ((Z - S) / (S * Z)) := by
          simpa [S] using (Finset.sum_mul F (fun x => w x) ((Z - S) / (S * Z))).symm
      _ = (Z - S) / Z := by field_simp
  have hout : (∑' x : {x : α // x ∉ F},
      |(if x.1 ∈ F then w x.1 / S else 0) - w x.1 / Z|) = (Z - S) / Z := by
    calc
      (∑' x : {x : α // x ∉ F},
          |(if x.1 ∈ F then w x.1 / S else 0) - w x.1 / Z|) =
          ∑' x : {x : α // x ∉ F}, w x.1 / Z := by
            apply tsum_congr
            intro x
            have hratio : 0 ≤ w x.1 / Z := div_nonneg (hwpos _).le hZpos.le
            rw [if_neg x.2, abs_of_nonpos]
            · ring
            · linarith
      _ = (∑' x : {x : α // x ∉ F}, w x.1) / Z := by rw [tsum_div_const]
      _ = (Z - S) / Z := by rw [hcomplement]
  have htotal : (∑' x : α,
      |(if x ∈ F then w x / S else 0) - w x / Z|) = 2 * ((Z - S) / Z) := by
    rw [← hdiffSummable.sum_add_tsum_subtype_compl F, hin, hout]
    ring
  have homit : quotientOmittedMass w F = (Z - S) / Z := by
    change (∑' x : {x : α // x ∉ F}, w x.1 / Z) = _
    rw [tsum_div_const, hcomplement]
  unfold quotientCutoffTV quotientCutoffAtomMass quotientAtomMass
    quotientAtomPartition quotientCutoffPartition
  rw [show (fun x : α =>
      |(if x ∈ F then w x / S else 0) - w x / Z|) =
      (fun x => |(if x ∈ F then w x / (∑ y ∈ F, w y) else 0) -
        w x / (∑' y, w y)|) by rfl]
  rw [htotal, homit]
  ring

/-- Conditioning a summable positive discrete law on an increasing exhaustive sequence of
nonempty finite sets converges in total variation. This is the abstract measure-theoretic step
used for the quotient fiber in the proof of Lemma 2.15 [`lem:quotient-one-step`].

```lean
theorem quotientCutoff_tv_tendsto {α : Type*} [Countable α]
    (w : α → ℝ) (hw : Summable w) (hwpos : ∀ x, 0 < w x)
    (C : QuotientFiniteCutoffs α) :
    (∀ j, quotientCutoffTV w (C.sets j) = quotientOmittedMass w (C.sets j)) ∧
      Tendsto (fun j => quotientCutoffTV w (C.sets j)) atTop (𝓝 0)
```
* `w` is the positive summable weight on the countable fiber.
* `C.sets j` are nonempty finite truncations, increasing and exhausting the fiber.
* The conclusion identifies total variation with omitted mass and shows convergence to zero.
-/
theorem quotientCutoff_tv_tendsto {α : Type*} [Countable α]
    (w : α → ℝ) (hw : Summable w) (hwpos : ∀ x, 0 < w x)
    (C : QuotientFiniteCutoffs α) :
    (∀ j, quotientCutoffTV w (C.sets j) = quotientOmittedMass w (C.sets j)) ∧
      Tendsto (fun j => quotientCutoffTV w (C.sets j)) atTop (𝓝 0) := by
  classical
  have hα : Nonempty α := by
    rcases C.nonempty 0 with ⟨x, _⟩
    exact ⟨x⟩
  letI : Nonempty α := hα
  have hFtop : Tendsto C.sets atTop atTop := quotientCutoffs_tendsto_atTop C
  have htail : Tendsto (fun j =>
      ∑' x : {x : α // x ∉ C.sets j}, w x.1) atTop (𝓝 0) := by
    have h := (tendsto_tsum_compl_atTop_zero w).comp hFtop
    change Tendsto (fun j =>
      ∑' x : {x : α // x ∉ C.sets j}, w x.1) atTop (𝓝 0) at h
    exact h
  have htv (j : ℕ) : quotientCutoffTV w (C.sets j) =
      quotientOmittedMass w (C.sets j) :=
    quotientCutoffTV_eq_omitted w hw hwpos
      (C.sets j) (C.nonempty j)
  have hZ : 0 < quotientAtomPartition w := by
    have hSpos : 0 < ∑ x ∈ C.sets 0, w x := by
      apply Finset.sum_pos
      · intro x hx
        exact hwpos x
      · exact C.nonempty 0
    have hSle : (∑ x ∈ C.sets 0, w x) ≤ quotientAtomPartition w := by
      unfold quotientAtomPartition
      exact hw.sum_le_tsum (C.sets 0) (fun x _ => (hwpos x).le)
    exact lt_of_lt_of_le hSpos hSle
  have htailNorm : Tendsto (fun j => quotientOmittedMass w (C.sets j))
      atTop (𝓝 0) := by
    have hdiv := htail.div_const (quotientAtomPartition w)
    have hdiv' : Tendsto (fun j =>
        (∑' x : {x : α // x ∉ C.sets j}, w x.1) / quotientAtomPartition w)
        atTop (𝓝 0) := by simpa using hdiv
    apply hdiv'.congr'
    filter_upwards with j
    unfold quotientOmittedMass quotientAtomMass
    rw [tsum_div_const]
  have htvConv : Tendsto (fun j => quotientCutoffTV w (C.sets j))
      atTop (𝓝 0) := by
    apply htailNorm.congr'
    filter_upwards with j
    exact (htv j).symm
  exact ⟨htv, htvConv⟩

end TiltedIsing.Impl.Tetris

end
