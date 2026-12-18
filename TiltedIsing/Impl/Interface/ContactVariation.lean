-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.Perturbation

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.Set.SymmDiff

/-!
# Anchored variation bounds

This proves `eq:interface-contact-variation` from the anchored contact norm,
§3.3.5 [`sec:interface-perturbations`].  Restrictions are represented by a predicate
on labels; terms outside the predicate are zero, which is the contact sum over the
restricted label family.
-/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris
open scoped symmDiff

noncomputable local instance {C₀ : ℕ} (F : InterfaceContactFamily C₀) (w : Option F.Sector) :
    DecidableEq (F.Plaquette w) := Classical.decEq _

/-- The contact summand after restricting a label family
(eq. (3.27) [`eq:interface-contact-functional`]). -/
noncomputable def restrictedContactTerm {C₀ : ℕ} (F : InterfaceContactFamily C₀)
    (t : ℝ) (w : Option F.Sector) (keep : F.Label w → Prop)
    (I : Finset (F.Plaquette w)) (x : F.Label w) : ℝ := by
  classical
  exact if keep x then contactActivity F t w x * contactIndicator F w x I else 0

/-- The restricted contact functional, summed over the countable label family. -/
noncomputable def restrictedContactEnergy {C₀ : ℕ} (F : InterfaceContactFamily C₀)
    (t : ℝ) (w : Option F.Sector) (keep : F.Label w → Prop)
    (I : Finset (F.Plaquette w)) : ℝ := by
  classical
  letI : Countable (F.Label w) := F.countableLabel w
  exact ∑' x, restrictedContactTerm F t w keep I x

/-- The contact indicator for an arbitrary set of plaquettes. -/
noncomputable def contactSetIndicator {C₀ : ℕ} (F : InterfaceContactFamily C₀)
    (w : Option F.Sector) (x : F.Label w) (I : Set (F.Plaquette w)) : ℝ := by
  classical
  exact if ∃ p, p ∈ I ∧ p ∈ F.carrier w x then 1 else 0

/-- The summand defining the change of planar energy for a finite modification of an
arbitrary reference interface. -/
noncomputable def restrictedPlaneContactDifferenceTerm {C₀ : ℕ}
    (F : InterfaceContactFamily C₀) (t : ℝ) (keep : F.Label none → Prop)
    (I J : Set (F.Plaquette none)) (x : F.Label none) : ℝ := by
  classical
  exact if keep x then contactActivity F t none x *
    (contactSetIndicator F none x I - contactSetIndicator F none x J) else 0

/-- The plane energy difference, defined by the convergent termwise difference sum. -/
noncomputable def restrictedPlaneContactDifferenceEnergy {C₀ : ℕ}
    (F : InterfaceContactFamily C₀) (t : ℝ) (keep : F.Label none → Prop)
    (I J : Set (F.Plaquette none)) : ℝ := by
  classical
  letI : Countable (F.Label none) := F.countableLabel none
  exact ∑' x, restrictedPlaneContactDifferenceTerm F t keep I J x

/-- The nonnegative summand anchored at one plaquette. -/
private noncomputable def contactAnchorTerm {C₀ : ℕ} (F : InterfaceContactFamily C₀)
    (t : ℝ) (w : Option F.Sector) (x : F.Label w) (p : F.Plaquette w) : ENNReal := by
  exact if p ∈ F.carrier w x then
    ENNReal.ofReal |F.coefficient w x| *
      ENNReal.ofReal (Real.exp (-(3 * t * (F.mass w x : ℝ) / 4))) else 0

/-- The anchor summand is the integrand in `anchoredContactLoad`. -/
private theorem tsum_contactAnchorTerm {C₀ : ℕ} (F : InterfaceContactFamily C₀)
    (t : ℝ) (w : Option F.Sector) (p : F.Plaquette w) :
    ∑' x, contactAnchorTerm F t w x p = anchoredContactLoad F t w p := by
  classical
  unfold anchoredContactLoad
  apply tsum_congr
  intro x
  simp [contactAnchorTerm]

private theorem tsum_finset_contactAnchor {α β : Type*} [Countable α] [DecidableEq β]
    (E : Finset β) (f : α → β → ENNReal) :
    (∑' x, ∑ p ∈ E, f x p) = ∑ p ∈ E, ∑' x, f x p := by
  classical
  induction E using Finset.induction_on with
  | empty => simp
  | @insert p E hp ih =>
      simp only [Finset.sum_insert hp]
      rw [ENNReal.tsum_add, ih]

/-- A summand supported by a finite set of contacted plaquettes has absolute mass
bounded by the total anchored load on those plaquettes. -/
private theorem contactSeriesBound {C₀ : ℕ} (F : InterfaceContactFamily C₀)
    (C c t₀ t : ℝ) (hC : 0 < C) (hc : 0 < c)
    (hNorm : interfaceContactNorm C c t₀ F) (ht : t₀ ≤ t)
    (w : Option F.Sector) (E : Finset (F.Plaquette w))
    (g : F.Label w → ℝ)
    (hsize : ∀ x, |g x| ≤ |F.coefficient w x| *
      Real.exp (-(3 * t * (F.mass w x : ℝ) / 4)))
    (hsupport : ∀ x, g x ≠ 0 → ∃ p, p ∈ E ∧ p ∈ F.carrier w x) :
    Summable g ∧
      (∑' x, |g x| ≤ (E.card : ℝ) * (C * Real.exp (-c * t))) := by
  classical
  letI : Countable (F.Label w) := F.countableLabel w
  let ε : ℝ := C * Real.exp (-c * t)
  have hε : 0 ≤ ε := by positivity
  have hload (p : F.Plaquette w) :
      anchoredContactLoad F t w p ≤ ENNReal.ofReal ε := by
    exact hNorm t ht w p
  have hpoint (x : F.Label w) : ENNReal.ofReal |g x| ≤
      ∑ p ∈ E, contactAnchorTerm F t w x p := by
    by_cases hx : g x = 0
    · simp [hx]
    · obtain ⟨p, hpE, hpx⟩ := hsupport x hx
      have hterm : ENNReal.ofReal |g x| ≤ contactAnchorTerm F t w x p := by
        simp only [contactAnchorTerm, if_pos hpx]
        have he : 0 ≤ Real.exp (-(3 * t * (F.mass w x : ℝ) / 4)) := (Real.exp_pos _).le
        calc
          ENNReal.ofReal |g x| ≤
              ENNReal.ofReal (|F.coefficient w x| *
                Real.exp (-(3 * t * (F.mass w x : ℝ) / 4))) :=
            ENNReal.ofReal_le_ofReal (hsize x)
          _ = ENNReal.ofReal |F.coefficient w x| *
              ENNReal.ofReal (Real.exp (-(3 * t * (F.mass w x : ℝ) / 4))) := by
            rw [ENNReal.ofReal_mul (abs_nonneg _)]
      calc
        ENNReal.ofReal |g x| ≤ contactAnchorTerm F t w x p := hterm
        _ ≤ ∑ q ∈ E, contactAnchorTerm F t w x q := by
          exact Finset.single_le_sum (fun q hq => bot_le) hpE
  have hsum : (∑' x, ENNReal.ofReal |g x|) ≤
      ∑ p ∈ E, anchoredContactLoad F t w p := by
    calc
      _ ≤ ∑' x, ∑ p ∈ E, contactAnchorTerm F t w x p :=
        ENNReal.tsum_le_tsum hpoint
      _ = ∑ p ∈ E, ∑' x, contactAnchorTerm F t w x p := by
        exact tsum_finset_contactAnchor E (fun x p => contactAnchorTerm F t w x p)
      _ = ∑ p ∈ E, anchoredContactLoad F t w p := by
        simp_rw [tsum_contactAnchorTerm]
  have hsum' : (∑' x, ENNReal.ofReal |g x|) ≤
      ENNReal.ofReal ((E.card : ℝ) * ε) := by
    calc
      _ ≤ ∑ p ∈ E, anchoredContactLoad F t w p := hsum
      _ ≤ ∑ p ∈ E, ENNReal.ofReal ε := Finset.sum_le_sum fun p hp => hload p
      _ = ENNReal.ofReal ((E.card : ℝ) * ε) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hε)]
        simp [Finset.sum_const, nsmul_eq_mul]
  have hne : (∑' x, ENNReal.ofReal |g x|) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum'
  have hne' : (∑' x, ‖g x‖ₑ) ≠ ⊤ := by
    have heq : (∑' x, ‖g x‖ₑ) = ∑' x, ENNReal.ofReal |g x| := by
      apply tsum_congr
      intro x
      exact Real.enorm_eq_ofReal_abs (g x)
    rw [heq]
    exact hne
  have hSummable : Summable g := by
    exact ((tsum_enorm_ne_top_iff_summable_norm).mp hne').of_norm
  have hreal : (∑' x, ENNReal.ofReal |g x|).toReal = ∑' x, |g x| := by
    rw [ENNReal.tsum_toReal_eq]
    · simp
    · intro x
      exact ENNReal.ofReal_ne_top
  have hrealBound : (∑' x, |g x|) ≤ ((E.card : ℝ) * ε) := by
    rw [← hreal]
    have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum'
    rw [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hε)] at hmono
    exact hmono
  exact ⟨hSummable, by simpa [ε] using hrealBound⟩

/-- A restricted contact term is charged to a plaquette in its contact support. -/
private theorem restrictedContactTerm_support {C₀ : ℕ} (F : InterfaceContactFamily C₀)
    (t : ℝ) (w : Option F.Sector) (keep : F.Label w → Prop)
    (I : Finset (F.Plaquette w)) (x : F.Label w)
    (h : restrictedContactTerm F t w keep I x ≠ 0) :
    ∃ p, p ∈ I ∧ p ∈ F.carrier w x := by
  classical
  by_cases hk : keep x
  · by_cases hi : ∃ p, p ∈ I ∧ p ∈ F.carrier w x
    · exact hi
    · have hz : contactIndicator F w x I = 0 := by simp [contactIndicator, hi]
      simp [restrictedContactTerm, hk, hz] at h
  · simp [restrictedContactTerm, hk] at h

/-- The absolute activity is bounded by the weaker exponential from the anchored norm. -/
private theorem restrictedContactTerm_size {C₀ : ℕ} (F : InterfaceContactFamily C₀)
    (t : ℝ) (ht : 0 ≤ t) (w : Option F.Sector) (keep : F.Label w → Prop)
    (I : Finset (F.Plaquette w)) (x : F.Label w) :
    |restrictedContactTerm F t w keep I x| ≤
      |F.coefficient w x| * Real.exp (-(3 * t * (F.mass w x : ℝ) / 4)) := by
  classical
  by_cases hk : keep x
  · by_cases hi : ∃ p, p ∈ I ∧ p ∈ F.carrier w x
    · have hindicator : contactIndicator F w x I = 1 := by simp [contactIndicator, hi]
      simp only [restrictedContactTerm, if_pos hk]
      have hm : 0 ≤ (F.mass w x : ℝ) := Nat.cast_nonneg _
      have he : (-t) * (F.mass w x : ℝ) ≤ -(3 * t * (F.mass w x : ℝ) / 4) := by
        nlinarith
      have hexp := Real.exp_le_exp.mpr he
      simpa [contactActivity, hindicator, abs_mul, abs_of_nonneg (Real.exp_nonneg _)] using
        (mul_le_mul_of_nonneg_left hexp (abs_nonneg (F.coefficient w x)))
    · have hz : contactIndicator F w x I = 0 := by simp [contactIndicator, hi]
      simp [restrictedContactTerm, hk, hz]
      positivity
  · simp [restrictedContactTerm, hk]
    positivity

/-- The difference of two contact indicators is supported on the symmetric difference. -/
private theorem contactIndicator_diff_support {C₀ : ℕ} (F : InterfaceContactFamily C₀)
    (w : Option F.Sector) (x : F.Label w) (I J : Finset (F.Plaquette w))
    (h : contactIndicator F w x I - contactIndicator F w x J ≠ 0) :
    ∃ p, p ∈ (I \ J) ∪ (J \ I) ∧ p ∈ F.carrier w x := by
  classical
  by_cases hi : ∃ p, p ∈ I ∧ p ∈ F.carrier w x
  · by_cases hj : ∃ p, p ∈ J ∧ p ∈ F.carrier w x
    · exfalso
      simp [contactIndicator, hi, hj] at h
    · obtain ⟨p, hpI, hpX⟩ := hi
      have hpJ : p ∉ J := by
        intro hp
        exact hj ⟨p, hp, hpX⟩
      exact ⟨p, by simp [hpI, hpJ], hpX⟩
  · by_cases hj : ∃ p, p ∈ J ∧ p ∈ F.carrier w x
    · obtain ⟨p, hpJ, hpX⟩ := hj
      have hpI : p ∉ I := by
        intro hp
        exact hi ⟨p, hp, hpX⟩
      exact ⟨p, by simp [hpJ, hpI], hpX⟩
    · exfalso
      simp [contactIndicator, hi, hj] at h

/-- A changed contact indicator for set interfaces has a witness in their symmetric
difference. -/
private theorem contactSetIndicator_diff_support {C₀ : ℕ} (F : InterfaceContactFamily C₀)
    (x : F.Label none) (I J : Set (F.Plaquette none))
    (h : contactSetIndicator F none x I - contactSetIndicator F none x J ≠ 0) :
    ∃ p, p ∈ I ∆ J ∧ p ∈ F.carrier none x := by
  classical
  by_cases hi : ∃ p, p ∈ I ∧ p ∈ F.carrier none x
  · by_cases hj : ∃ p, p ∈ J ∧ p ∈ F.carrier none x
    · exfalso
      simp [contactSetIndicator, hi, hj] at h
    · obtain ⟨p, hpI, hpX⟩ := hi
      have hpJ : p ∉ J := by
        intro hp
        exact hj ⟨p, hp, hpX⟩
      refine ⟨p, ?_, hpX⟩
      exact Set.mem_symmDiff.mpr (Or.inl ⟨hpI, hpJ⟩)
  · by_cases hj : ∃ p, p ∈ J ∧ p ∈ F.carrier none x
    · obtain ⟨p, hpJ, hpX⟩ := hj
      have hpI : p ∉ I := by
        intro hp
        exact hi ⟨p, hp, hpX⟩
      refine ⟨p, ?_, hpX⟩
      exact Set.mem_symmDiff.mpr (Or.inr ⟨hpJ, hpI⟩)
    · exfalso
      simp [contactSetIndicator, hi, hj] at h

/-- Set-interface perturbation terms obey the same label bound as the finite-interface terms. -/
private theorem restrictedPlaneContactDifferenceTerm_size {C₀ : ℕ}
    (F : InterfaceContactFamily C₀) (t : ℝ) (ht : 0 ≤ t)
    (keep : F.Label none → Prop) (I J : Set (F.Plaquette none)) (x : F.Label none) :
    |restrictedPlaneContactDifferenceTerm F t keep I J x| ≤
      |F.coefficient none x| * Real.exp (-(3 * t * (F.mass none x : ℝ) / 4)) := by
  classical
  by_cases hk : keep x
  · simp only [restrictedPlaneContactDifferenceTerm, if_pos hk]
    have hdelta : |contactSetIndicator F none x I - contactSetIndicator F none x J| ≤ 1 := by
      unfold contactSetIndicator
      split_ifs <;> norm_num
    have hm : 0 ≤ (F.mass none x : ℝ) := Nat.cast_nonneg _
    have he : -(t * (F.mass none x : ℝ)) ≤ -(3 * t * (F.mass none x : ℝ) / 4) := by
      nlinarith
    have hexp : Real.exp (-(t * (F.mass none x : ℝ))) ≤
        Real.exp (-(3 * t * (F.mass none x : ℝ) / 4)) := Real.exp_le_exp.mpr he
    calc
      |contactActivity F t none x *
          (contactSetIndicator F none x I - contactSetIndicator F none x J)| =
          |contactActivity F t none x| *
            |contactSetIndicator F none x I - contactSetIndicator F none x J| := abs_mul _ _
      _ ≤ |contactActivity F t none x| := by
        simpa using mul_le_mul_of_nonneg_left hdelta (abs_nonneg _)
      _ = |F.coefficient none x| * Real.exp (-(t * (F.mass none x : ℝ))) := by
        simp [contactActivity, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      _ ≤ |F.coefficient none x| *
          Real.exp (-(3 * t * (F.mass none x : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
  · simp [restrictedPlaneContactDifferenceTerm, hk]
    positivity

/-- A nonzero set-interface difference term is anchored in the symmetric difference. -/
private theorem restrictedPlaneContactDifferenceTerm_support {C₀ : ℕ}
    (F : InterfaceContactFamily C₀) (t : ℝ) (keep : F.Label none → Prop)
    (I J : Set (F.Plaquette none)) (x : F.Label none)
    (h : restrictedPlaneContactDifferenceTerm F t keep I J x ≠ 0) :
    ∃ p, p ∈ I ∆ J ∧ p ∈ F.carrier none x := by
  classical
  by_cases hk : keep x
  · apply contactSetIndicator_diff_support F x I J
    intro hzero
    apply h
    simp [restrictedPlaneContactDifferenceTerm, hk, hzero]
  · simp [restrictedPlaneContactDifferenceTerm, hk] at h

private theorem abs_tsum_real_le_tsum_abs {α : Type*} [Countable α] (g : α → ℝ)
    (hg : Summable g) : |∑' x, g x| ≤ ∑' x, |g x| := by
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hg.norm

/-- Anchored energy and variation estimates for every restriction of the labels
(§3.3.5 [`sec:interface-perturbations`]).  The sums of absolute summands are included to justify
the rearrangements used by the source. -/
theorem interfaceContactVariation {C₀ : ℕ} (F : InterfaceContactFamily C₀)
    (C c t₀ : ℝ) (hC : 0 < C) (hc : 0 < c) (ht₀ : 0 < t₀)
    (hNorm : interfaceContactNorm C c t₀ F)
    (t : ℝ) (ht : t₀ ≤ t) (w : Option F.Sector)
    (keep : F.Label w → Prop)
    (planeKeep : F.Label none → Prop)
    (I J : Finset (F.Plaquette w)) :
    |restrictedContactEnergy F t w keep I| ≤
        (I.card : ℝ) * (C * Real.exp (-c * t)) ∧
    (∑' x, |restrictedContactTerm F t w keep I x|) ≤
        (I.card : ℝ) * (C * Real.exp (-c * t)) ∧
    |restrictedContactEnergy F t w keep I -
      restrictedContactEnergy F t w keep J| ≤
        (((I \ J) ∪ (J \ I)).card : ℝ) * (C * Real.exp (-c * t)) ∧
    (∑' x, |restrictedContactTerm F t w keep I x -
      restrictedContactTerm F t w keep J x|) ≤
        (((I \ J) ∪ (J \ I)).card : ℝ) * (C * Real.exp (-c * t)) ∧
    (∀ (I J : Set (F.Plaquette none)) (hFinite : (I ∆ J).Finite),
      |restrictedPlaneContactDifferenceEnergy F t planeKeep I J| ≤
          ((hFinite.toFinset.card : ℝ) * (C * Real.exp (-c * t))) ∧
      (∑' x, |restrictedPlaneContactDifferenceTerm F t planeKeep I J x|) ≤
          ((hFinite.toFinset.card : ℝ) * (C * Real.exp (-c * t)))) ∧
    Summable (restrictedContactTerm F t w keep I) ∧
    Summable (fun x => restrictedContactTerm F t w keep I x -
      restrictedContactTerm F t w keep J x) ∧
    (∀ (I J : Set (F.Plaquette none)) (hFinite : (I ∆ J).Finite),
      Summable (restrictedPlaneContactDifferenceTerm F t planeKeep I J)) := by
  classical
  letI : Countable (F.Label w) := F.countableLabel w
  have ht_nonneg : 0 ≤ t := le_trans (le_of_lt ht₀) ht
  have hEnergy := contactSeriesBound F C c t₀ t hC hc
    hNorm ht w I (restrictedContactTerm F t w keep I)
    (restrictedContactTerm_size F t ht_nonneg w keep I)
    (restrictedContactTerm_support F t w keep I)
  have hDiffSize (x : F.Label w) :
      |restrictedContactTerm F t w keep I x - restrictedContactTerm F t w keep J x| ≤
        |F.coefficient w x| * Real.exp (-(3 * t * (F.mass w x : ℝ) / 4)) := by
    by_cases hk : keep x
    · simp only [restrictedContactTerm, if_pos hk]
      change |contactActivity F t w x * contactIndicator F w x I -
        contactActivity F t w x * contactIndicator F w x J| ≤ _
      have hdelta : |contactIndicator F w x I - contactIndicator F w x J| ≤ 1 := by
        unfold contactIndicator
        split_ifs <;> norm_num
      have hm : 0 ≤ (F.mass w x : ℝ) := Nat.cast_nonneg _
      have he : -(t * (F.mass w x : ℝ)) ≤ -(3 * t * (F.mass w x : ℝ) / 4) := by nlinarith
      have hexp : Real.exp (-(t * (F.mass w x : ℝ))) ≤
          Real.exp (-(3 * t * (F.mass w x : ℝ) / 4)) := Real.exp_le_exp.mpr he
      calc
        |contactActivity F t w x * contactIndicator F w x I -
            contactActivity F t w x * contactIndicator F w x J| =
            |contactActivity F t w x| *
              |contactIndicator F w x I - contactIndicator F w x J| := by
          rw [← mul_sub, abs_mul]
        _ ≤ |contactActivity F t w x| := by
          simpa using mul_le_mul_of_nonneg_left hdelta (abs_nonneg _)
        _ = |F.coefficient w x| * Real.exp (-(t * (F.mass w x : ℝ))) := by
          simp [contactActivity, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
        _ ≤ |F.coefficient w x| *
            Real.exp (-(3 * t * (F.mass w x : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
    · simp [restrictedContactTerm, hk]
      positivity
  have hDiffSupport (x : F.Label w)
    (hx : restrictedContactTerm F t w keep I x - restrictedContactTerm F t w keep J x ≠ 0) :
      ∃ p, p ∈ (I \ J) ∪ (J \ I) ∧ p ∈ F.carrier w x := by
    by_cases hk : keep x
    · apply contactIndicator_diff_support F w x I J
      intro hzero
      apply hx
      calc
        restrictedContactTerm F t w keep I x - restrictedContactTerm F t w keep J x =
            contactActivity F t w x *
              (contactIndicator F w x I - contactIndicator F w x J) := by
          simp [restrictedContactTerm, hk]
          ring
        _ = 0 := by rw [hzero]; simp
    · simp [restrictedContactTerm, hk] at hx
  have hDiff := contactSeriesBound F C c t₀ t hC hc
    hNorm ht w ((I \ J) ∪ (J \ I))
    (fun x => restrictedContactTerm F t w keep I x - restrictedContactTerm F t w keep J x)
    hDiffSize hDiffSupport
  have hsubSummable : Summable (restrictedContactTerm F t w keep I) := hEnergy.1
  have hsubSummable' : Summable (restrictedContactTerm F t w keep J) := by
    have hJ := contactSeriesBound F C c t₀ t hC hc
      hNorm ht w J (restrictedContactTerm F t w keep J)
      (restrictedContactTerm_size F t ht_nonneg w keep J)
      (restrictedContactTerm_support F t w keep J)
    exact hJ.1
  have hsumDiff : (∑' x, restrictedContactTerm F t w keep I x) -
      (∑' x, restrictedContactTerm F t w keep J x) =
      ∑' x, (restrictedContactTerm F t w keep I x - restrictedContactTerm F t w keep J x) :=
    (hsubSummable.hasSum.sub hsubSummable'.hasSum).tsum_eq.symm
  have hEnergyAbs : |∑' x, restrictedContactTerm F t w keep I x| ≤
      ∑' x, |restrictedContactTerm F t w keep I x| := by
    exact abs_tsum_real_le_tsum_abs _ hEnergy.1
  have hDiffAbs : |∑' x, (restrictedContactTerm F t w keep I x -
      restrictedContactTerm F t w keep J x)| ≤
      ∑' x, |restrictedContactTerm F t w keep I x - restrictedContactTerm F t w keep J x| := by
    exact abs_tsum_real_le_tsum_abs _ hDiff.1
  refine ⟨?_, hEnergy.2, ?_, hDiff.2, ?_, hEnergy.1, hDiff.1, ?_⟩
  · simpa [restrictedContactEnergy, mul_comm] using hEnergyAbs.trans hEnergy.2
  · change |(∑' x, restrictedContactTerm F t w keep I x) -
      (∑' x, restrictedContactTerm F t w keep J x)| ≤ _
    rw [hsumDiff]
    simpa [mul_comm] using hDiffAbs.trans hDiff.2
  · intro I J hFinite
    letI : Countable (F.Label none) := F.countableLabel none
    let E : Finset (F.Plaquette none) := hFinite.toFinset
    let g : F.Label none → ℝ := restrictedPlaneContactDifferenceTerm F t planeKeep I J
    have hBound := contactSeriesBound F C c t₀ t hC hc hNorm ht none E g
      (restrictedPlaneContactDifferenceTerm_size F t ht_nonneg planeKeep I J)
      (by
        intro x hx
        obtain ⟨p, hpDiff, hpCarrier⟩ :=
          restrictedPlaneContactDifferenceTerm_support F t planeKeep I J x hx
        have hpE : p ∈ E := by
          change p ∈ (hFinite.toFinset : Finset (F.Plaquette none))
          exact hFinite.mem_toFinset.mpr hpDiff
        exact ⟨p, by simpa [E] using hpE, hpCarrier⟩)
    have hAbs : |∑' x, g x| ≤ ∑' x, |g x| :=
      abs_tsum_real_le_tsum_abs _ hBound.1
    have hCard : (E.card : ℝ) * (C * Real.exp (-c * t)) =
        ((hFinite.toFinset.card : ℝ) * (C * Real.exp (-c * t))) := by
      simp [E]
    constructor
    · change |∑' x, g x| ≤ _
      rw [hCard]
      exact hAbs.trans (by simpa [E] using hBound.2)
    · change (∑' x, |g x|) ≤ _
      rw [hCard]
      exact by simpa [E] using hBound.2
  · intro I J hFinite
    letI : Countable (F.Label none) := F.countableLabel none
    let E : Finset (F.Plaquette none) := hFinite.toFinset
    exact (contactSeriesBound F C c t₀ t hC hc hNorm ht none E
      (restrictedPlaneContactDifferenceTerm F t planeKeep I J)
      (restrictedPlaneContactDifferenceTerm_size F t ht_nonneg planeKeep I J)
      (by
        intro x hx
        obtain ⟨p, hpDiff, hpCarrier⟩ :=
          restrictedPlaneContactDifferenceTerm_support F t planeKeep I J x hx
        have hpE : p ∈ E := by
          change p ∈ (hFinite.toFinset : Finset (F.Plaquette none))
          exact hFinite.mem_toFinset.mpr hpDiff
        exact ⟨p, by simpa [E] using hpE, hpCarrier⟩)).1

end TiltedIsing.Impl.Interface

end
