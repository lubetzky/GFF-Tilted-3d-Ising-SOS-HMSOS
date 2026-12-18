-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeZeroTransferCycle
public import TiltedIsing.Impl.RG.ReferenceLatticeShortCycle
public import TiltedIsing.Impl.RG.ReferenceLatticePairCycle
public import TiltedIsing.Impl.RG.ReferenceLatticeCycleConservation
public import TiltedIsing.Impl.RG.ReferenceLatticeCycleChirality
public import TiltedIsing.Impl.RG.ReferenceLatticeBubbleAngular
import Mathlib.Tactic

/-! # Fixed-transfer cycle limits conditional on the zero bubble -/

public section

open Classical Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

private theorem latticeCycleLimit_aux
    {A : Type*} [Fintype A] [DecidableEq A]
    (profile : ReferenceLatticeProfile) (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det ≠ 0)
    (hzeroBubble : ∀ ω : Bool, ∃ c : ℂ, Tendsto (fun N => referenceLatticeTorusBubble profile M hM N ω 0) atTop (𝓝 c)) (χ : A → Bool) (p : A → ℤ × ℤ) (a : A) :
    let D := fun N i => referenceLatticeCarrierDensityMatrix (referenceLatticeDatum profile M hM N) (χ i) (p i)
    let G := fun N i => (referenceLatticeDatum profile M hM N).volume * (referenceLatticeDatum profile M hM N).multiplier
      (referenceLatticeCarrierDecode (referenceLatticeDatum profile M hM N) i).1 (referenceLatticeCarrierDecode (referenceLatticeDatum profile M hM N) i).2
    ∃ c : ℂ, Tendsto (fun N => referenceDensityGroupedCycleWeight (D N) (G N))
      atTop (𝓝 c) ∧
      (Fintype.card A = 1 → c = 0) ∧
      ((∑ i, p i) ≠ 0 → c = 0) ∧
      (3 ≤ Fintype.card A → (∃ i, p i ≠ 0) → c = 0) := by
  intro D G
  have hzero (h : ∀ N, referenceDensityGroupedCycleWeight (D N) (G N) = 0) :
      Tendsto (fun N => referenceDensityGroupedCycleWeight (D N) (G N)) atTop (𝓝 0) := by
    simpa only [h] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
  by_cases htotal : (∑ i, p i) = 0
  swap
  · exact ⟨0, hzero (fun N =>
      referenceLatticeCarrierGroupedCycleWeight_eq_zero_of_totalTransfer_ne_zero (referenceLatticeDatum profile M hM N) χ p htotal),
      fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  by_cases hχ : ∀ i, χ i = χ a
  swap
  · obtain ⟨b, hb⟩ := not_forall.mp hχ
    refine ⟨0, hzero (fun N => ?_), fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
    exact referenceLatticeCarrierGroupedCycleWeight_eq_zero_of_mixedChirality
      (referenceLatticeDatum profile M hM N) χ p ⟨b, a, hb⟩
  by_cases hcard1 : Fintype.card A = 1
  · exact ⟨0, hzero (fun N =>
      referenceLatticeGroupedCycleWeight_eq_zero_of_card_eq_one profile M hM N χ p hcard1 a),
      fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  have hχ' : χ = fun _ => χ a := funext hχ
  by_cases hcard2 : Fintype.card A = 2
  · letI : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨b, hba⟩ := exists_ne a
    have hab := hba.symm
    have hfin : ({a, b} : Finset A) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_univ, hcard2]
      simp [hab]
    have hb : p b = -p a := by
      rw [← hfin, Finset.sum_insert (by simp [hab]), Finset.sum_singleton] at htotal
      exact eq_neg_of_add_eq_zero_right htotal
    have hp : p = fun i => if i = a then p a else -p a := by
      funext i
      have hi : i ∈ ({a, b} : Finset A) := hfin.symm ▸ Finset.mem_univ i
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp
      · have hi' : i = b := Finset.mem_singleton.mp hi
        subst i
        simp [hba, hb]
    have hcut (N : ℕ) : referenceDensityGroupedCycleWeight (D N) (G N) =
        -((referenceLatticeDatum profile M hM 0).volume⁻¹ * referenceLatticeTorusBubble profile M hM N (χ a) (p a)) := by
      dsimp only [D, G]
      conv_lhs => rw [hχ', hp]
      exact referenceLatticeGroupedCycleWeight_eq_pairBubble profile M hM N (χ a) hcard2 a b hab (p a)
    have hlim : ∃ c : ℂ, Tendsto (fun N => referenceDensityGroupedCycleWeight (D N) (G N))
        atTop (𝓝 c) := by
      by_cases hpa : p a = 0
      · obtain ⟨c, hc⟩ := hzeroBubble (χ a)
        simp_rw [hcut, hpa]
        exact ⟨_, (hc.const_mul _).neg⟩
      · simp_rw [hcut]
        exact ⟨_, ((referenceLatticeTorusBubble_tendsto_explicit profile M hM (χ a) (p a) hpa).const_mul _).neg⟩
    obtain ⟨c, hc⟩ := hlim
    exact ⟨c, hc, fun h => False.elim (hcard1 h), fun h => False.elim (h htotal),
      fun hx => False.elim (by omega)⟩
  have hlen : 3 ≤ Fintype.card A := by
    haveI : Nonempty A := ⟨a⟩
    have hpos := Fintype.card_pos (α := A)
    omega
  by_cases hp : ∃ i, p i ≠ 0
  · obtain ⟨i, hi⟩ := hp
    refine ⟨0, ?_, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
    dsimp only [D, G]
    rw [hχ']
    exact referenceLatticeGroupedCycleWeight_tendsto_zero_of_nonzeroTransfer
      profile M hM (χ a) p hlen htotal i hi
  · have hp' : p = 0 := funext fun i => not_not.mp (fun h => hp ⟨i, h⟩)
    have hlim : ∃ c : ℂ, Tendsto (fun N => referenceDensityGroupedCycleWeight (D N) (G N))
        atTop (𝓝 c) := by
      dsimp only [D, G]
      rw [hχ', hp']
      exact referenceLatticeGroupedCycleWeight_tendsto_of_zeroTransfers profile M hM (χ a) hlen a
    obtain ⟨c, hc⟩ := hlim
    exact ⟨c, hc, fun h => False.elim (hcard1 h), fun h => False.elim (h htotal),
      fun _ h => False.elim (hp h)⟩

/-- At fixed choices of the external and interaction transfers, the
actual free-cycle limits obey the singleton, pair, and higher-cycle
rules. This statement covers the two-source chain and the higher-source
cancellation using the same cycle coefficients. -/
theorem referenceLatticeTorusCycleLimits_of_zeroBubble
    (profile : ReferenceLatticeProfile) (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det ≠ 0)
    (hzeroBubble : ∀ ω : Bool, ∃ c : ℂ, Tendsto (fun N => referenceLatticeTorusBubble profile M hM N ω 0) atTop (𝓝 c)) {q : ℕ} (χ : Fin q → Bool) (p : Fin q → ℤ × ℤ) :
    let D := fun N i => referenceLatticeCarrierDensityMatrix (referenceLatticeDatum profile M hM N) (χ i) (p i)
    let G := fun N i => (referenceLatticeDatum profile M hM N).volume * (referenceLatticeDatum profile M hM N).multiplier
      (referenceLatticeCarrierDecode (referenceLatticeDatum profile M hM N) i).1 (referenceLatticeCarrierDecode (referenceLatticeDatum profile M hM N) i).2
    let P (σ : Equiv.Perm (Fin q)) := Equiv.Perm.SameCycle.setoid σ
    ∃ A : (S : Setoid (Fin q)) → Quotient S → ℂ,
      (∀ (σ : Equiv.Perm (Fin q)) (j : Quotient (P σ)),
        Tendsto (fun N => referenceDensityGroupedCycleWeight
          (fun i : {i : Fin q // Quotient.mk (P σ) i = j} => D N i.val)
          (G N)) atTop (𝓝 (A (P σ) j))) ∧
      (∀ (σ : Equiv.Perm (Fin q)) i, σ i = i → A (P σ) (Quotient.mk _ i) = 0) ∧
      (∀ (σ : Equiv.Perm (Fin q)) i, σ (σ i) = i →
        A (P σ) (Quotient.mk _ i) ≠ 0 → p (σ i) = -p i) ∧
      (∀ (σ : Equiv.Perm (Fin q)) i, σ (σ i) ≠ i → p i ≠ 0 →
        A (P σ) (Quotient.mk _ i) = 0) := by
  intro D G P
  let B (S : Setoid (Fin q)) (j : Quotient S) := {i : Fin q // Quotient.mk S i = j}
  have hlim (S : Setoid (Fin q)) (j : Quotient S) :
      ∃ c : ℂ, Tendsto (fun N => referenceDensityGroupedCycleWeight
        (fun i : B S j => D N i.val) (G N)) atTop (𝓝 c) ∧
        (Fintype.card (B S j) = 1 → c = 0) ∧
        ((∑ i : B S j, p i.val) ≠ 0 → c = 0) ∧
        (3 ≤ Fintype.card (B S j) → (∃ i : B S j, p i.val ≠ 0) → c = 0) := by
    obtain ⟨i, hi⟩ := Quotient.exists_rep j
    exact latticeCycleLimit_aux profile M hM hzeroBubble (fun i : B S j => χ i.val)
      (fun i : B S j => p i.val) ⟨i, hi⟩
  choose A hA using hlim
  have hc (σ : Equiv.Perm (Fin q)) (i : Fin q) :
      Quotient.mk (P σ) (σ i) = Quotient.mk (P σ) i :=
    Quotient.sound (Equiv.Perm.SameCycle.refl σ i).apply_right.symm
  have hc₂ (σ : Equiv.Perm (Fin q)) (i : Fin q) :
      Quotient.mk (P σ) (σ (σ i)) = Quotient.mk (P σ) i := (hc σ (σ i)).trans (hc σ i)
  have hs₁ (σ : Equiv.Perm (Fin q)) (i : Fin q) (hi : σ i = i) :
      A (P σ) (Quotient.mk _ i) = 0 := by
    apply (hA _ _).2.1
    let a : B (P σ) (Quotient.mk _ i) := ⟨i, rfl⟩
    have hU : ({a} : Finset (B (P σ) (Quotient.mk _ i))) = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro b
      have hb : σ.SameCycle i b.val := Quotient.exact b.property.symm
      obtain ⟨n, hn⟩ := hb
      simp only [Finset.mem_singleton]
      exact Subtype.ext (hn.symm.trans (Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hi n))
    rw [← Finset.card_univ, ← hU, Finset.card_singleton]
  refine ⟨A, (fun σ j => (hA (P σ) j).1), hs₁, ?_, ?_⟩
  · intro σ i hi hne
    have hne' : σ i ≠ i := fun he => hne (hs₁ σ i he)
    let a : B (P σ) (Quotient.mk _ i) := ⟨i, rfl⟩
    let b : B (P σ) (Quotient.mk _ i) := ⟨σ i, hc σ i⟩
    have hab : a ≠ b := fun h => hne' (congrArg Subtype.val h).symm
    have hU : ({a, b} : Finset (B (P σ) (Quotient.mk _ i))) = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro c
      have hcycle : σ.SameCycle i c.val := Quotient.exact c.property.symm
      obtain ⟨n, hn⟩ := hcycle
      rcases Equiv.Perm.zpow_apply_eq_of_apply_apply_eq_self hi n with h | h
      · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext (hn.symm.trans h)))
      · exact Finset.mem_insert.mpr (Or.inr
          (Finset.mem_singleton.mpr (Subtype.ext (hn.symm.trans h))))
    have hsum : (∑ j : B (P σ) (Quotient.mk _ i), p j.val) = 0 := by
      by_contra h
      exact hne ((hA _ _).2.2.1 h)
    rw [← hU, Finset.sum_insert (by simp [hab]), Finset.sum_singleton] at hsum
    exact eq_neg_of_add_eq_zero_right hsum
  · intro σ i hi hpi
    apply (hA _ _).2.2.2
    · let a : B (P σ) (Quotient.mk _ i) := ⟨i, rfl⟩
      let b : B (P σ) (Quotient.mk _ i) := ⟨σ i, hc σ i⟩
      let c : B (P σ) (Quotient.mk _ i) := ⟨σ (σ i), hc₂ σ i⟩
      have hab : a ≠ b := fun e => hi (by
        have he : i = σ i := congrArg Subtype.val e
        rw [← he, ← he])
      have hac : a ≠ c := fun e => hi (congrArg Subtype.val e).symm
      have hbc : b ≠ c := fun e => hab (Subtype.ext (σ.injective (congrArg Subtype.val e)))
      have hcard := Finset.card_le_card (Finset.subset_univ ({a, b, c} : Finset _))
      simpa [Finset.card_insert_of_notMem, hab, hac, hbc] using hcard
    · exact ⟨⟨i, rfl⟩, hpi⟩

end TiltedIsing.Impl.RG
