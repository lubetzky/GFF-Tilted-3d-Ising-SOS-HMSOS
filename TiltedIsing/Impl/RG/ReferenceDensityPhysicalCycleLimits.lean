-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityGroupedWickLimit
public import TiltedIsing.Impl.RG.ReferenceDensityHigherCycleWeight
public import TiltedIsing.Impl.RG.ReferenceDensityShortCycleWeight
import TiltedIsing.Impl.RG.ReferenceDensityBubbleRadialIntegral
import Mathlib.Tactic

/-! # Cutoff removal at a fixed assignment of transfers -/

public section

open Classical Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

private theorem cycleLimit_aux
    {A : Type*} [Fintype A] [DecidableEq A]
    (L : ℝ) (hL : 0 < L) (χ : A → Bool) (p : A → ℤ × ℤ) (a : A) :
    let D := fun N i => referenceDensityTorusDensityMatrix L hL N (χ i) (p i)
    let G := fun N i => (L : ℂ)^2 * referenceDensityPropagatorMultiplier L hL N
      (referenceDensityTorusDecode L hL N i).1 (referenceDensityTorusDecode L hL N i).2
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
      referenceDensityGroupedCycleWeight_eq_zero_of_totalTransfer_ne_zero L hL N χ p htotal),
      fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  by_cases hχ : ∀ i, χ i = χ a
  swap
  · obtain ⟨b, hb⟩ := not_forall.mp hχ
    refine ⟨0, hzero (fun N => ?_), fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
    unfold referenceDensityGroupedCycleWeight
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro σ _
    have he := referenceDensityCycleOrderWeight_eq_zero_of_mixedChirality L hL N χ
      σ.val σ.property p ⟨b, a, hb⟩
    dsimp only at he
    rw [he, mul_zero]
  by_cases hcard1 : Fintype.card A = 1
  · exact ⟨0, hzero (fun N =>
      referenceDensityGroupedCycleWeight_eq_zero_of_card_eq_one L hL N χ p hcard1 a),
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
        -(((L : ℂ)^2)⁻¹ * referenceDensityTorusBubble L hL N (χ a) (p a)) := by
      dsimp only [D, G]
      conv_lhs => rw [hχ', hp]
      exact referenceDensityGroupedCycleWeight_eq_pairBubble L hL N (χ a) hcard2 a b hab (p a)
    have hlim : ∃ c : ℂ, Tendsto (fun N => referenceDensityGroupedCycleWeight (D N) (G N))
        atTop (𝓝 c) := by
      by_cases hpa : p a = 0
      · exact ⟨0, hzero (fun N => by rw [hcut, hpa, show (0 : ℤ × ℤ) = (0,0) from rfl, referenceDensityTorusBubble_zero, mul_zero, neg_zero])⟩
      · simp_rw [hcut]
        exact ⟨_, ((referenceDensityTorusBubble_tendsto_explicit L hL (χ a) (p a) hpa).const_mul _).neg⟩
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
    exact referenceDensityGroupedCycleWeight_tendsto_zero_of_nonzeroTransfer
      L hL (χ a) p hlen htotal i hi
  · have hp' : p = 0 := funext fun i => not_not.mp (fun h => hp ⟨i, h⟩)
    have hlim : ∃ c : ℂ, Tendsto (fun N => referenceDensityGroupedCycleWeight (D N) (G N))
        atTop (𝓝 c) := by
      dsimp only [D, G]
      rw [hχ', hp']
      exact referenceDensityGroupedCycleWeight_tendsto_of_zeroTransfers L hL (χ a) hlen a
    obtain ⟨c, hc⟩ := hlim
    exact ⟨c, hc, fun h => False.elim (hcard1 h), fun h => False.elim (h htotal),
      fun _ h => False.elim (hp h)⟩

/-- At fixed choices of the external and interaction transfers, the
actual free-cycle limits obey the singleton, pair, and higher-cycle
rules. This statement covers the two-source chain and the higher-source
cancellation using the same cycle coefficients. -/
theorem referenceDensityTorusCycleLimits
    (L : ℝ) (hL : 0 < L) {q : ℕ} (χ : Fin q → Bool) (p : Fin q → ℤ × ℤ) :
    let D := fun N i => referenceDensityTorusDensityMatrix L hL N (χ i) (p i)
    let G := fun N i => (L : ℂ)^2 * referenceDensityPropagatorMultiplier L hL N
      (referenceDensityTorusDecode L hL N i).1 (referenceDensityTorusDecode L hL N i).2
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
    exact cycleLimit_aux L hL (fun i : B S j => χ i.val)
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

/-- The normalized connected Wick sum for fixed complete source and
interaction transfers vanishes after ultraviolet removal at source
order at least three. A nonzero transfer on one external leg is enough. -/
theorem referenceDensityTorusConnectedWick_tendsto_zero
    (L : ℝ) (hL : 0 < L) {m r q : ℕ} (hm : 3 ≤ m) (hslots : m + 2 * r = q)
    (owner : Fin q → Fin m ⊕ₗ Fin r) (χ : Fin q → Bool) (p : Fin q → ℤ × ℤ)
    (z : Fin m ⊕ₗ Fin r → Bool) (hz : ∀ i, z (owner i) = decide (p i = 0))
    (s : Fin q) (hs : p s ≠ 0) :
    let D := fun N i => referenceDensityTorusDensityMatrix L hL N (χ i) (p i)
    let G := fun N i => (L : ℂ)^2 * referenceDensityPropagatorMultiplier L hL N
      (referenceDensityTorusDecode L hL N i).1 (referenceDensityTorusDecode L hL N i).2
    Tendsto (fun N =>
      ∑ a : Fin q → (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) ×
        Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N))), (∏ i, D N i (a i).1 (a i).2) *
        ∑ σ : Equiv.Perm (Fin q),
          if (diracWickContractionGraph owner owner σ).reachableSetoid = ⊤ then
            gaussianMomentCoefficient ((@Matrix.diagonal _ ℂ (Classical.decEq _) _ (G N)).submatrix
              (fun i => (a i).1) (fun i => (a i).2)) σ else 0) atTop (𝓝 0) := by
  intro D G
  obtain ⟨A, hlim, hlinear, hpair, hlong⟩ := referenceDensityTorusCycleLimits L hL χ p
  exact referenceDensityConnectedWick_tendsto_zero_of_cycleLimits hm hslots owner p z hz s hs
    _ D G A hlim hlinear hpair hlong

end TiltedIsing.Impl.RG
