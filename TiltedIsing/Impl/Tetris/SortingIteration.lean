-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.Sorting
public import TiltedIsing.Impl.Tetris.SortingPeriodic

/-!
# Iterated Tetris sorting

This module records the corrected plane clause of `prop:sorting` and combines it with the
single-map and periodic clauses (the proof of Proposition 2.2 [`prop:sorting`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Tetris

private theorem positiveChargeSet_finite (ω : ℤ → Bool) (hω : HasEnds ω) :
    {z : ℤ | 0 ≤ z ∧ ω z = true}.Finite := by
  rcases hω.2 with ⟨R, hR⟩
  apply (Set.finite_Ico 0 R).subset
  intro z hz
  refine ⟨hz.1, ?_⟩
  by_contra hnot
  have hf := hR z (le_of_not_gt hnot)
  rw [hz.2] at hf
  cases hf

private theorem negativeHoleSet_finite (ω : ℤ → Bool) (hω : HasEnds ω) :
    {z : ℤ | z < 0 ∧ ω z = false}.Finite := by
  rcases hω.1 with ⟨L, hL⟩
  apply (Set.finite_Ico L 0).subset
  intro z hz
  refine ⟨?_, hz.1⟩
  by_contra hnot
  have ht := hL z (lt_of_not_ge hnot)
  rw [hz.2] at ht
  cases ht

private theorem finite_uniform_left (S : Set ℤ) (hS : S.Finite)
    (f : ℤ → ℤ → Bool)
    (h : ∀ z ∈ S, ∃ L : ℤ, ∀ t < L, f t z = true) :
    ∃ L : ℤ, ∀ z ∈ S, ∀ t < L, f t z = true := by
  classical
  refine Set.Finite.induction_on
    (motive := fun S _ =>
      (∀ z ∈ S, ∃ L : ℤ, ∀ t < L, f t z = true) →
        ∃ L : ℤ, ∀ z ∈ S, ∀ t < L, f t z = true) S hS ?_ ?_ h
  · intro _
    exact ⟨0, by simp⟩
  · intro a s ha hs ih h
    rcases ih (by
      intro z hzS
      exact h z (by simp [hzS])) with ⟨L, hL⟩
    rcases h a (by simp) with ⟨La, haL⟩
    refine ⟨min L La, ?_⟩
    intro z hz t ht
    rcases Set.mem_insert_iff.mp hz with rfl | hzS
    · exact haL t (lt_of_lt_of_le ht (min_le_right _ _))
    · exact hL z hzS t (lt_of_lt_of_le ht (min_le_left _ _))

private theorem finite_uniform_right (S : Set ℤ) (hS : S.Finite)
    (f : ℤ → ℤ → Bool)
    (h : ∀ z ∈ S, ∃ R : ℤ, ∀ t ≥ R, f t z = false) :
    ∃ R : ℤ, ∀ z ∈ S, ∀ t ≥ R, f t z = false := by
  classical
  refine Set.Finite.induction_on
    (motive := fun S _ =>
      (∀ z ∈ S, ∃ R : ℤ, ∀ t ≥ R, f t z = false) →
        ∃ R : ℤ, ∀ z ∈ S, ∀ t ≥ R, f t z = false) S hS ?_ ?_ h
  · intro _
    exact ⟨0, by simp⟩
  · intro a s ha hs ih h
    rcases ih (by
      intro z hzS
      exact h z (by simp [hzS])) with ⟨R, hR⟩
    rcases h a (by simp) with ⟨Ra, haR⟩
    refine ⟨max R Ra, ?_⟩
    intro z hz t ht
    rcases Set.mem_insert_iff.mp hz with rfl | hzS
    · exact haR t (le_trans (le_max_right _ _) ht)
    · exact hR z hzS t (le_trans (le_max_left _ _) ht)

private theorem ncard_Ico_offset (a : ℤ) (k : ℕ) :
    (Set.Ico a (a + (k : ℤ))).ncard = k := by
  classical
  rw [Set.ncard_Ico, Int.card_Ico]
  rw [show a + (k : ℤ) - a = (k : ℤ) by omega]
  simp

private theorem transverse_charge_ends (ω : ℤ → ℤ → Bool) (q : ℤ)
    (hends : ∀ t, HasEnds (ω t))
    (hmono : ∀ t z, ω (t + 1) z ≤ ω t z)
    (hleft : ∀ z, ∃ L : ℤ, ∀ t < L, ω t z = true)
    (hright : ∀ z, ∃ R : ℤ, ∀ t ≥ R, ω t z = false) :
    HasEnds (fun t => decide (q < charge (ω t))) := by
  classical
  let P₀ : Set ℤ := {z | 0 ≤ z ∧ ω 0 z = true}
  let N₀ : Set ℤ := {z | z < 0 ∧ ω 0 z = false}
  have hP₀ : P₀.Finite := positiveChargeSet_finite (ω 0) (hends 0)
  have hN₀ : N₀.Finite := negativeHoleSet_finite (ω 0) (hends 0)
  have hanti (z : ℤ) : Antitone (fun t : ℤ => ω t z) :=
    antitone_int_of_succ_le (fun t => hmono t z)
  obtain ⟨Lₙ, hLₙ⟩ := finite_uniform_left N₀ hN₀ ω (by
    intro z hz
    exact hleft z)
  obtain ⟨Rₚ, hRₚ⟩ := finite_uniform_right P₀ hP₀ ω (by
    intro z hz
    exact hright z)
  rcases (hends 0).2 with ⟨R₀, hR₀⟩
  rcases (hends 0).1 with ⟨L₀, hL₀⟩
  let kPos : ℕ := (max q 0 + 1).toNat
  have hkPos : q < (kPos : ℤ) := by
    have hn : 0 ≤ max q 0 + 1 := by omega
    change q < ((max q 0 + 1).toNat : ℤ)
    rw [Int.toNat_of_nonneg hn]
    omega
  let aPos := max 0 R₀
  let SPos : Set ℤ := Set.Ico aPos (aPos + (kPos : ℤ))
  have haPos : 0 ≤ aPos := le_max_left _ _
  have hSPosFin : SPos.Finite := Set.finite_Ico _ _
  have hSPosCard : SPos.ncard = kPos := by
    dsimp [SPos]
    exact ncard_Ico_offset _ _
  have hSPosFalse : ∀ z ∈ SPos, ω 0 z = false := by
    intro z hz
    have hzR : R₀ ≤ z := le_trans (le_max_right _ _) hz.1
    exact hR₀ z hzR
  obtain ⟨LPos, hLPos⟩ := finite_uniform_left SPos hSPosFin ω (by
    intro z hz
    exact hleft z)
  let tLeft := min (min Lₙ LPos) 0
  have hleftCharge : ∀ t < tLeft, q < charge (ω t) := by
    intro t ht
    have htN : t < Lₙ := lt_of_lt_of_le ht (le_trans (min_le_left _ _) (min_le_left _ _))
    have htS : t < LPos := lt_of_lt_of_le ht (le_trans (min_le_left _ _) (min_le_right _ _))
    have ht0 : t ≤ 0 := le_of_lt (lt_of_lt_of_le ht (min_le_right _ _))
    have hord (z : ℤ) : ω 0 z ≤ ω t z := hanti z ht0
    let Pₜ : Set ℤ := {z | 0 ≤ z ∧ ω t z = true}
    let Nₜ : Set ℤ := {z | z < 0 ∧ ω t z = false}
    have hNₜ : Nₜ = ∅ := by
      ext z
      by_cases hz : z < 0
      · by_cases hz₀ : ω 0 z = false
        · have hmem : z ∈ N₀ := by exact ⟨hz, hz₀⟩
          have hfill := hLₙ z hmem t htN
          simp [Nₜ, hz, hfill]
        · have hz₀' : ω 0 z = true := by cases hω : ω 0 z <;> simp_all
          have hfill : ω t z = true := by
            have h := hord z
            rw [hz₀'] at h
            cases hωt : ω t z
            · exfalso
              have hbad : (true : Bool) ≤ false := by simpa [hωt] using h
              exact (by decide : ¬ ((true : Bool) ≤ false)) hbad
            · rfl
          simp [Nₜ, hz, hfill]
      · simp [Nₜ, hz]
    have hP₀sub : P₀ ⊆ Pₜ := by
      intro z hz
      change 0 ≤ z ∧ ω 0 z = true at hz
      rcases hz with ⟨hzpos, hztrue⟩
      refine ⟨hzpos, ?_⟩
      have h := hord z
      rw [hztrue] at h
      cases htval : ω t z
      · exfalso
        have hbad : (true : Bool) ≤ false := by simpa [htval] using h
        exact (by decide : ¬ ((true : Bool) ≤ false)) hbad
      · rfl
    have hSPosSub : SPos ⊆ Pₜ := by
      intro z hz
      refine ⟨le_trans haPos hz.1, ?_⟩
      exact hLPos z hz t htS
    have hdisj : Disjoint P₀ SPos := by
      apply Set.disjoint_left.mpr
      intro z hz₀ hzS
      change 0 ≤ z ∧ ω 0 z = true at hz₀
      rw [hSPosFalse z hzS] at hz₀
      cases hz₀.2
    have hunion : P₀ ∪ SPos ⊆ Pₜ := by
      intro z hz
      rcases hz with hz | hz
      · exact hP₀sub hz
      · exact hSPosSub hz
    have hPₜfin : Pₜ.Finite := positiveChargeSet_finite (ω t) (hends t)
    have hcount := Set.ncard_le_ncard hunion hPₜfin
    rw [Set.ncard_union_eq hdisj hP₀ hSPosFin, hSPosCard] at hcount
    have hcast : (P₀.ncard : ℤ) + (kPos : ℤ) ≤ (Pₜ.ncard : ℤ) := by
      exact_mod_cast hcount
    have hcharge : charge (ω t) = (Pₜ.ncard : ℤ) := by
      change (Pₜ.ncard : ℤ) - (Nₜ.ncard : ℤ) = (Pₜ.ncard : ℤ)
      rw [hNₜ]
      simp
    have hp₀ : 0 ≤ (P₀.ncard : ℤ) := Int.natCast_nonneg _
    have htarget : q < (P₀.ncard : ℤ) + (kPos : ℤ) := by omega
    rw [hcharge]
    exact lt_of_lt_of_le htarget hcast
  refine ⟨⟨tLeft, ?_⟩, ?_⟩
  · intro t ht
    have hq := hleftCharge t ht
    simp [hq]
  · let kNeg : ℕ := (max (-q) 0).toNat
    have hkNeg : - (kNeg : ℤ) ≤ q := by
      have hn : 0 ≤ max (-q) 0 := le_max_right _ _
      change -((max (-q) 0).toNat : ℤ) ≤ q
      rw [Int.toNat_of_nonneg hn]
      omega
    let aNeg := min L₀ 0
    let SNeg : Set ℤ := Set.Ico (aNeg - (kNeg : ℤ)) aNeg
    have haNeg : aNeg ≤ 0 := min_le_right _ _
    have hSNegFin : SNeg.Finite := Set.finite_Ico _ _
    have hSNegCard : SNeg.ncard = kNeg := by
      have hIco : Set.Ico (aNeg - (kNeg : ℤ)) aNeg =
          Set.Ico (aNeg - (kNeg : ℤ)) ((aNeg - (kNeg : ℤ)) + (kNeg : ℤ)) := by
        congr 1 <;> omega
      change (Set.Ico (aNeg - (kNeg : ℤ)) aNeg).ncard = kNeg
      rw [hIco]
      exact ncard_Ico_offset _ _
    have hSNegTrue : ∀ z ∈ SNeg, ω 0 z = true := by
      intro z hz
      have hzL : z < L₀ := lt_of_lt_of_le hz.2 (min_le_left _ _)
      exact hL₀ z hzL
    obtain ⟨RNeg, hRNeg⟩ := finite_uniform_right SNeg hSNegFin ω (by
      intro z hz
      exact hright z)
    let tRight := max (max Rₚ RNeg) 0
    have hrightCharge : ∀ t ≥ tRight, charge (ω t) ≤ q := by
      intro t ht
      have htP : t ≥ Rₚ := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) ht)
      have htS : t ≥ RNeg := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) ht)
      have ht0 : 0 ≤ t := le_trans (le_max_right _ _) ht
      have hord (z : ℤ) : ω t z ≤ ω 0 z := hanti z ht0
      let Pₜ : Set ℤ := {z | 0 ≤ z ∧ ω t z = true}
      let Nₜ : Set ℤ := {z | z < 0 ∧ ω t z = false}
      have hPₜ : Pₜ = ∅ := by
        ext z
        by_cases hz : 0 ≤ z
        · by_cases hz₀ : ω 0 z = true
          · have hmem : z ∈ P₀ := ⟨hz, hz₀⟩
            have hkill := hRₚ z hmem t htP
            simp [Pₜ, hz, hkill]
          · have hz₀' : ω 0 z = false := by cases hω : ω 0 z <;> simp_all
            have hkill : ω t z = false := by
              have h := hord z
              rw [hz₀'] at h
              cases hωt : ω t z
              · rfl
              · exfalso
                have hbad : (true : Bool) ≤ false := by simpa [hz₀', hωt] using h
                exact (by decide : ¬ ((true : Bool) ≤ false)) hbad
            simp [Pₜ, hz, hkill]
        · simp [Pₜ, hz]
      have hSNegSub : SNeg ⊆ Nₜ := by
        intro z hz
        refine ⟨lt_of_lt_of_le hz.2 haNeg, ?_⟩
        exact hRNeg z hz t htS
      have hNₜfin : Nₜ.Finite := negativeHoleSet_finite (ω t) (hends t)
      have hcount := Set.ncard_le_ncard hSNegSub hNₜfin
      rw [hSNegCard] at hcount
      have hcast : (kNeg : ℤ) ≤ (Nₜ.ncard : ℤ) := by exact_mod_cast hcount
      have hcharge : charge (ω t) = -(Nₜ.ncard : ℤ) := by
        change (Pₜ.ncard : ℤ) - (Nₜ.ncard : ℤ) = -(Nₜ.ncard : ℤ)
        rw [hPₜ]
        simp
      rw [hcharge]
      exact le_trans (neg_le_neg hcast) hkNeg
    refine ⟨tRight, ?_⟩
    intro t ht
    have hq := hrightCharge t ht
    simp only [decide_eq_false_iff_not]
    omega

private theorem setCubeCoord_commute {i j : Fin 3} (hij : i ≠ j)
    (c : ℤ × ℤ × ℤ) (a b : ℤ) :
    setCubeCoord (setCubeCoord c j a) i b =
      setCubeCoord (setCubeCoord c i b) j a := by
  fin_cases i <;> fin_cases j <;> simp_all [setCubeCoord]

/-- Pointwise order is preserved by sorting (the proof of Proposition 2.2 [`prop:sorting`]). -/
theorem tetris_mono (i : Fin 3) (σ ν : ℤ × ℤ × ℤ → Bool)
    (hσ : HasFiberEnds i σ) (hν : HasFiberEnds i ν)
    (hord : ∀ c, σ c ≤ ν c) : ∀ c, tetris i σ c ≤ tetris i ν c := by
  intro c
  have hseq : ∀ z, fiber i σ c z ≤ fiber i ν c z := by
    intro z
    exact hord (setCubeCoord c i z)
  have hs := sorted_mono (fiber i σ c) (fiber i ν c) (hσ c) (hν c) hseq
  simpa [tetris] using hs (cubeCoord c i)

/-- Sorting fixes a decreasing configuration with the prescribed fiber ends. -/
theorem tetris_eq_self_of_antitone (i : Fin 3) (σ : ℤ × ℤ × ℤ → Bool)
    (hends : HasFiberEnds i σ) (hmono : AntitoneIn i σ) : tetris i σ = σ := by
  funext c
  let ω := fiber i σ c
  have hω : HasEnds ω := hends c
  have hanti : Antitone ω := antitone_int_of_succ_le (by
    intro z
    have hz := hmono (setCubeCoord c i z)
    change σ (stepCube (setCubeCoord c i z) i) ≤ σ (setCubeCoord c i z) at hz
    have hs : stepCube (setCubeCoord c i z) i = setCubeCoord c i (z + 1) := by
      fin_cases i <;> rfl
    rw [hs] at hz
    simpa [ω, fiber] using hz)
  have heq := sorted_unique ω hω ω hω hanti rfl
  have hz := congrFun heq (cubeCoord c i)
  have hzs := hz.symm
  have hself : setCubeCoord c i (cubeCoord c i) = c := by
    fin_cases i <;> rfl
  change sorted ω (cubeCoord c i) = ω (cubeCoord c i) at hzs
  simpa [tetris, ω, fiber, hself] using hzs

/-- Pointwise lower and upper bounds with prescribed coordinate ends transfer those ends to the
intermediate configuration. -/
theorem hasFiberEnds_of_between (lo σ hi : ℤ × ℤ × ℤ → Bool)
    (hlo : ∀ c, lo c ≤ σ c) (hhi : ∀ c, σ c ≤ hi c)
    (hloEnds : ∀ j, HasFiberEnds j lo) (hhiEnds : ∀ j, HasFiberEnds j hi) :
    ∀ j, HasFiberEnds j σ := by
  intro j c
  obtain ⟨L, hL⟩ := (hloEnds j c).1
  obtain ⟨R, hR⟩ := (hhiEnds j c).2
  refine ⟨⟨L, ?_⟩, ⟨R, ?_⟩⟩
  · intro z hz
    have h := hlo (setCubeCoord c j z)
    have ht := hL z hz
    change σ (setCubeCoord c j z) = true
    change lo (setCubeCoord c j z) = true at ht
    rw [ht] at h
    cases hs : σ (setCubeCoord c j z)
    · exfalso
      have hbad : (true : Bool) ≤ false := by simpa [hs] using h
      exact (by decide : ¬ ((true : Bool) ≤ false)) hbad
    · rfl
  · intro z hz
    have h := hhi (setCubeCoord c j z)
    have ht := hR z hz
    change σ (setCubeCoord c j z) = false
    change hi (setCubeCoord c j z) = false at ht
    rw [ht] at h
    cases hs : σ (setCubeCoord c j z)
    · rfl
    · exfalso
      have hbad : (true : Bool) ≤ false := by simpa [hs] using h
      exact (by decide : ¬ ((true : Bool) ≤ false)) hbad

/-- A transverse sort preserves the prescribed ends in an already monotone coordinate
(proof of Proposition 2.2 [`prop:sorting`]). -/
theorem tetris_preserves_ends_of_monotone (i j : Fin 3) (hij : i ≠ j)
    (σ : ℤ × ℤ × ℤ → Bool) (hσi : HasFiberEnds i σ) (hσj : HasFiberEnds j σ)
    (hmono : AntitoneIn j σ) : HasFiberEnds j (tetris i σ) := by
  intro c
  let ω (t z : ℤ) := σ (setCubeCoord (setCubeCoord c j t) i z)
  have hωends : ∀ t, HasEnds (ω t) := by
    intro t
    change HasEnds (fiber i σ (setCubeCoord c j t))
    exact hσi (setCubeCoord c j t)
  have hωmono : ∀ t z, ω (t + 1) z ≤ ω t z := by
    intro t z
    have h := hmono (setCubeCoord (setCubeCoord c i z) j t)
    change σ (stepCube (setCubeCoord (setCubeCoord c i z) j t) j) ≤
      σ (setCubeCoord (setCubeCoord c i z) j t) at h
    have hs : stepCube (setCubeCoord (setCubeCoord c i z) j t) j =
        setCubeCoord (setCubeCoord c i z) j (t + 1) := by
      fin_cases j <;> rfl
    rw [hs, ← setCubeCoord_commute hij c (t + 1) z,
      ← setCubeCoord_commute hij c t z] at h
    exact h
  have hωleft : ∀ z, ∃ L : ℤ, ∀ t < L, ω t z = true := by
    intro z
    obtain ⟨⟨L, hL⟩, _⟩ := hσj (setCubeCoord c i z)
    refine ⟨L, ?_⟩
    intro t ht
    simpa [ω, fiber, setCubeCoord_commute hij] using hL t ht
  have hωright : ∀ z, ∃ R : ℤ, ∀ t ≥ R, ω t z = false := by
    intro z
    obtain ⟨_, ⟨R, hR⟩⟩ := hσj (setCubeCoord c i z)
    refine ⟨R, ?_⟩
    intro t ht
    simpa [ω, fiber, setCubeCoord_commute hij] using hR t ht
  have hcharge := transverse_charge_ends ω (cubeCoord c i) hωends hωmono hωleft hωright
  change HasEnds (fun t => tetris i σ (setCubeCoord c j t))
  have hout : (fun t => tetris i σ (setCubeCoord c j t)) =
      (fun t => decide (cubeCoord c i < charge (ω t))) := by
    funext t
    rw [tetris_apply i σ hσi (setCubeCoord c j t)]
    have hcoord : cubeCoord (setCubeCoord c j t) i = cubeCoord c i := by
      fin_cases i <;> fin_cases j <;> simp_all [cubeCoord, setCubeCoord]
    have hfiber : fiber i σ (setCubeCoord c j t) = ω t := by
      funext z
      simp [ω, fiber, setCubeCoord_commute hij]
    rw [hcoord, hfiber]
  rw [hout]
  exact hcharge

/-- Sorting preserves a sandwich by proper coordinatewise decreasing configurations. -/
theorem tetris_preserves_sandwich (i : Fin 3) (lo σ hi : ℤ × ℤ × ℤ → Bool)
    (hloEnds : ∀ j, HasFiberEnds j lo) (hhiEnds : ∀ j, HasFiberEnds j hi)
    (hloMono : ∀ j, AntitoneIn j lo) (hhiMono : ∀ j, AntitoneIn j hi)
    (hbetween : ∀ c, lo c ≤ σ c ∧ σ c ≤ hi c) :
    (∀ c, lo c ≤ tetris i σ c ∧ tetris i σ c ≤ hi c) ∧
      ∀ j, HasFiberEnds j (tetris i σ) := by
  have hσEnds := hasFiberEnds_of_between lo σ hi (fun c => (hbetween c).1)
    (fun c => (hbetween c).2) hloEnds hhiEnds
  have hloFix := tetris_eq_self_of_antitone i lo (hloEnds i) (hloMono i)
  have hhiFix := tetris_eq_self_of_antitone i hi (hhiEnds i) (hhiMono i)
  have hlow := tetris_mono i lo σ (hloEnds i) (hσEnds i) (fun c => (hbetween c).1)
  have hhigh := tetris_mono i σ hi (hσEnds i) (hhiEnds i) (fun c => (hbetween c).2)
  have hlow' : ∀ c, lo c ≤ tetris i σ c := by
    intro c
    simpa [hloFix] using hlow c
  have hhigh' : ∀ c, tetris i σ c ≤ hi c := by
    intro c
    simpa [hhiFix] using hhigh c
  constructor
  · intro c
    simpa [hloFix, hhiFix] using And.intro (hlow c) (hhigh c)
  · exact hasFiberEnds_of_between lo (tetris i σ) hi
      hlow' hhigh' hloEnds hhiEnds

/-- The corrected conditional plane iteration. Intermediate fiber ends are the exact conditions
needed to apply each transverse sort (the proof of Proposition 2.2 [`prop:sorting`]). -/
theorem successive_images_of_intermediate_ends (σ : ℤ × ℤ × ℤ → Bool)
    (hσ₃ : HasFiberEnds 2 σ)
    (hτ₁ : HasFiberEnds 1 (tetris 2 σ))
    (hκ₀ : HasFiberEnds 0 (tetris 1 (tetris 2 σ))) :
    IsGraphConfiguration (tetris 2 σ) ∧
      IsHMSOSSurface (tetris 1 (tetris 2 σ)) ∧
      IsMonotoneSurface (tetris 0 (tetris 1 (tetris 2 σ))) := by
  let τ := tetris 2 σ
  let κ := tetris 1 τ
  have hτ₂ : HasFiberEnds 2 τ := tetris_preserves_fiberEnds 2 σ hσ₃
  have hκ₂ : HasFiberEnds 2 κ := tetris_preserves_ends_of_monotone 1 2
    (by decide) τ hτ₁ hτ₂ (tetris_antitone_in 2 σ hσ₃)
  have hτanti₂ : AntitoneIn 2 τ := tetris_antitone_in 2 σ hσ₃
  have hκanti₂ : AntitoneIn 2 κ :=
    tetris_preserves_monotone 1 2 (by decide) τ hτ₁ hτanti₂
  have hκanti₁ : AntitoneIn 1 κ := tetris_antitone_in 1 τ hτ₁
  have hφanti₀ : AntitoneIn 0 (tetris 0 κ) := tetris_antitone_in 0 κ hκ₀
  have hφanti₁ : AntitoneIn 1 (tetris 0 κ) :=
    tetris_preserves_monotone 0 1 (by decide) κ hκ₀ hκanti₁
  have hφanti₂ : AntitoneIn 2 (tetris 0 κ) :=
    tetris_preserves_monotone 0 2 (by decide) κ hκ₀ hκanti₂
  have hκgraph : IsGraphConfiguration κ := by
    intro x z
    let ω := fiber 2 κ (x.1, x.2, 0)
    have he : HasEnds ω := hκ₂ (x.1, x.2, 0)
    have ha : Antitone ω := antitone_int_of_succ_le (by
      intro k
      have hk := hκanti₂ (x.1, x.2, k)
      simpa [AntitoneIn, stepCube, setCubeCoord, cubeCoord, fiber, ω] using hk)
    have hu := sorted_unique ω he ω he ha rfl
    have hv := congrFun hu z
    have hc : charge ω = TiltedIsing.columnHeight κ x := charge_column_eq_columnHeight κ x
    simpa [ω, fiber, setCubeCoord, sorted, hc] using hv
  have hκheight := columnHeight_antitone_x2 κ hκ₂ hκanti₁
  exact ⟨tetris_vertical_graph σ hσ₃, ⟨hκgraph, hκheight⟩,
    ⟨hφanti₀, hφanti₁, hφanti₂⟩⟩

/-- The sandwich corollary supplies every intermediate end hypothesis in the corrected plane
iteration (the proof of Proposition 2.2 [`prop:sorting`]). -/
theorem successive_images_of_sandwich (lo σ hi : ℤ × ℤ × ℤ → Bool)
    (hloEnds : ∀ j, HasFiberEnds j lo) (hhiEnds : ∀ j, HasFiberEnds j hi)
    (hloMono : ∀ j, AntitoneIn j lo) (hhiMono : ∀ j, AntitoneIn j hi)
    (hbetween : ∀ c, lo c ≤ σ c ∧ σ c ≤ hi c) :
    IsGraphConfiguration (tetris 2 σ) ∧
      IsHMSOSSurface (tetris 1 (tetris 2 σ)) ∧
      IsMonotoneSurface (tetris 0 (tetris 1 (tetris 2 σ))) := by
  have hσEnds := hasFiberEnds_of_between lo σ hi (fun c => (hbetween c).1)
    (fun c => (hbetween c).2) hloEnds hhiEnds
  have hτ := tetris_preserves_sandwich 2 lo σ hi hloEnds hhiEnds hloMono hhiMono hbetween
  have hκ := tetris_preserves_sandwich 1 lo (tetris 2 σ) hi hloEnds hhiEnds
    hloMono hhiMono hτ.1
  exact successive_images_of_intermediate_ends σ (hσEnds 2) (hτ.2 1) (hκ.2 0)

/-- The joint sorting statement: all single-map estimates, the corrected plane iteration and its
sandwich corollary, and the per-cell periodic statement (the proof of Proposition 2.2 [`prop:sorting`]). -/
theorem sorting :
    (∀ i σ, ∀ (hσ : HasFiberEnds i σ),
      (∀ c, charge (fiber i (tetris i σ) c) = charge (fiber i σ c)) ∧
      (∀ c, (fiberDisagreements (fiber i σ c)).Finite ∧
        Odd (fiberDisagreements (fiber i σ c)).ncard ∧
        0 < (fiberDisagreements (fiber i σ c)).ncard) ∧
      (∀ c, (fiberDisagreements (fiber i (tetris i σ) c)).ncard = 1) ∧
      (∀ j, j ≠ i → ∀ c,
        ({z : ℤ | sorted (fiber i σ c) z ≠
          sorted (fiber i σ (stepCube c j)) z}).ncard =
            Int.natAbs (charge (fiber i σ c) - charge (fiber i σ (stepCube c j))) ∧
          Int.natAbs (charge (fiber i σ c) - charge (fiber i σ (stepCube c j))) ≤
            ({z : ℤ | fiber i σ c z ≠ fiber i σ (stepCube c j) z}).ncard) ∧
      (∀ j, j ≠ i → AntitoneIn j σ → AntitoneIn j (tetris i σ)) ∧
      HasFiberEnds i (tetris i σ) ∧ AntitoneIn i (tetris i σ)) ∧
    (∀ σ, ∀ (hσ₃ : HasFiberEnds 2 σ)
      (hτ₁ : HasFiberEnds 1 (tetris 2 σ))
      (hκ₀ : HasFiberEnds 0 (tetris 1 (tetris 2 σ))),
      IsGraphConfiguration (tetris 2 σ) ∧
        IsHMSOSSurface (tetris 1 (tetris 2 σ)) ∧
        IsMonotoneSurface (tetris 0 (tetris 1 (tetris 2 σ)))) ∧
    (∀ lo σ hi, ∀ (hloEnds : ∀ j, HasFiberEnds j lo)
      (hhiEnds : ∀ j, HasFiberEnds j hi)
      (hloMono : ∀ j, AntitoneIn j lo) (hhiMono : ∀ j, AntitoneIn j hi)
      (hbetween : ∀ c, lo c ≤ σ c ∧ σ c ≤ hi c),
      IsGraphConfiguration (tetris 2 σ) ∧
        IsHMSOSSurface (tetris 1 (tetris 2 σ)) ∧
        IsMonotoneSurface (tetris 0 (tetris 1 (tetris 2 σ)))) ∧
    (∀ n Θ₁ Θ₂ M σ, ∀ (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M),
      ∀ i,
        (∀ j, HasFiberEnds j σ) ∧
        tetris i σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧
        (∀ c, charge (fiber i (tetris i σ) c) = charge (fiber i σ c)) ∧
        TiltedIsing.isingEnergy n (tetris i σ) ≤ TiltedIsing.isingEnergy n σ ∧
        (∀ j, j ≠ i → AntitoneIn j σ → AntitoneIn j (tetris i σ)) ∧
        (tetris 2 σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧
          ∀ j, HasFiberEnds j (tetris 2 σ)) ∧
        (tetris 1 (tetris 2 σ) ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧
          ∀ j, HasFiberEnds j (tetris 1 (tetris 2 σ))) ∧
        (tetris 0 (tetris 1 (tetris 2 σ)) ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧
          ∀ j, HasFiberEnds j (tetris 0 (tetris 1 (tetris 2 σ)))) ∧
        IsGraphConfiguration (tetris 2 σ) ∧
        IsHMSOSSurface (tetris 1 (tetris 2 σ)) ∧
        IsMonotoneSurface (tetris 0 (tetris 1 (tetris 2 σ))) ∧
        TiltedIsing.isingEnergy n (tetris 2 σ) ≤ TiltedIsing.isingEnergy n σ ∧
        TiltedIsing.isingEnergy n (tetris 1 (tetris 2 σ)) ≤
          TiltedIsing.isingEnergy n (tetris 2 σ) ∧
        TiltedIsing.isingEnergy n (tetris 0 (tetris 1 (tetris 2 σ))) ≤
          TiltedIsing.isingEnergy n (tetris 1 (tetris 2 σ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i σ hσ
    rcases sorting_plane_local i σ hσ with ⟨hcharge, hdis, hsorted, htrans, hmono⟩
    exact ⟨hcharge, hdis, hsorted, htrans, hmono,
      tetris_preserves_fiberEnds i σ hσ, tetris_antitone_in i σ hσ⟩
  · intro σ hσ₃ hτ₁ hκ₀
    exact successive_images_of_intermediate_ends σ hσ₃ hτ₁ hκ₀
  · intro lo σ hi hloEnds hhiEnds hloMono hhiMono hbetween
    exact successive_images_of_sandwich lo σ hi hloEnds hhiEnds hloMono hhiMono hbetween
  · intro n Θ₁ Θ₂ M σ hσ i
    exact sorting_periodic n Θ₁ Θ₂ M σ hσ i

end TiltedIsing.Impl.Tetris

end
