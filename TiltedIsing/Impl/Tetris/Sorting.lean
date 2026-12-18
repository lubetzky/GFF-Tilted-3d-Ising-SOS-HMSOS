-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.Charge
public import TiltedIsing.Frozen.Defs.TiltedConfigs
public import TiltedIsing.Frozen.Defs.IsingEnergy

/-!
# Sorting estimates for Tetris

The local statements formalize the paper, the proof of Proposition 2.2 [`prop:sorting`]. Periodic
statements use the frozen carrier `TiltedIsing.tiltedConfigs` and its energy definition.
-/

@[expose] public section

namespace TiltedIsing.Impl.Tetris

/-- Consecutive positions in one fiber disagree (the proof of Proposition 2.2 [`prop:sorting`]). -/
def fiberDisagreements (ω : ℤ → Bool) : Set ℤ :=
  {z | ω z ≠ ω (z + 1)}

/-- The coordinatewise successor in direction `j`. -/
def stepCube (c : ℤ × ℤ × ℤ) (j : Fin 3) : ℤ × ℤ × ℤ :=
  setCubeCoord c j (cubeCoord c j + 1)

/-- The spin does not increase along the positive `j` direction. -/
def AntitoneIn (j : Fin 3) (σ : ℤ × ℤ × ℤ → Bool) : Prop :=
  ∀ c, σ (stepCube c j) ≤ σ c

/-- A configuration is bounded between occupied and vacant half-spaces normal to the diagonal
(proof of Proposition 2.2 [`prop:sorting`]). -/
def DiagBounded (N : ℕ) (σ : ℤ × ℤ × ℤ → Bool) : Prop :=
  ∀ c, (c.1 + c.2.1 + c.2.2 < -(N : ℤ) → σ c = true) ∧
    ((N : ℤ) < c.1 + c.2.1 + c.2.2 → σ c = false)

private def cubeDiag (c : ℤ × ℤ × ℤ) : ℤ := c.1 + c.2.1 + c.2.2

private theorem cubeDiag_setCubeCoord (c : ℤ × ℤ × ℤ) (i : Fin 3) (z : ℤ) :
    cubeDiag (setCubeCoord c i z) = cubeDiag c - cubeCoord c i + z := by
  fin_cases i <;> simp [cubeDiag, setCubeCoord, cubeCoord] <;> omega

private theorem cubeCoord_setCubeCoord_ne {i j : Fin 3} (hij : i ≠ j)
    (c : ℤ × ℤ × ℤ) (z : ℤ) :
    cubeCoord (setCubeCoord c j z) i = cubeCoord c i := by
  fin_cases i <;> fin_cases j <;> simp_all [setCubeCoord, cubeCoord]

private theorem finite_positive_charge_set_aux (ω : ℤ → Bool) (hω : HasEnds ω) :
    {z : ℤ | 0 ≤ z ∧ ω z = true}.Finite := by
  rcases hω with ⟨_, ⟨R, hR⟩⟩
  apply (Set.finite_Ico 0 R).subset
  intro z hz
  refine ⟨hz.1, ?_⟩
  by_contra hnot
  have htail := hR z (le_of_not_gt hnot)
  have hbad : true = false := hz.2.symm.trans htail
  cases hbad

private theorem finite_negative_hole_set_aux (ω : ℤ → Bool) (hω : HasEnds ω) :
    {z : ℤ | z < 0 ∧ ω z = false}.Finite := by
  rcases hω with ⟨⟨L, hL⟩, _⟩
  apply (Set.finite_Ico L 0).subset
  intro z hz
  refine ⟨?_, hz.1⟩
  by_contra hnot
  have htrue : ω z = true := hL z (lt_of_not_ge hnot)
  have hbad : false = true := hz.2.symm.trans htrue
  cases hbad

private theorem charge_mono_aux (ω ω' : ℤ → Bool) (hω : HasEnds ω) (hω' : HasEnds ω')
    (hord : ∀ z, ω z ≤ ω' z) : charge ω ≤ charge ω' := by
  have hpos : {z : ℤ | 0 ≤ z ∧ ω z = true} ⊆
      {z : ℤ | 0 ≤ z ∧ ω' z = true} := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    have hv := hord z
    rw [hz.2] at hv
    exact le_antisymm (Bool.le_true _) hv
  have hneg : {z : ℤ | z < 0 ∧ ω' z = false} ⊆
      {z : ℤ | z < 0 ∧ ω z = false} := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    have hv := hord z
    rw [hz.2] at hv
    exact le_antisymm hv (Bool.false_le _)
  have hp := Set.ncard_le_ncard hpos (finite_positive_charge_set_aux ω' hω')
  have hn := Set.ncard_le_ncard hneg (finite_negative_hole_set_aux ω hω)
  unfold charge
  exact sub_le_sub (Int.ofNat_le.mpr hp) (Int.ofNat_le.mpr hn)

private theorem graphColumn_hasEnds (h : ℤ) :
    HasEnds (fun z : ℤ => decide (z < h)) := by
  refine ⟨⟨h, ?_⟩, ⟨h, ?_⟩⟩
  · intro z hz
    simp [hz]
  · intro z hz
    simp [not_lt.mpr hz]

private theorem diagBounded_charge_bounds (N : ℕ) (σ : ℤ × ℤ × ℤ → Bool)
    (hdiag : DiagBounded N σ) (i : Fin 3) (hends : HasFiberEnds i σ)
    (c : ℤ × ℤ × ℤ) :
    -(N : ℤ) - (cubeDiag c - cubeCoord c i) ≤ charge (fiber i σ c) ∧
      charge (fiber i σ c) ≤ (N : ℤ) + 1 - (cubeDiag c - cubeCoord c i) := by
  let a := -(N : ℤ) - (cubeDiag c - cubeCoord c i)
  let b := (N : ℤ) + 1 - (cubeDiag c - cubeCoord c i)
  have hlow : ∀ z, (fun z : ℤ => decide (z < a)) z ≤ fiber i σ c z := by
    intro z
    by_cases hz : z < a
    · have hsum : cubeDiag (setCubeCoord c i z) < -(N : ℤ) := by
        rw [cubeDiag_setCubeCoord]
        dsimp [a] at hz ⊢
        omega
      have htrue := (hdiag (setCubeCoord c i z)).1 hsum
      simp [fiber, hz, htrue]
    · simp [hz]
  have hhigh : ∀ z, fiber i σ c z ≤ (fun z : ℤ => decide (z < b)) z := by
    intro z
    by_cases hz : z < b
    · simp [hz]
    · have hz' : b ≤ z := le_of_not_gt hz
      have hsum : (N : ℤ) < cubeDiag (setCubeCoord c i z) := by
        rw [cubeDiag_setCubeCoord]
        dsimp [b] at hz' ⊢
        omega
      have hfalse := (hdiag (setCubeCoord c i z)).2 hsum
      simp [fiber, hz, hfalse]
  constructor
  · have h := charge_mono_aux (fun z : ℤ => decide (z < a)) (fiber i σ c)
      (graphColumn_hasEnds a) (hends c) hlow
    simpa [a, charge_graphColumn] using h
  · have h := charge_mono_aux (fiber i σ c) (fun z : ℤ => decide (z < b))
      (hends c) (graphColumn_hasEnds b) hhigh
    simpa [b, charge_graphColumn] using h

/-- A Tetris map preserves the same diagonal bounds (proof of Proposition 2.2 [`prop:sorting`]). -/
theorem diagBounded_tetris (N : ℕ) (i : Fin 3) (σ : ℤ × ℤ × ℤ → Bool)
    (hdiag : DiagBounded N σ) (hends : HasFiberEnds i σ) :
    DiagBounded N (tetris i σ) := by
  intro c
  have hb := diagBounded_charge_bounds N σ hdiag i hends c
  constructor
  · intro hc
    have hthreshold : cubeCoord c i < -(N : ℤ) - (cubeDiag c - cubeCoord c i) := by
      fin_cases i <;> simp [cubeCoord, cubeDiag] at hc ⊢ <;> omega
    rw [tetris_apply i σ hends c]
    simp only [decide_eq_true_eq]
    exact lt_of_lt_of_le hthreshold hb.1
  · intro hc
    have hthreshold : (N : ℤ) + 1 - (cubeDiag c - cubeCoord c i) ≤ cubeCoord c i := by
      fin_cases i <;> simp [cubeCoord, cubeDiag] at hc ⊢ <;> omega
    rw [tetris_apply i σ hends c]
    simp only [decide_eq_false_iff_not]
    exact not_lt.mpr (le_trans hb.2 hthreshold)

/-- If the input is diagonally bounded, sorting along `i` leaves the prescribed ends along every
other coordinate `j` (proof of Proposition 2.2 [`prop:sorting`]). This is the
conditional plane-case helper arising. -/
theorem tetris_hasFiberEnds_of_diagBounded (N : ℕ) (i j : Fin 3) (hij : i ≠ j)
    (σ : ℤ × ℤ × ℤ → Bool) (hdiag : DiagBounded N σ)
    (hends : HasFiberEnds i σ) : HasFiberEnds j (tetris i σ) := by
  intro c
  let other := cubeDiag c - cubeCoord c i - cubeCoord c j
  let L := -(N : ℤ) - other - cubeCoord c i
  let R := (N : ℤ) + 1 - other - cubeCoord c i
  refine ⟨⟨L, ?_⟩, ⟨R, ?_⟩⟩
  · intro z hz
    have dcoord : cubeCoord (setCubeCoord c j z) i = cubeCoord c i :=
      cubeCoord_setCubeCoord_ne hij c z
    have dsum : cubeDiag (setCubeCoord c j z) - cubeCoord (setCubeCoord c j z) i =
        other + z := by
      rw [cubeDiag_setCubeCoord, dcoord]
      dsimp [other]
      ring
    have hb := diagBounded_charge_bounds N σ hdiag i hends (setCubeCoord c j z)
    have hlt : cubeCoord c i < -(N : ℤ) - other - z := by
      dsimp [L] at hz
      omega
    have hq : cubeCoord c i < charge (fiber i σ (setCubeCoord c j z)) := by
      rw [dsum] at hb
      have hlt' : cubeCoord c i < -(N : ℤ) - (other + z) := by omega
      exact lt_of_lt_of_le hlt' hb.1
    have hv := tetris_apply i σ hends (setCubeCoord c j z)
    change tetris i σ (setCubeCoord c j z) = true
    rw [hv, dcoord]
    simp [hq]
  · intro z hz
    have dcoord : cubeCoord (setCubeCoord c j z) i = cubeCoord c i :=
      cubeCoord_setCubeCoord_ne hij c z
    have dsum : cubeDiag (setCubeCoord c j z) - cubeCoord (setCubeCoord c j z) i =
        other + z := by
      rw [cubeDiag_setCubeCoord, dcoord]
      dsimp [other]
      ring
    have hb := diagBounded_charge_bounds N σ hdiag i hends (setCubeCoord c j z)
    have hle : (N : ℤ) + 1 - other - z ≤ cubeCoord c i := by
      dsimp [R] at hz
      omega
    have hq : charge (fiber i σ (setCubeCoord c j z)) ≤ cubeCoord c i := by
      rw [dsum] at hb
      have hle' : (N : ℤ) + 1 - (other + z) ≤ cubeCoord c i := by omega
      exact le_trans hb.2 hle'
    have hv := tetris_apply i σ hends (setCubeCoord c j z)
    change tetris i σ (setCubeCoord c j z) = false
    rw [hv, dcoord]
    simp [not_lt.mpr hq]

private theorem finite_positive_charge_set (ω : ℤ → Bool) (hω : HasEnds ω) :
    {z : ℤ | 0 ≤ z ∧ ω z = true}.Finite := by
  rcases hω with ⟨_, ⟨R, hR⟩⟩
  apply (Set.finite_Ico 0 R).subset
  intro z hz
  refine ⟨hz.1, ?_⟩
  by_contra hnot
  have htail := hR z (le_of_not_gt hnot)
  have hz' : ω z = true := hz.2
  have hbad : true = false := hz'.symm.trans htail
  cases hbad

private theorem finite_negative_hole_set (ω : ℤ → Bool) (hω : HasEnds ω) :
    {z : ℤ | z < 0 ∧ ω z = false}.Finite := by
  rcases hω with ⟨⟨L, hL⟩, _⟩
  apply (Set.finite_Ico L 0).subset
  intro z hz
  refine ⟨?_, hz.1⟩
  by_contra hnot
  have htrue : ω z = true := hL z (lt_of_not_ge hnot)
  have hbad : false = true := hz.2.symm.trans htrue
  cases hbad

/-- Pointwise order of fibers orders their charges (the proof of Proposition 2.2 [`prop:sorting`]). -/
theorem charge_mono (ω ω' : ℤ → Bool) (hω : HasEnds ω) (hω' : HasEnds ω')
    (hord : ∀ z, ω z ≤ ω' z) : charge ω ≤ charge ω' := by
  have hpos : {z : ℤ | 0 ≤ z ∧ ω z = true} ⊆
      {z : ℤ | 0 ≤ z ∧ ω' z = true} := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    have hv := hord z
    rw [hz.2] at hv
    have : true ≤ ω' z := hv
    exact le_antisymm (Bool.le_true _) this
  have hneg : {z : ℤ | z < 0 ∧ ω' z = false} ⊆
      {z : ℤ | z < 0 ∧ ω z = false} := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    have hv := hord z
    rw [hz.2] at hv
    have : ω z ≤ false := hv
    exact le_antisymm this (Bool.false_le _)
  have hposn := Set.ncard_le_ncard hpos (finite_positive_charge_set ω' hω')
  have hnegn := Set.ncard_le_ncard hneg (finite_negative_hole_set ω hω)
  unfold charge
  exact sub_le_sub (Int.ofNat_le.mpr hposn) (Int.ofNat_le.mpr hnegn)

/-- Pointwise order of fibers orders their sorted step sequences
(the proof of Proposition 2.2 [`prop:sorting`]). -/
theorem sorted_mono (ω ω' : ℤ → Bool) (hω : HasEnds ω) (hω' : HasEnds ω')
    (hord : ∀ z, ω z ≤ ω' z) : ∀ z, sorted ω z ≤ sorted ω' z := by
  have hq := charge_mono ω ω' hω hω' hord
  intro z
  simp only [sorted]
  by_cases hz : z < charge ω
  · have hz' : z < charge ω' := lt_of_lt_of_le hz hq
    simp [hz, hz']
  · simp [hz]

/-- A sorted fiber has exactly one consecutive disagreement (the proof of Proposition 2.2 [`prop:sorting`]). -/
theorem sorted_disagreements_eq_one (ω : ℤ → Bool) :
    (fiberDisagreements (sorted ω)).ncard = 1 := by
  classical
  have hs : fiberDisagreements (sorted ω) = {charge ω - 1} := by
    ext z
    simp only [fiberDisagreements, Set.mem_setOf_eq, Set.mem_singleton_iff, sorted]
    by_cases hz : z < charge ω <;> by_cases hz' : z + 1 < charge ω <;>
      simp [hz, hz'] <;> omega
  rw [hs]
  simp

private def intervalDisagreements (ω : ℤ → Bool) (a : ℤ) (n : ℕ) : Set ℤ :=
  {z | a ≤ z ∧ z < a + (n : ℤ) ∧ ω z ≠ ω (z + 1)}

private theorem intervalDisagreements_finite (ω : ℤ → Bool) (a : ℤ) (n : ℕ) :
    (intervalDisagreements ω a n).Finite := by
  apply (Set.finite_Ico a (a + (n : ℤ))).subset
  intro z hz
  exact ⟨hz.1, hz.2.1⟩

private theorem intervalDisagreements_succ_ncard (ω : ℤ → Bool) (a : ℤ) (n : ℕ) :
    (intervalDisagreements ω a (n + 1)).ncard =
      (intervalDisagreements ω a n).ncard +
        (if ω (a + (n : ℤ)) ≠ ω (a + (n : ℤ) + 1) then 1 else 0) := by
  classical
  let z := a + (n : ℤ)
  have hs : intervalDisagreements ω a (n + 1) =
      if ω z ≠ ω (z + 1) then insert z (intervalDisagreements ω a n)
      else intervalDisagreements ω a n := by
    ext w
    by_cases hw : ω z ≠ ω (z + 1)
    · simp only [if_pos hw, Set.mem_setOf_eq, Set.mem_insert_iff]
      constructor
      · rintro ⟨haw, hwb, hdis⟩
        by_cases hwz : w = z
        · exact Or.inl hwz
        · right
          refine ⟨haw, ?_, hdis⟩
          have hwlt : w < z := by omega
          simpa [z, Int.natCast_succ] using hwlt
      · rintro (rfl | ⟨haw, hwlt, hdis⟩)
        · exact ⟨by dsimp [z]; omega, by dsimp [z]; simp [Int.natCast_succ], hw⟩
        · refine ⟨haw, ?_, hdis⟩
          have : w < a + (n : ℤ) := hwlt
          have hstep : a + (n : ℤ) < a + ((n : ℤ) + 1) := by omega
          rw [Int.natCast_succ]
          exact lt_trans this hstep
    · simp only [if_neg hw, Set.mem_setOf_eq]
      constructor
      · rintro ⟨haw, hwb, hdis⟩
        refine ⟨haw, ?_, hdis⟩
        by_contra hnot
        have hwz : z ≤ w := le_of_not_gt hnot
        have hEq : w = z := by omega
        subst w
        exact hw hdis
      · rintro ⟨haw, hwlt, hdis⟩
        refine ⟨haw, ?_, hdis⟩
        have : a + (n : ℤ) ≤ a + (n : ℤ) + 1 := by omega
        exact lt_of_lt_of_le hwlt (by simpa [Int.natCast_succ] using this)
  have hnot : z ∉ intervalDisagreements ω a n := by
    intro hz
    have : z < a + (n : ℤ) := hz.2.1
    dsimp [z] at this
    omega
  rw [hs]
  by_cases hdis : ω z ≠ ω (z + 1)
  · rw [if_pos hdis, Set.ncard_insert_of_notMem hnot
      (intervalDisagreements_finite ω a n)]
    simp [z, hdis]
  · rw [if_neg hdis]
    simp [z, hdis]

private theorem intervalDisagreements_parity (ω : ℤ → Bool) (a : ℤ) :
    ∀ n : ℕ,
      (intervalDisagreements ω a n).ncard % 2 =
        (if ω a = ω (a + (n : ℤ)) then 0 else 1) := by
  intro n
  induction n with
  | zero =>
      have hempty : intervalDisagreements ω a 0 = ∅ := by
        ext z
        simp [intervalDisagreements]
        omega
      simp [hempty]
  | succ n ih =>
      rw [intervalDisagreements_succ_ncard]
      have hcast : a + ((n + 1 : ℕ) : ℤ) = a + (n : ℤ) + 1 := by
        rw [Int.natCast_succ]
        ring
      rw [hcast]
      cases hfirst : ω a <;> cases hmid : ω (a + (n : ℤ)) <;>
        cases hnext : ω (a + (n : ℤ) + 1) <;>
        simp [hfirst, hmid, hnext] at ih ⊢ <;> omega

/-- A fiber with the prescribed ends has finitely many consecutive disagreements, and their
number is positive and odd (the proof of Proposition 2.2 [`prop:sorting`]). -/
theorem fiber_disagreements_odd (ω : ℤ → Bool) (hω : HasEnds ω) :
    (fiberDisagreements ω).Finite ∧
      Odd (fiberDisagreements ω).ncard ∧ 0 < (fiberDisagreements ω).ncard := by
  classical
  rcases hω with ⟨⟨L, hL⟩, ⟨R, hR⟩⟩
  let a := L - 1
  have hLR : L ≤ R := by
    by_contra hnot
    have hRL : R < L := lt_of_not_ge hnot
    have ht := hL R hRL
    have hb := hR R le_rfl
    simp_all
  have hbound : fiberDisagreements ω ⊆ Set.Ico a R := by
    intro z hz
    refine ⟨?_, ?_⟩
    · by_contra hnot
      have hzL : z < L := by dsimp [a] at hnot; omega
      have hz1L : z + 1 < L := by dsimp [a] at hnot; omega
      have h₁ := hL z hzL
      have h₂ := hL (z + 1) hz1L
      exact hz (h₁.trans h₂.symm)
    · by_contra hnot
      have hzR : R ≤ z := le_of_not_gt hnot
      have h₁ := hR z hzR
      have h₂ := hR (z + 1) (by omega)
      exact hz (h₁.trans h₂.symm)
  have hfinite : (fiberDisagreements ω).Finite := Set.Finite.subset (Set.finite_Ico a R) hbound
  have hEq : fiberDisagreements ω = intervalDisagreements ω a (R - a).toNat := by
    ext z
    simp only [fiberDisagreements, intervalDisagreements, Set.mem_setOf_eq]
    constructor
    · intro hz
      rcases hbound hz with ⟨ha, hzR⟩
      have hlen : a + ((R - a).toNat : ℤ) = R := by
        dsimp [a]
        have hRa : 0 ≤ R - (L - 1) := by omega
        rw [Int.toNat_of_nonneg hRa]
        omega
      exact ⟨ha, by rw [hlen]; exact hzR, hz⟩
    · rintro ⟨_, _, hz⟩
      exact hz
  have hlen : a + ((R - a).toNat : ℤ) = R := by
    dsimp [a]
    have hRa : 0 ≤ R - (L - 1) := by omega
    rw [Int.toNat_of_nonneg hRa]
    omega
  have hstart : ω a = true := hL a (by dsimp [a]; omega)
  have hfinish : ω (a + ((R - a).toNat : ℤ)) = false := by rw [hlen]; exact hR R le_rfl
  rw [hEq]
  refine ⟨intervalDisagreements_finite ω a (R - a).toNat, ?_, ?_⟩
  · have hp := intervalDisagreements_parity ω a (R - a).toNat
    rw [hstart, hfinish] at hp
    have hmod : (intervalDisagreements ω a (R - a).toNat).ncard % 2 = 1 := by simpa using hp
    refine ⟨(intervalDisagreements ω a (R - a).toNat).ncard / 2, ?_⟩
    omega
  · have hp := intervalDisagreements_parity ω a (R - a).toNat
    rw [hstart, hfinish] at hp
    have hmod : (intervalDisagreements ω a (R - a).toNat).ncard % 2 = 1 := by simpa using hp
    omega

private def positiveTrueSites (ω : ℤ → Bool) : Set ℤ :=
  {z | 0 ≤ z ∧ ω z = true}

private def negativeFalseSites (ω : ℤ → Bool) : Set ℤ :=
  {z | z < 0 ∧ ω z = false}

private theorem bool_le_ne_false_true {a b : Bool} (hle : a ≤ b) (hne : a ≠ b) :
    a = false ∧ b = true := by
  cases a with
  | false =>
      cases b with
      | false => simp_all
      | true => simp_all
  | true =>
      cases b with
      | false =>
          have hf : ¬ (true ≤ false) := by decide
          exact False.elim (hf hle)
      | true => simp_all

private theorem ordered_disagreement_gap (ω ν : ℤ → Bool) (hω : HasEnds ω)
    (hν : HasEnds ν) (hord : ∀ z, ω z ≤ ν z) :
    charge ν - charge ω = {z | ω z ≠ ν z}.ncard := by
  classical
  let dp : Set ℤ := {z | 0 ≤ z ∧ ω z ≠ ν z}
  let dn : Set ℤ := {z | z < 0 ∧ ω z ≠ ν z}
  have hpSub : positiveTrueSites ω ⊆ positiveTrueSites ν := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    have hv := hord z
    rw [hz.2] at hv
    exact le_antisymm (Bool.le_true _) hv
  have hnSub : negativeFalseSites ν ⊆ negativeFalseSites ω := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    have hv := hord z
    rw [hz.2] at hv
    exact le_antisymm hv (Bool.false_le _)
  have hpFin := finite_positive_charge_set ν hν
  have hnFin := finite_negative_hole_set ω hω
  have hpDiff : positiveTrueSites ν \ positiveTrueSites ω = dp := by
    ext z
    simp only [Set.mem_sdiff, positiveTrueSites, dp, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨hz, hνz⟩, hωz⟩
      refine ⟨hz, ?_⟩
      intro heq
      have : ω z = true := heq.trans hνz
      exact hωz ⟨hz, this⟩
    · rintro ⟨hz, hdis⟩
      refine ⟨⟨hz, ?_⟩, ?_⟩
      · exact (bool_le_ne_false_true (hord z) hdis).2
      · intro htrue
        exact hdis (htrue.2.trans (bool_le_ne_false_true (hord z) hdis).2.symm)
  have hnDiff : negativeFalseSites ω \ negativeFalseSites ν = dn := by
    ext z
    simp only [Set.mem_sdiff, negativeFalseSites, dn, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨hz, hωz⟩, hνz⟩
      refine ⟨hz, ?_⟩
      intro heq
      have : ν z = false := heq.symm.trans hωz
      exact hνz ⟨hz, this⟩
    · rintro ⟨hz, hdis⟩
      refine ⟨⟨hz, ?_⟩, ?_⟩
      · exact (bool_le_ne_false_true (hord z) hdis).1
      · intro hfalse
        exact hdis ((bool_le_ne_false_true (hord z) hdis).1.trans hfalse.2.symm)
  have hdpFin : dp.Finite := by
    rw [← hpDiff]
    exact hpFin.sdiff
  have hdnFin : dn.Finite := by
    rw [← hnDiff]
    exact hnFin.sdiff
  have hdecomp : {z | ω z ≠ ν z} = dp ∪ dn := by
    ext z
    by_cases hz : 0 ≤ z
    · simp [dp, dn, hz]
    · have hz' : z < 0 := by omega
      simp [dp, dn, hz, hz']
  have hdisj : Disjoint dp dn := by
    refine Set.disjoint_left.mpr ?_
    intro z hp hn
    exact (not_lt_of_ge hp.1) hn.1
  have hdp : (dp.ncard : ℤ) + (positiveTrueSites ω).ncard =
      (positiveTrueSites ν).ncard := by
    have h := Set.ncard_sdiff_add_ncard_of_subset hpSub hpFin
    rw [hpDiff] at h
    exact_mod_cast h
  have hdn : (dn.ncard : ℤ) + (negativeFalseSites ν).ncard =
      (negativeFalseSites ω).ncard := by
    have h := Set.ncard_sdiff_add_ncard_of_subset hnSub hnFin
    rw [hnDiff] at h
    exact_mod_cast h
  have hsum : (dp ∪ dn).ncard = dp.ncard + dn.ncard :=
    Set.ncard_union_eq hdisj hdpFin hdnFin
  rw [hdecomp, hsum]
  unfold charge
  simp only [positiveTrueSites] at hdp
  simp only [negativeFalseSites] at hdn
  omega

/-- Sorting two end-prescribed fibers leaves exactly the charge difference many transverse
disagreements, bounded by the original disagreement count (the proof of Proposition 2.2 [`prop:sorting`]). -/
theorem sorted_transverse_disagreements (ω ν : ℤ → Bool) (hω : HasEnds ω) (hν : HasEnds ν) :
    ({z : ℤ | sorted ω z ≠ sorted ν z}).ncard =
        Int.natAbs (charge ω - charge ν) ∧
      Int.natAbs (charge ω - charge ν) ≤ ({z : ℤ | ω z ≠ ν z}).ncard := by
  classical
  have hset : {z : ℤ | sorted ω z ≠ sorted ν z} =
      Set.Ico (min (charge ω) (charge ν)) (max (charge ω) (charge ν)) := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_Ico, sorted]
    by_cases hq : charge ω ≤ charge ν <;> simp [hq] <;> omega
  have hcard : ({z : ℤ | sorted ω z ≠ sorted ν z}).ncard =
      Int.natAbs (charge ω - charge ν) := by
    rw [hset]
    by_cases hq : charge ω ≤ charge ν
    · simp only [min_eq_left hq, max_eq_right hq, Set.ncard_Ico, Int.card_Ico]
      have hnonneg : 0 ≤ charge ν - charge ω := by omega
      have habs : Int.natAbs (charge ω - charge ν) = (charge ν - charge ω).toNat := by
        have hcast₁ : (Int.natAbs (charge ω - charge ν) : ℤ) = charge ν - charge ω := by
          rw [show charge ω - charge ν = -(charge ν - charge ω) by omega,
            Int.natAbs_neg, Int.natAbs_of_nonneg hnonneg]
        have hcast₂ : ((charge ν - charge ω).toNat : ℤ) = charge ν - charge ω :=
          Int.toNat_of_nonneg hnonneg
        exact_mod_cast hcast₁.trans hcast₂.symm
      exact habs.symm
    · have hq' : charge ν ≤ charge ω := le_of_not_ge hq
      simp only [min_eq_right hq', max_eq_left hq', Set.ncard_Ico, Int.card_Ico]
      have hnonneg : 0 ≤ charge ω - charge ν := by omega
      have habs : Int.natAbs (charge ω - charge ν) = (charge ω - charge ν).toNat := by
        have hcast₁ : (Int.natAbs (charge ω - charge ν) : ℤ) = charge ω - charge ν :=
          Int.natAbs_of_nonneg hnonneg
        have hcast₂ : ((charge ω - charge ν).toNat : ℤ) = charge ω - charge ν :=
          Int.toNat_of_nonneg hnonneg
        exact_mod_cast hcast₁.trans hcast₂.symm
      exact habs.symm
  refine ⟨hcard, ?_⟩
  let lo : ℤ → Bool := fun z => min (ω z) (ν z)
  let hi : ℤ → Bool := fun z => max (ω z) (ν z)
  have hlo : HasEnds lo := by
    rcases hω with ⟨⟨L, hL⟩, ⟨R, hR⟩⟩
    rcases hν with ⟨⟨L', hL'⟩, ⟨R', hR'⟩⟩
    refine ⟨⟨min L L', ?_⟩, ⟨max R R', ?_⟩⟩
    · intro z hz
      have hz₁ : z < L := lt_of_lt_of_le hz (min_le_left _ _)
      have hz₂ : z < L' := lt_of_lt_of_le hz (min_le_right _ _)
      simp [lo, hL z hz₁, hL' z hz₂]
    · intro z hz
      have hz₁ : R ≤ z := le_trans (le_max_left _ _) hz
      have hz₂ : R' ≤ z := le_trans (le_max_right _ _) hz
      simp [lo, hR z hz₁, hR' z hz₂]
  have hhi : HasEnds hi := by
    rcases hω with ⟨⟨L, hL⟩, ⟨R, hR⟩⟩
    rcases hν with ⟨⟨L', hL'⟩, ⟨R', hR'⟩⟩
    refine ⟨⟨min L L', ?_⟩, ⟨max R R', ?_⟩⟩
    · intro z hz
      have hz₁ : z < L := lt_of_lt_of_le hz (min_le_left _ _)
      have hz₂ : z < L' := lt_of_lt_of_le hz (min_le_right _ _)
      simp [hi, hL z hz₁, hL' z hz₂]
    · intro z hz
      have hz₁ : R ≤ z := le_trans (le_max_left _ _) hz
      have hz₂ : R' ≤ z := le_trans (le_max_right _ _) hz
      simp [hi, hR z hz₁, hR' z hz₂]
  have hloω : ∀ z, lo z ≤ ω z := by
    intro z
    cases hw : ω z <;> cases hv : ν z <;> simp [lo, hw, hv]
  have hωhi : ∀ z, ω z ≤ hi z := by
    intro z
    cases hw : ω z <;> cases hv : ν z <;> simp [hi, hw, hv]
  have hloν : ∀ z, lo z ≤ ν z := by
    intro z
    cases hw : ω z <;> cases hv : ν z <;> simp [lo, hw, hv]
  have hνhi : ∀ z, ν z ≤ hi z := by
    intro z
    cases hw : ω z <;> cases hv : ν z <;> simp [hi, hw, hv]
  have hqωlo := charge_mono lo ω hlo hω hloω
  have hqωhi := charge_mono ω hi hω hhi hωhi
  have hqνlo := charge_mono lo ν hlo hν hloν
  have hqνhi := charge_mono ν hi hν hhi hνhi
  have hgap := ordered_disagreement_gap lo hi hlo hhi (by
    intro z
    cases hw : ω z <;> cases hv : ν z <;> simp [lo, hi, hw, hv])
  have hsets : {z : ℤ | lo z ≠ hi z} = {z : ℤ | ω z ≠ ν z} := by
    ext z
    cases hw : ω z <;> cases hv : ν z <;> simp [lo, hi, hw, hv]
  rw [hsets] at hgap
  rcases le_total (charge ω) (charge ν) with h | h
  · have hbound : charge ν - charge ω ≤ charge hi - charge lo := by omega
    have habs : Int.natAbs (charge ω - charge ν) = charge ν - charge ω := by
      rw [show charge ω - charge ν = -(charge ν - charge ω) by omega,
        Int.natAbs_neg, Int.natAbs_of_nonneg (by omega)]
    have hboundCast : (Int.natAbs (charge ω - charge ν) : ℤ) ≤
        ({z : ℤ | ω z ≠ ν z}.ncard : ℤ) := by
      rw [habs, ← hgap]
      exact hbound
    exact_mod_cast hboundCast
  · have hbound : charge ω - charge ν ≤ charge hi - charge lo := by omega
    have habs : Int.natAbs (charge ω - charge ν) = charge ω - charge ν :=
      Int.natAbs_of_nonneg (by omega)
    have hboundCast : (Int.natAbs (charge ω - charge ν) : ℤ) ≤
        ({z : ℤ | ω z ≠ ν z}.ncard : ℤ) := by
      rw [habs, ← hgap]
      exact hbound
    exact_mod_cast hboundCast

/-- Pointwise sorting preserves the charge of every fiber
(Proposition 2.2 [`prop:sorting`]). -/
theorem tetris_preserves_charge (i : Fin 3) (σ : ℤ × ℤ × ℤ → Bool)
    (hσ : HasFiberEnds i σ) (c : ℤ × ℤ × ℤ) :
    charge (fiber i (tetris i σ) c) = charge (fiber i σ c) := by
  rw [tetris_fiber_sorted i σ hσ c]
  exact charge_sorted _ (hσ c)

private theorem fiber_step_order (i j : Fin 3) (hij : i ≠ j)
    (σ : ℤ × ℤ × ℤ → Bool) (hσ : AntitoneIn j σ) (c : ℤ × ℤ × ℤ) :
    ∀ z, fiber i σ (stepCube c j) z ≤ fiber i σ c z := by
  intro z
  have hcomm : setCubeCoord (stepCube c j) i z =
      stepCube (setCubeCoord c i z) j := by
    fin_cases i <;> fin_cases j <;> simp_all [stepCube, setCubeCoord, cubeCoord]
  rw [fiber, hcomm, fiber]
  exact hσ (setCubeCoord c i z)

/-- Sorting preserves antitonicity in every other coordinate
(the proof of Proposition 2.2 [`prop:sorting`]). -/
theorem tetris_preserves_monotone (i j : Fin 3) (hij : i ≠ j)
    (σ : ℤ × ℤ × ℤ → Bool) (hσ : HasFiberEnds i σ)
    (hmono : AntitoneIn j σ) : AntitoneIn j (tetris i σ) := by
  intro c
  have hseq := fiber_step_order i j hij σ hmono c
  have hsorted := sorted_mono (fiber i σ (stepCube c j)) (fiber i σ c)
    (hσ (stepCube c j)) (hσ c) hseq
  have hcoord : cubeCoord (stepCube c j) i = cubeCoord c i := by
    fin_cases i <;> fin_cases j <;> simp_all [stepCube, setCubeCoord, cubeCoord]
  have hval := hsorted (cubeCoord c i)
  change sorted (fiber i σ (stepCube c j)) (cubeCoord (stepCube c j) i) ≤
    sorted (fiber i σ c) (cubeCoord c i)
  rw [hcoord]
  exact hval

/-- The plane-local clauses of sorting: charge is preserved, the longitudinal and transverse
disagreement counts satisfy their fiberwise estimates, and each existing coordinate monotonicity
is preserved (the proof of Proposition 2.2 [`prop:sorting`]). -/
theorem sorting_plane_local (i : Fin 3) (σ : ℤ × ℤ × ℤ → Bool)
    (hσ : HasFiberEnds i σ) :
    (∀ c, charge (fiber i (tetris i σ) c) = charge (fiber i σ c)) ∧
    (∀ c, (fiberDisagreements (fiber i σ c)).Finite ∧
      Odd (fiberDisagreements (fiber i σ c)).ncard ∧
        0 < (fiberDisagreements (fiber i σ c)).ncard) ∧
    (∀ c, (fiberDisagreements (fiber i (tetris i σ) c)).ncard = 1) ∧
    (∀ j, ∀ (_hij : j ≠ i), ∀ c,
      ({z : ℤ | sorted (fiber i σ c) z ≠
        sorted (fiber i σ (stepCube c j)) z}).ncard =
          Int.natAbs (charge (fiber i σ c) - charge (fiber i σ (stepCube c j))) ∧
        Int.natAbs (charge (fiber i σ c) - charge (fiber i σ (stepCube c j))) ≤
          ({z : ℤ | fiber i σ c z ≠ fiber i σ (stepCube c j) z}).ncard) ∧
    (∀ j, ∀ (hij : j ≠ i), AntitoneIn j σ →
      AntitoneIn j (tetris i σ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c
    exact tetris_preserves_charge i σ hσ c
  · intro c
    exact fiber_disagreements_odd (fiber i σ c) (hσ c)
  · intro c
    rw [tetris_fiber_sorted i σ hσ c]
    exact sorted_disagreements_eq_one (fiber i σ c)
  · intro j hij c
    exact sorted_transverse_disagreements (fiber i σ c)
      (fiber i σ (stepCube c j)) (hσ c) (hσ (stepCube c j))
  · intro j hij hmono
    exact tetris_preserves_monotone i j hij.symm σ hσ hmono

private def f34VerticalFiber (s : ℤ) : ℤ → Bool :=
  fun z => decide (z < -s ∨ (0 < s ∧ s ≤ z ∧ z < 3 * s))

/-- A plane configuration with all coordinate fiber ends whose vertical sorting loses the
horizontal vacant end. This is why Proposition 2.2 [`prop:sorting`] assumes the prescribed ends for the fibers of the
successive images. -/
private def f34Configuration : ℤ × ℤ × ℤ → Bool :=
  fun c => f34VerticalFiber (c.1 + c.2.1) c.2.2

private theorem f34_vertical_hasEnds (s : ℤ) : HasEnds (f34VerticalFiber s) := by
  refine ⟨⟨-s, ?_⟩, ⟨max (-s) (3 * s), ?_⟩⟩
  · intro z hz
    simp [f34VerticalFiber, hz]
  · intro z hz
    have hbase : ¬ z < -s := by
      have hs : -s ≤ max (-s) (3 * s) := le_max_left _ _
      exact not_lt.mpr (le_trans hs hz)
    have hspike : ¬ (0 < s ∧ s ≤ z ∧ z < 3 * s) := by
      intro h
      have hs : 3 * s ≤ max (-s) (3 * s) := le_max_right _ _
      exact (not_lt_of_ge (le_trans hs hz)) h.2.2
    simp [f34VerticalFiber, hbase, hspike]

private theorem f34_charge (s : ℤ) (hs : 0 < s) :
    charge (f34VerticalFiber s) = s := by
  have hpos : {z : ℤ | 0 ≤ z ∧ f34VerticalFiber s z = true} = Set.Ico s (3 * s) := by
    ext z
    simp [f34VerticalFiber, hs]
    omega
  have hneg : {z : ℤ | z < 0 ∧ f34VerticalFiber s z = false} = Set.Ico (-s) 0 := by
    ext z
    simp [f34VerticalFiber, hs]
    omega
  unfold charge
  rw [hpos, hneg]
  simp only [Set.ncard_Ico, Int.card_Ico]
  have hp : 0 ≤ 3 * s - s := by omega
  have hn : 0 ≤ 0 - -s := by omega
  rw [Int.toNat_of_nonneg hp, Int.toNat_of_nonneg hn]
  omega

/-- The plane hypothesis that all coordinate fibers have prescribed ends does not suffice to
preserve those ends after sorting; this is why Proposition 2.2 [`prop:sorting`] assumes the prescribed
ends for the fibers of the successive images. -/
theorem not_hasFiberEnds_tetris_counterexample :
    ∃ σ : ℤ × ℤ × ℤ → Bool,
      HasFiberEnds 0 σ ∧ HasFiberEnds 1 σ ∧ HasFiberEnds 2 σ ∧
        ¬ HasFiberEnds 0 (tetris 2 σ) := by
  refine ⟨f34Configuration, ?_, ?_, ?_, ?_⟩
  · intro c
    rcases c with ⟨x, y, z⟩
    refine ⟨⟨-z - y, ?_⟩, ⟨max (-z - y + 1) (z - y + 1), ?_⟩⟩
    · intro x' hx'
      have hs : x' + y < -z := by omega
      change f34VerticalFiber (x' + y) z = true
      change decide (z < -(x' + y) ∨
        (0 < x' + y ∧ x' + y ≤ z ∧ z < 3 * (x' + y))) = true
      apply decide_eq_true_eq.mpr
      exact Or.inl (by omega)
    · intro x' hx'
      have hbase : ¬ x' + y < -z := by omega
      have hspike : ¬ (0 < x' + y ∧ x' + y ≤ z ∧ z < 3 * (x' + y)) := by omega
      change f34VerticalFiber (x' + y) z = false
      change decide (z < -(x' + y) ∨
        (0 < x' + y ∧ x' + y ≤ z ∧ z < 3 * (x' + y))) = false
      apply decide_eq_false_iff_not.mpr
      rintro (hb | hs)
      · exact hbase (by omega)
      · exact hspike hs
  · intro c
    rcases c with ⟨x, y, z⟩
    refine ⟨⟨-z - x, ?_⟩, ⟨max (-z - x + 1) (z - x + 1), ?_⟩⟩
    · intro y' hy'
      have hs : x + y' < -z := by omega
      change f34VerticalFiber (x + y') z = true
      change decide (z < -(x + y') ∨
        (0 < x + y' ∧ x + y' ≤ z ∧ z < 3 * (x + y'))) = true
      apply decide_eq_true_eq.mpr
      exact Or.inl (by omega)
    · intro y' hy'
      have hbase : ¬ x + y' < -z := by omega
      have hspike : ¬ (0 < x + y' ∧ x + y' ≤ z ∧ z < 3 * (x + y')) := by omega
      change f34VerticalFiber (x + y') z = false
      change decide (z < -(x + y') ∨
        (0 < x + y' ∧ x + y' ≤ z ∧ z < 3 * (x + y'))) = false
      apply decide_eq_false_iff_not.mpr
      rintro (hb | hs)
      · exact hbase (by omega)
      · exact hspike hs
  · intro c
    exact f34_vertical_hasEnds (c.1 + c.2.1)
  · intro hsorted
    rcases hsorted (0, 0, 0) with ⟨_, ⟨R, hR⟩⟩
    let x := max R 1
    have hxR : R ≤ x := le_max_left _ _
    have hxpos : 0 < x := by
      have hxone : 1 ≤ max R 1 := le_max_right _ _
      change 0 < max R 1
      omega
    have hval : tetris 2 f34Configuration (x, 0, 0) = true := by
      rw [tetris_apply 2 f34Configuration
        (by intro c; exact f34_vertical_hasEnds (c.1 + c.2.1)) (x, 0, 0)]
      have hq : charge (fiber 2 f34Configuration (x, 0, 0)) = x := by
        have hf : fiber 2 f34Configuration (x, 0, 0) = f34VerticalFiber x := by
          funext z
          simp [fiber, setCubeCoord, cubeCoord, f34Configuration]
        rw [hf]
        exact f34_charge x hxpos
      simp only [cubeCoord, hq, decide_eq_true_eq]
      exact hxpos
    have hfalse := hR x hxR
    change tetris 2 f34Configuration (x, 0, 0) = false at hfalse
    rw [hval] at hfalse
    cases hfalse

/-- A configuration is a graph configuration when each vertical fiber is the graph column at its
column height (the proof of Proposition 2.2 [`prop:sorting`]). -/
def IsGraphConfiguration (σ : ℤ × ℤ × ℤ → Bool) : Prop :=
  ∀ x z, σ (x.1, x.2, z) = decide (z < TiltedIsing.columnHeight σ x)

/-- An HMSOS surface is a graph configuration whose heights are non-increasing in `x₂`
(the proof of Proposition 2.2 [`prop:sorting`]). -/
def IsHMSOSSurface (σ : ℤ × ℤ × ℤ → Bool) : Prop :=
  IsGraphConfiguration σ ∧
    ∀ x₁ x₂, TiltedIsing.columnHeight σ (x₁, x₂ + 1) ≤
      TiltedIsing.columnHeight σ (x₁, x₂)

/-- A monotone surface is non-increasing along each positive coordinate direction
(the proof of Proposition 2.2 [`prop:sorting`]). -/
def IsMonotoneSurface (σ : ℤ × ℤ × ℤ → Bool) : Prop :=
  AntitoneIn 0 σ ∧ AntitoneIn 1 σ ∧ AntitoneIn 2 σ

private theorem sorted_succ_le (ω : ℤ → Bool) (z : ℤ) :
    sorted ω (z + 1) ≤ sorted ω z := by
  simp only [sorted]
  by_cases hz : z + 1 < charge ω
  · have hz' : z < charge ω := by omega
    simp [hz, hz']
  · simp [hz]

/-- Sorting makes every fiber non-increasing in its sorting direction. -/
theorem tetris_antitone_in (i : Fin 3) (σ : ℤ × ℤ × ℤ → Bool)
    (hσ : HasFiberEnds i σ) : AntitoneIn i (tetris i σ) := by
  intro c
  have hcoord : cubeCoord (stepCube c i) i = cubeCoord c i + 1 := by
    fin_cases i <;> simp [stepCube, setCubeCoord, cubeCoord]
  have hfiber : fiber i σ (stepCube c i) = fiber i σ c := by
    funext z
    fin_cases i <;> simp [stepCube, setCubeCoord, cubeCoord, fiber]
  change sorted (fiber i σ (stepCube c i)) (cubeCoord (stepCube c i) i) ≤
    sorted (fiber i σ c) (cubeCoord c i)
  rw [hfiber, hcoord]
  exact sorted_succ_le (fiber i σ c) (cubeCoord c i)

/-- Sorting preserves prescribed ends on its own fibers. -/
theorem tetris_preserves_fiberEnds (i : Fin 3) (σ : ℤ × ℤ × ℤ → Bool)
    (hσ : HasFiberEnds i σ) : HasFiberEnds i (tetris i σ) := by
  intro c
  rw [tetris_fiber_sorted i σ hσ c]
  exact sorted_hasEnds _

/-- Sorting vertically produces a graph configuration (the proof of Proposition 2.2 [`prop:sorting`]). -/
theorem tetris_vertical_graph (σ : ℤ × ℤ × ℤ → Bool)
    (hσ : HasFiberEnds 2 σ) : IsGraphConfiguration (tetris 2 σ) := by
  intro x z
  calc
    tetris 2 σ (x.1, x.2, z) =
        decide (z < charge (fiber 2 σ (x.1, x.2, z))) :=
      tetris_apply 2 σ hσ (x.1, x.2, z)
    _ = decide (z < charge (fiber 2 σ (x.1, x.2, 0))) := by rfl
    _ = decide (z < charge (fiber 2 (tetris 2 σ) (x.1, x.2, 0))) := by
      rw [← tetris_preserves_charge 2 σ hσ (x.1, x.2, 0)]
    _ = decide (z < TiltedIsing.columnHeight (tetris 2 σ) x) := by
      rw [← charge_column_eq_columnHeight]

private theorem graph_of_antitone_vertical (σ : ℤ × ℤ × ℤ → Bool)
    (hends : HasFiberEnds 2 σ) (hmono : AntitoneIn 2 σ) : IsGraphConfiguration σ := by
  intro x z
  let ω := fiber 2 σ (x.1, x.2, 0)
  have hω : HasEnds ω := hends (x.1, x.2, 0)
  have hanti : Antitone ω := antitone_int_of_succ_le (f := ω) (by
    intro k
    have hk := hmono (x.1, x.2, k)
    simpa [ω, AntitoneIn, stepCube, setCubeCoord, cubeCoord, fiber] using hk)
  have heq := sorted_unique ω hω ω hω hanti rfl
  have heval := congrFun heq z
  have hcol : charge ω = TiltedIsing.columnHeight σ x := by
    simpa [ω] using charge_column_eq_columnHeight σ x
  simpa [ω, fiber, setCubeCoord, sorted, hcol] using heval

/-- For a vertically antitone configuration, its column height is the charge of the vertical
fiber and inherits any pointwise order between neighboring vertical fibers. -/
theorem columnHeight_antitone_x2 (σ : ℤ × ℤ × ℤ → Bool)
    (hends : HasFiberEnds 2 σ) (hmono : AntitoneIn 1 σ) :
    ∀ x₁ x₂, TiltedIsing.columnHeight σ (x₁, x₂ + 1) ≤
      TiltedIsing.columnHeight σ (x₁, x₂) := by
  intro x₁ x₂
  rw [← charge_column_eq_columnHeight, ← charge_column_eq_columnHeight]
  apply charge_mono (fiber 2 σ (x₁, x₂ + 1, 0)) (fiber 2 σ (x₁, x₂, 0))
  · exact hends (x₁, x₂ + 1, 0)
  · exact hends (x₁, x₂, 0)
  · intro z
    have hz := hmono (x₁, x₂, z)
    simpa [AntitoneIn, stepCube, setCubeCoord, cubeCoord, fiber] using hz

/-- The second sorting image is an HMSOS surface under the sufficient diagonal bound. This is a
conditional plane-case helper, not the source node (the proof of Proposition 2.2 [`prop:sorting`]). -/
theorem tetris_two_hmsos_of_diagBounded (N : ℕ) (σ : ℤ × ℤ × ℤ → Bool)
    (hdiag : DiagBounded N σ) (hσ : HasFiberEnds 2 σ) :
    IsHMSOSSurface (tetris 1 (tetris 2 σ)) := by
  let τ := tetris 2 σ
  have hdiagτ : DiagBounded N τ := diagBounded_tetris N 2 σ hdiag hσ
  have hendsτ₂ : HasFiberEnds 2 τ := tetris_preserves_fiberEnds 2 σ hσ
  have hendsτ₁ : HasFiberEnds 1 τ :=
    tetris_hasFiberEnds_of_diagBounded N 2 1 (by decide) σ hdiag hσ
  have hendsκ₂ : HasFiberEnds 2 (tetris 1 τ) :=
    tetris_hasFiberEnds_of_diagBounded N 1 2 (by decide) τ hdiagτ hendsτ₁
  have hantiτ₂ : AntitoneIn 2 τ := tetris_antitone_in 2 σ hσ
  have hantiκ₂ : AntitoneIn 2 (tetris 1 τ) :=
    tetris_preserves_monotone 1 2 (by decide) τ hendsτ₁ hantiτ₂
  have hantiκ₁ : AntitoneIn 1 (tetris 1 τ) := tetris_antitone_in 1 τ hendsτ₁
  constructor
  · exact graph_of_antitone_vertical (tetris 1 τ) hendsκ₂ hantiκ₂
  · exact columnHeight_antitone_x2 (tetris 1 τ) hendsκ₂ hantiκ₁

/-- The three successive images are respectively graph, HMSOS, and monotone surfaces under a
diagonal bound (the proof of Proposition 2.2 [`prop:sorting`]). This is the conditional plane-case helper. -/
theorem successive_images_of_diagBounded (N : ℕ) (σ : ℤ × ℤ × ℤ → Bool)
    (hdiag : DiagBounded N σ) (hσ : HasFiberEnds 0 σ ∧ HasFiberEnds 1 σ ∧ HasFiberEnds 2 σ) :
    IsGraphConfiguration (tetris 2 σ) ∧
      IsHMSOSSurface (tetris 1 (tetris 2 σ)) ∧
      IsMonotoneSurface (tetris 0 (tetris 1 (tetris 2 σ))) := by
  rcases hσ with ⟨hσ₀, hσ₁, hσ₂⟩
  let τ := tetris 2 σ
  let κ := tetris 1 τ
  have hdiagτ : DiagBounded N τ := diagBounded_tetris N 2 σ hdiag hσ₂
  have hendsτ₁ : HasFiberEnds 1 τ :=
    tetris_hasFiberEnds_of_diagBounded N 2 1 (by decide) σ hdiag hσ₂
  have hdiagκ : DiagBounded N κ := diagBounded_tetris N 1 τ hdiagτ hendsτ₁
  have hendsκ₀ : HasFiberEnds 0 κ :=
    tetris_hasFiberEnds_of_diagBounded N 1 0 (by decide) τ hdiagτ hendsτ₁
  have hendsκ₂ : HasFiberEnds 2 κ :=
    tetris_hasFiberEnds_of_diagBounded N 1 2 (by decide) τ hdiagτ hendsτ₁
  have hantiτ₂ : AntitoneIn 2 τ := tetris_antitone_in 2 σ hσ₂
  have hantiκ₂ : AntitoneIn 2 κ := tetris_preserves_monotone 1 2 (by decide) τ hendsτ₁ hantiτ₂
  have hantiκ₁ : AntitoneIn 1 κ := tetris_antitone_in 1 τ hendsτ₁
  have hendsφ₂ : HasFiberEnds 2 (tetris 0 κ) :=
    tetris_hasFiberEnds_of_diagBounded N 0 2 (by decide) κ hdiagκ hendsκ₀
  have hantiφ₂ : AntitoneIn 2 (tetris 0 κ) :=
    tetris_preserves_monotone 0 2 (by decide) κ hendsκ₀ hantiκ₂
  have hantiφ₁ : AntitoneIn 1 (tetris 0 κ) :=
    tetris_preserves_monotone 0 1 (by decide) κ hendsκ₀ hantiκ₁
  have hantiφ₀ : AntitoneIn 0 (tetris 0 κ) := tetris_antitone_in 0 κ hendsκ₀
  exact ⟨tetris_vertical_graph σ hσ₂,
    tetris_two_hmsos_of_diagBounded N σ hdiag hσ₂,
    ⟨hantiφ₀, hantiφ₁, hantiφ₂⟩⟩

end TiltedIsing.Impl.Tetris

end
