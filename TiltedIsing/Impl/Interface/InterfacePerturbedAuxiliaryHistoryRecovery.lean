-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistorySector
public import TiltedIsing.Impl.Tetris.SortingPeriodic
public import TiltedIsing.Impl.Sos.AxisQuotientBridge
public import TiltedIsing.Impl.Interface.InterfaceComponentsDeletion
public import TiltedIsing.Impl.Interface.FirstFiberBudgetPressure

/-! # Recovery of the physical carriers from the lattice-parametrized ones

At the physical period map `P = physicalPeriods n Θ₁ Θ₂` the lattice-free admissibility clauses of
`InterfacePerturbedAuxiliaryHistory.lean` agree with the slab clauses of the physical carriers
(Definition 1.1 [`def:3dIsing`]; Definition 3.13 [`def:two-step-history`]). -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
noncomputable section
open scoped Classical

/-- A `physicalPeriods`-periodic configuration with vertical ends lies in a finite tilted slab.
The cutoff is read off the finitely many columns of the fundamental box. -/
theorem exists_tiltedConfigs_of_periodic_ends (n Θ₁ Θ₂ : ℕ+) (σ : Cube → Bool)
    (hper : CylPeriodic (physicalPeriods n Θ₁ Θ₂) σ) (hends : HasVerticalEnds σ) :
    ∃ M : ℕ, σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
  classical
  set N : ℤ := ((n : ℕ) : ℤ) with hNdef
  have hN : 0 < N := by rw [hNdef]; exact_mod_cast n.pos
  have hNr : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  set A : ℤ := ((Θ₁ : ℕ) : ℤ) with hA
  set B : ℤ := ((Θ₂ : ℕ) : ℤ) with hB
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  -- tails of each column
  have hLR : ∀ x : Square, ∃ L R : ℤ, (∀ z < L, σ (x.1, x.2, z) = true) ∧
      (∀ z ≥ R, σ (x.1, x.2, z) = false) := by
    intro x
    obtain ⟨⟨L, hL⟩, ⟨R, hR⟩⟩ := hends x
    exact ⟨L, R, hL, hR⟩
  choose L R hL hR using hLR
  let box : Finset Square := (Finset.Ico (0 : ℤ) N) ×ˢ (Finset.Ico (0 : ℤ) N)
  let K : ℤ := ∑ x ∈ box, (|L x| + |R x|)
  have hK0 : 0 ≤ K := Finset.sum_nonneg (fun x _ => by positivity)
  have hLK : ∀ x ∈ box, -K ≤ L x := by
    intro x hx
    have h1 : |L x| + |R x| ≤ K :=
      Finset.single_le_sum (f := fun x => |L x| + |R x|) (fun y _ => by positivity) hx
    have := neg_abs_le (L x)
    have := abs_nonneg (R x)
    linarith
  have hRK : ∀ x ∈ box, R x ≤ K := by
    intro x hx
    have h1 : |L x| + |R x| ≤ K :=
      Finset.single_le_sum (f := fun x => |L x| + |R x|) (fun y _ => by positivity) hx
    have := le_abs_self (R x)
    have := abs_nonneg (L x)
    linarith
  let M : ℤ := K + A + B + 1
  have hM0 : 0 ≤ M := by positivity
  have hMr : ((M.toNat : ℕ) : ℝ) = (M : ℝ) := by
    have : ((M.toNat : ℕ) : ℤ) = M := Int.toNat_of_nonneg hM0
    exact_mod_cast congrArg (fun x : ℤ => (x : ℝ)) this
  have hred : ∀ a b z : ℤ, ∃ r s w : ℤ, ((r, s) : Square) ∈ box ∧ σ (a, b, z) = σ (r, s, w) ∧
      ((z : ℝ) + 1 / 2 < -((M.toNat : ℕ) : ℝ) - (((Θ₁ : ℕ) : ℝ) * ((a : ℝ) + 1 / 2) +
        ((Θ₂ : ℕ) : ℝ) * ((b : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ) → w < -K) ∧
      (((M.toNat : ℕ) : ℝ) - (((Θ₁ : ℕ) : ℝ) * ((a : ℝ) + 1 / 2) +
        ((Θ₂ : ℕ) : ℝ) * ((b : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ) < (z : ℝ) + 1 / 2 → K < w) := by
    intro a b z
    set r : ℤ := a % N with hr
    set p : ℤ := a / N with hp
    set s : ℤ := b % N with hs
    set q : ℤ := b / N with hq
    have hr0 : 0 ≤ r := Int.emod_nonneg _ hN.ne'
    have hrN : r < N := Int.emod_lt_of_pos _ hN
    have hs0 : 0 ≤ s := Int.emod_nonneg _ hN.ne'
    have hsN : s < N := Int.emod_lt_of_pos _ hN
    have ha : a = r + N * p := by rw [hr, hp]; exact (Int.emod_add_mul_ediv a N).symm
    have hb : b = s + N * q := by rw [hs, hq]; exact (Int.emod_add_mul_ediv b N).symm
    have hxbox : ((r, s) : Square) ∈ box := by
      simp only [box, Finset.mem_product, Finset.mem_Ico]
      exact ⟨⟨hr0, hrN⟩, ⟨hs0, hsN⟩⟩
    have hshift : σ (a, b, z) = σ (r, s, z + p * A + q * B) := by
      have h := hper (-p, -q) (a, b, z)
      have e : (a, b, z) + physicalPeriods n Θ₁ Θ₂ (-p, -q) = (r, s, z + p * A + q * B) := by
        ext <;> simp [physicalPeriods, ha, hb, hNdef, hA, hB] <;> ring
      rw [e] at h
      exact h.symm
    have hNr' : ((n : ℕ) : ℝ) = (N : ℝ) := by rw [hNdef]; push_cast; ring
    have hNpos : (0 : ℝ) < N := by rw [← hNr']; exact hNr
    have key : ((Θ₁ : ℕ) : ℝ) * ((a : ℝ) + 1 / 2) + ((Θ₂ : ℕ) : ℝ) * ((b : ℝ) + 1 / 2) =
        (((Θ₁ : ℕ) : ℝ) * ((r : ℝ) + 1 / 2) + ((Θ₂ : ℕ) : ℝ) * ((s : ℝ) + 1 / 2)) +
          (N : ℝ) * ((p : ℝ) * ((Θ₁ : ℕ) : ℝ) + (q : ℝ) * ((Θ₂ : ℕ) : ℝ)) := by
      have ha' : (a : ℝ) = r + N * p := by exact_mod_cast ha
      have hb' : (b : ℝ) = s + N * q := by exact_mod_cast hb
      rw [ha', hb']; ring
    have hdiv : (((Θ₁ : ℕ) : ℝ) * ((a : ℝ) + 1 / 2) + ((Θ₂ : ℕ) : ℝ) * ((b : ℝ) + 1 / 2)) /
        ((n : ℕ) : ℝ) =
        (((Θ₁ : ℕ) : ℝ) * ((r : ℝ) + 1 / 2) + ((Θ₂ : ℕ) : ℝ) * ((s : ℝ) + 1 / 2)) / (N : ℝ) +
          ((p : ℝ) * ((Θ₁ : ℕ) : ℝ) + (q : ℝ) * ((Θ₂ : ℕ) : ℝ)) := by
      rw [key, hNr']
      field_simp
    have hTN0 : 0 ≤ (((Θ₁ : ℕ) : ℝ) * ((r : ℝ) + 1 / 2) +
        ((Θ₂ : ℕ) : ℝ) * ((s : ℝ) + 1 / 2)) / (N : ℝ) := by
      have : (0 : ℝ) ≤ r := by exact_mod_cast hr0
      have : (0 : ℝ) ≤ s := by exact_mod_cast hs0
      positivity
    have hTNle : (((Θ₁ : ℕ) : ℝ) * ((r : ℝ) + 1 / 2) +
        ((Θ₂ : ℕ) : ℝ) * ((s : ℝ) + 1 / 2)) / (N : ℝ) ≤ (A : ℝ) + (B : ℝ) := by
      rw [div_le_iff₀ hNpos]
      have hr' : (r : ℝ) + 1 / 2 ≤ N := by
        have : (r : ℝ) + 1 ≤ N := by exact_mod_cast hrN
        linarith
      have hs' : (s : ℝ) + 1 / 2 ≤ N := by
        have : (s : ℝ) + 1 ≤ N := by exact_mod_cast hsN
        linarith
      have hA' : ((Θ₁ : ℕ) : ℝ) = A := by rw [hA]; push_cast; ring
      have hB' : ((Θ₂ : ℕ) : ℝ) = B := by rw [hB]; push_cast; ring
      rw [hA', hB']
      have hA0' : (0 : ℝ) ≤ A := by exact_mod_cast hA0
      have hB0' : (0 : ℝ) ≤ B := by exact_mod_cast hB0
      nlinarith [mul_le_mul_of_nonneg_left hr' hA0', mul_le_mul_of_nonneg_left hs' hB0']
    have hA' : ((Θ₁ : ℕ) : ℝ) = (A : ℝ) := by simp [hA]
    have hB' : ((Θ₂ : ℕ) : ℝ) = (B : ℝ) := by simp [hB]
    have hMd : (M : ℝ) = K + A + B + 1 := by simp [M]
    simp only [hA', hB'] at hdiv hTN0 hTNle
    refine ⟨r, s, z + p * A + q * B, hxbox, hshift, ?_, ?_⟩
    · intro hlt
      rw [hA', hB', hdiv, hMr] at hlt
      have hlt' : ((z + p * A + q * B : ℤ) : ℝ) < ((-K - A - B - 1 : ℤ) : ℝ) := by
        push_cast
        linarith
      have := Int.cast_lt.mp hlt'
      omega
    · intro hgt
      rw [hA', hB', hdiv, hMr] at hgt
      have h2 : (K : ℝ) < ((z + p * A + q * B : ℤ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast h2
  refine ⟨M.toNat, ?_, ?_, ?_⟩
  · intro c
    obtain ⟨a, b, z⟩ := c
    constructor
    · have h := hper (1, 0) (a, b, z)
      have e : (a, b, z) + physicalPeriods n Θ₁ Θ₂ (1, 0) =
          (a + ((n : ℕ) : ℤ), b, z - ((Θ₁ : ℕ) : ℤ)) := by
        ext <;> simp [physicalPeriods, sub_eq_add_neg]
      rw [e] at h
      exact h
    · have h := hper (0, 1) (a, b, z)
      have e : (a, b, z) + physicalPeriods n Θ₁ Θ₂ (0, 1) =
          (a, b + ((n : ℕ) : ℤ), z - ((Θ₂ : ℕ) : ℤ)) := by
        ext <;> simp [physicalPeriods, sub_eq_add_neg]
      rw [e] at h
      exact h
  · intro c hc
    obtain ⟨a, b, z⟩ := c
    obtain ⟨r, s, w, hbox', hσ, hb, -⟩ := hred a b z
    have hw := hb hc
    rw [hσ]
    exact hL (r, s) w (by have := hLK (r, s) hbox'; omega)
  · intro c hc
    obtain ⟨a, b, z⟩ := c
    obtain ⟨r, s, w, hbox', hσ, -, ht⟩ := hred a b z
    have hw := ht hc
    rw [hσ]
    exact hR (r, s) w (by have := hRK (r, s) hbox'; omega)

/-- A surface of the physical cylinder with prescribed ends is the same as a configuration in
some finite tilted slab. -/
theorem cylSurface_physical_iff (n Θ₁ Θ₂ : ℕ+) (σ : Cube → Bool) :
    CylSurface (physicalPeriods n Θ₁ Θ₂) σ ↔
      ∃ M : ℕ, σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
  constructor
  · rintro ⟨hper, hends⟩
    exact exists_tiltedConfigs_of_periodic_ends n Θ₁ Θ₂ σ hper hends
  · rintro ⟨M, hM⟩
    refine ⟨fun t c => tiltedConfigs_periodic_physicalPeriod hM t c, ?_⟩
    intro x
    exact hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M σ hM 2 (x.1, x.2, 0)

/-- An interface of the physical cylinder is the same as an admissible bubble-free
configuration of the source (`IsBubbleFree` with some slab cutoff). -/
theorem cylInterface_physical_iff (n Θ₁ Θ₂ : ℕ+) (σ : Cube → Bool) :
    CylInterface (physicalPeriods n Θ₁ Θ₂) σ ↔
      ∃ M : ℕ, σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧
        TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M σ := by
  constructor
  · rintro ⟨hper, hnb⟩
    obtain ⟨M, hM⟩ := exists_tiltedConfigs_of_periodic_ends n Θ₁ Θ₂ σ hper hnb.1
    exact ⟨M, hM, interfacePlaneNoBubble_to_isBubbleFree hM hnb⟩
  · rintro ⟨M, hM, hB⟩
    exact ⟨fun t c => tiltedConfigs_periodic_physicalPeriod hM t c,
      interfaceBubbleFree_planeNoBubble M σ hM hB⟩

/-- At the physical period map, the orbit count of disagreeing bonds is the source's Ising energy
(`def:3dIsing`: bonds counted through the representative with `0 ≤ c₁, c₂ < n`). -/
theorem cylEnergy_physical_eq (n Θ₁ Θ₂ : ℕ+) (σ : Cube → Bool)
    (hper : CylPeriodic (physicalPeriods n Θ₁ Θ₂) σ) :
    cylEnergy (physicalPeriods n Θ₁ Θ₂) σ = TiltedIsing.isingEnergy n σ := by
  classical
  set N : ℤ := ((n : ℕ) : ℤ) with hNdef
  have hN : 0 < N := by rw [hNdef]; exact_mod_cast n.pos
  have hcls : ∀ (c : Cube) (t : HexCoord),
      (QuotientAddGroup.mk (c + physicalPeriods n Θ₁ Θ₂ t) :
        Cube ⧸ (physicalPeriods n Θ₁ Θ₂).range) = QuotientAddGroup.mk c := by
    intro c t
    rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff _).mpr (AddMonoidHom.mem_range.mpr ⟨t, rfl⟩), add_zero]
  let π : Bond → (Cube ⧸ (physicalPeriods n Θ₁ Θ₂).range) × Fin 3 :=
    fun b => (QuotientAddGroup.mk b.1, b.2)
  let D : Set Bond := {b | σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2)}
  let E : Set Bond := {b | 0 ≤ b.1.1 ∧ b.1.1 < N ∧ 0 ≤ b.1.2.1 ∧ b.1.2.1 < N ∧
    σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2)}
  have hE : TiltedIsing.isingEnergy n σ = E.ncard := rfl
  have hD : cylEnergy (physicalPeriods n Θ₁ Θ₂) σ = (π '' D).ncard := rfl
  rw [hE, hD]
  have hsub : π '' E = π '' D := by
    apply Set.Subset.antisymm
    · exact Set.image_mono (fun b hb => hb.2.2.2.2)
    · rintro _ ⟨b, hb, rfl⟩
      obtain ⟨⟨a, c, z⟩, j⟩ := b
      set p : ℤ := a / N with hp
      set q : ℤ := c / N with hq
      have hr0 : 0 ≤ a % N := Int.emod_nonneg _ hN.ne'
      have hrN : a % N < N := Int.emod_lt_of_pos _ hN
      have hs0 : 0 ≤ c % N := Int.emod_nonneg _ hN.ne'
      have hsN : c % N < N := Int.emod_lt_of_pos _ hN
      have hPt : ((a, c, z) : Cube) + physicalPeriods n Θ₁ Θ₂ (-p, -q) =
          (a % N, c % N, z + p * ((Θ₁ : ℕ) : ℤ) + q * ((Θ₂ : ℕ) : ℤ)) := by
        have h1 : a % N = a - N * (a / N) := by
          have := Int.emod_add_mul_ediv a N
          linarith
        have h2 : c % N = c - N * (c / N) := by
          have := Int.emod_add_mul_ediv c N
          linarith
        ext <;> simp [physicalPeriods, ← hNdef, h1, h2, hp, hq] <;> ring
      refine ⟨(((a, c, z) : Cube) + physicalPeriods n Θ₁ Θ₂ (-p, -q), j), ?_, ?_⟩
      · rw [hPt]
        refine ⟨hr0, hrN, hs0, hsN, ?_⟩
        have h1 := hper (-p, -q) (a, c, z)
        have h2 := hper (-p, -q) ((a, c, z) + TiltedIsing.unitVec j)
        have e : ((a, c, z) + TiltedIsing.unitVec j) + physicalPeriods n Θ₁ Θ₂ (-p, -q) =
            ((a, c, z) + physicalPeriods n Θ₁ Θ₂ (-p, -q)) + TiltedIsing.unitVec j := by
          abel
        rw [e] at h2
        rw [← hPt]
        rw [h1, h2]
        exact hb
      · exact Prod.ext (hcls _ _) rfl
  have hinj : Set.InjOn π E := by
    rintro ⟨b, i⟩ hb ⟨b', i'⟩ hb' hπ
    have hi : i = i' := congrArg Prod.snd hπ
    have hq : (QuotientAddGroup.mk b : Cube ⧸ (physicalPeriods n Θ₁ Θ₂).range) =
        QuotientAddGroup.mk b' := congrArg Prod.fst hπ
    obtain ⟨t, ht⟩ := (QuotientAddGroup.eq.mp hq)
    -- `ht : P t = -b + b'`
    obtain ⟨a, c, z⟩ := b
    obtain ⟨a', c', z'⟩ := b'
    have h1 := congrArg (fun v : Cube => v.1) ht
    have h2 := congrArg (fun v : Cube => v.2.1) ht
    simp [physicalPeriods] at h1 h2
    have hb1 := hb; have hb1' := hb'
    simp only [E, Set.mem_setOf_eq] at hb1 hb1'
    have ht1 : t.1 = 0 := by
      have : t.1 * N = a' - a := by rw [hNdef]; linarith
      have hlt : t.1 * N < N := by nlinarith [hb1.1, hb1.2.1, hb1'.1, hb1'.2.1]
      have hgt : -N < t.1 * N := by nlinarith [hb1.1, hb1.2.1, hb1'.1, hb1'.2.1]
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
    have ht2 : t.2 = 0 := by
      have : t.2 * N = c' - c := by rw [hNdef]; linarith
      have hlt : t.2 * N < N := by nlinarith [hb1.2.2.1, hb1.2.2.2.1, hb1'.2.2.1, hb1'.2.2.2.1]
      have hgt : -N < t.2 * N := by nlinarith [hb1.2.2.1, hb1.2.2.2.1, hb1'.2.2.1, hb1'.2.2.2.1]
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
    have htz : t = 0 := Prod.ext ht1 ht2
    rw [htz, map_zero] at ht
    have : (a, c, z) = (a', c', z') := neg_add_eq_zero.mp ht.symm
    rw [this, hi]
  rw [← hsub]
  exact hinj.ncard_image

end
end TiltedIsing.Impl.Interface
end
