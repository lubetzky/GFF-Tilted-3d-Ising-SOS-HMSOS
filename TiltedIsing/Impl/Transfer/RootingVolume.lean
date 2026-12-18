-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPeriods
public import TiltedIsing.Impl.Tetris.SortingPeriodic
import TiltedIsing.Impl.Lozenge.TorusLattice

/-!
# Volume charge under physical rooting

The definitions and argument formalize the volume-preservation step in
the proof of Proposition 6.10 [`prop:history-rooting`], §6.2.3 [`sec:hmsos-rooting`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Tetris

/-- The fundamental square `Q_n` in the source volume, with integer coordinates
(§6.2.3 [`sec:hmsos-rooting`]). -/
def rootingBase (n : ℕ+) : Finset (ℤ × ℤ) :=
  (Finset.univ : Finset (Fin n × Fin n)).image
    (fun p => (((p.1 : ℕ) : ℤ), ((p.2 : ℕ) : ℤ)))

/-- The source volume charge `V(H)=∑_{z∈Q_n} H(z)`
(§6.2.3 [`sec:hmsos-rooting`]). -/
def rootingVolume (n : ℕ+) (H : ℤ × ℤ → ℤ) : ℤ :=
  ∑ x : Fin (n : ℕ), ∑ y : Fin (n : ℕ),
    H (((x.val : ℕ) : ℤ), ((y.val : ℕ) : ℤ))

/-- The occupied-cube realization of a physical HMSOS height after the first
sorting step `T_1` (§6.2.3 [`sec:hmsos-rooting`]). -/
noncomputable def rootingT1Config (H : ℤ × ℤ → ℤ) : ℤ × ℤ × ℤ → Bool :=
  tetris 0 (occupiedCubeConfiguration H)

/-- The vertical height of the first Tetris image, whenever its fibers have
the prescribed ends (§6.2.3 [`sec:hmsos-rooting`]). -/
noncomputable def rootingT1Height (H : ℤ × ℤ → ℤ) : ℤ × ℤ → ℤ :=
  fun x => TiltedIsing.columnHeight (rootingT1Config H) x

private theorem physicalHeight_shift₁ (n Θ₁ Θ₂ : ℕ+) (H : ℤ × ℤ → ℤ)
    (hH : H ∈ physicalHmsosHeights n Θ₁ Θ₂) (x : ℤ × ℤ) (k : ℤ) :
    H (x.1 + k * (n : ℕ), x.2) = H x - k * (Θ₁ : ℕ) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
      have hp := (hH (x.1 + k * (n : ℕ), x.2)).1
      have heq : x.1 + (k + 1) * (n : ℕ) = x.1 + k * (n : ℕ) + (n : ℕ) := by ring
      rw [heq, hp, ih]
      ring
  | pred k ih =>
      have hp := (hH (x.1 - (k + 1) * (n : ℕ), x.2)).1
      have heq : x.1 - (k + 1) * (n : ℕ) + (n : ℕ) =
          x.1 - k * (n : ℕ) := by ring
      rw [heq] at hp
      have ih' : H (x.1 - k * (n : ℕ), x.2) = H x + k * (Θ₁ : ℕ) := by
        convert ih using 1 <;> push_cast <;> ring
      rw [ih'] at hp
      have hv : H (x.1 - (k + 1) * (n : ℕ), x.2) =
          H x + (k + 1) * (Θ₁ : ℕ) := by nlinarith [hp]
      have harg : x.1 + (-↑k - 1) * (n : ℕ) =
          x.1 - (k + 1) * (n : ℕ) := by push_cast; ring_nf
      rw [harg]
      convert hv using 1 <;> push_cast <;> ring_nf

private theorem physicalHeight_shift₂ (n Θ₁ Θ₂ : ℕ+) (H : ℤ × ℤ → ℤ)
    (hH : H ∈ physicalHmsosHeights n Θ₁ Θ₂) (x : ℤ × ℤ) (k : ℤ) :
    H (x.1, x.2 + k * (n : ℕ)) = H x - k * (Θ₂ : ℕ) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
      have hp := (hH (x.1, x.2 + k * (n : ℕ))).2.1
      have heq : x.2 + (k + 1) * (n : ℕ) = x.2 + k * (n : ℕ) + (n : ℕ) := by ring
      rw [heq, hp, ih]
      ring
  | pred k ih =>
      have hp := (hH (x.1, x.2 - (k + 1) * (n : ℕ))).2.1
      have heq : x.2 - (k + 1) * (n : ℕ) + (n : ℕ) =
          x.2 - k * (n : ℕ) := by ring
      rw [heq] at hp
      have ih' : H (x.1, x.2 - k * (n : ℕ)) = H x + k * (Θ₂ : ℕ) := by
        convert ih using 1 <;> push_cast <;> ring
      rw [ih'] at hp
      have hv : H (x.1, x.2 - (k + 1) * (n : ℕ)) =
          H x + (k + 1) * (Θ₂ : ℕ) := by nlinarith [hp]
      have harg : x.2 + (-↑k - 1) * (n : ℕ) =
          x.2 - (k + 1) * (n : ℕ) := by push_cast; ring_nf
      rw [harg]
      convert hv using 1 <;> push_cast <;> ring_nf

/-- A periodic physical height has occupied tails in every first-coordinate
fiber. The finite residue classes modulo `n` bound the height uniformly, and
the positive winding `Θ₁` sends the height to opposite infinities at the two
ends of the fiber. -/
private theorem physicalConfig_hasFiberEnds₀ (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosHeights n Θ₁ Θ₂) :
    HasFiberEnds 0 (occupiedCubeConfiguration H) := by
  classical
  intro c
  let y := c.2.1
  let z := c.2.2
  let N : ℤ := (n : ℕ)
  let A : ℤ := (Θ₁ : ℕ)
  let S : Set ℤ := Set.range (fun r : Fin (n : ℕ) =>
    |H (((r : ℕ) : ℤ), y)|)
  have hS : S.Finite := Set.finite_range _
  obtain ⟨B, hB⟩ := hS.bddAbove
  have hN : 0 < N := by dsimp [N]; exact_mod_cast n.pos
  have hA : 0 < A := by dsimp [A]; exact_mod_cast Θ₁.pos
  let K : ℤ := B + |z| + 1
  have hK : 0 < K := by
    dsimp [K]
    have hBnon : 0 ≤ B := by
      obtain ⟨r, hr⟩ : ∃ r : Fin (n : ℕ), True := ⟨⟨0, by exact_mod_cast n.pos⟩, trivial⟩
      have : |H (((r : ℕ) : ℤ), y)| ≤ B := hB ⟨r, rfl⟩
      exact le_trans (abs_nonneg _) this
    have hzAbs : 0 ≤ |z| := abs_nonneg _
    omega
  have hBound (r : Fin (n : ℕ)) : |H (((r : ℕ) : ℤ), y)| ≤ B :=
    hB ⟨r, rfl⟩
  refine ⟨⟨-(K + 1) * N, ?_⟩, ⟨(K + 1) * N, ?_⟩⟩
  · intro x hx
    let q : ℤ := x / N
    let r : ℤ := x % N
    have hr0 : 0 ≤ r := Int.emod_nonneg _ hN.ne'
    have hrN : r < N := Int.emod_lt_of_pos _ hN
    have hxrep : r + q * N = x := by
      simpa [q, r, N, mul_comm] using Int.emod_add_mul_ediv x ((n : ℕ) : ℤ)
    have hq : q < -K := by
      by_contra hnot
      have hq' : -K ≤ q := le_of_not_gt hnot
      have hmul : 0 ≤ (q + K) * N := mul_nonneg (by omega) hN.le
      have hxlow : -K * N ≤ x := by nlinarith
      dsimp [N, K] at hx ⊢
      nlinarith
    let rFin : Fin (n : ℕ) := ⟨r.toNat, by
      have hrNat : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
      have : (r.toNat : ℤ) < (n : ℕ) := by rw [hrNat]; exact hrN
      exact_mod_cast this⟩
    have hres : H (r, y) = H (((rFin.val : ℕ) : ℤ), y) := by
      rw [← Int.toNat_of_nonneg hr0]
    have hshift := physicalHeight_shift₁ n Θ₁ Θ₂ H hH (r, y) q
    have hval : H (x, y) = H (r, y) - q * A := by
      rw [← hxrep]
      simpa [A, N] using hshift
    have htop : H (((rFin.val : ℕ) : ℤ), y) ≤ B :=
      le_trans (le_abs_self _) (hBound rFin)
    have hcalc : z < H (x, y) := by
      rw [hval, hres]
      have hlow : -B ≤ H (((rFin.val : ℕ) : ℤ), y) := (abs_le.mp (hBound rFin)).1
      dsimp [K, A] at hq ⊢
      have hΘ : (1 : ℤ) ≤ ((Θ₁ : ℕ) : ℤ) := by exact_mod_cast Θ₁.pos
      have hq0 : 0 ≤ -q := by omega
      have hΘ0 : 0 ≤ ((Θ₁ : ℕ) : ℤ) - 1 := by omega
      have hfactor : -q ≤ -q * ((Θ₁ : ℕ) : ℤ) :=
        by nlinarith [mul_nonneg hq0 hΘ0]
      nlinarith [le_abs_self z]
    simpa [y, z, fiber, setCubeCoord, occupiedCubeConfiguration] using hcalc
  · intro x hx
    let q : ℤ := x / N
    let r : ℤ := x % N
    have hr0 : 0 ≤ r := Int.emod_nonneg _ hN.ne'
    have hrN : r < N := Int.emod_lt_of_pos _ hN
    have hxrep : r + q * N = x := by
      simpa [q, r, N, mul_comm] using Int.emod_add_mul_ediv x ((n : ℕ) : ℤ)
    have hq : K < q := by
      by_contra hnot
      have hq' : q ≤ K := le_of_not_gt hnot
      have hmul : 0 ≤ (K - q) * N := mul_nonneg (by omega) hN.le
      have hxhigh : x < (K + 1) * N := by nlinarith
      dsimp [N, K] at hx ⊢
      nlinarith
    let rFin : Fin (n : ℕ) := ⟨r.toNat, by
      have hrNat : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
      have : (r.toNat : ℤ) < (n : ℕ) := by rw [hrNat]; exact hrN
      exact_mod_cast this⟩
    have hres : H (r, y) = H (((rFin.val : ℕ) : ℤ), y) := by
      rw [← Int.toNat_of_nonneg hr0]
    have hshift := physicalHeight_shift₁ n Θ₁ Θ₂ H hH (r, y) q
    have hval : H (x, y) = H (r, y) - q * A := by
      rw [← hxrep]
      simpa [A, N] using hshift
    have hbot : -B ≤ H (((rFin.val : ℕ) : ℤ), y) := (abs_le.mp (hBound rFin)).1
    have hcalc : H (x, y) ≤ z := by
      rw [hval, hres]
      have htop : H (((rFin.val : ℕ) : ℤ), y) ≤ B := by
        exact (abs_le.mp (hBound rFin)).2
      dsimp [K, A] at hq ⊢
      have hΘ : (1 : ℤ) ≤ ((Θ₁ : ℕ) : ℤ) := by exact_mod_cast Θ₁.pos
      have hq0 : 0 ≤ q := by omega
      have hΘ0 : 0 ≤ ((Θ₁ : ℕ) : ℤ) - 1 := by omega
      have hfactor : q ≤ q * ((Θ₁ : ℕ) : ℤ) :=
        by nlinarith [mul_nonneg hq0 hΘ0]
      nlinarith [neg_le_abs z]
    have hcalc' : H (x, c.2.1) ≤ c.2.2 := by simpa [y, z] using hcalc
    have hfalse : ¬ c.2.2 < H (x, c.2.1) := not_lt.mpr hcalc'
    simpa [y, z, fiber, setCubeCoord, occupiedCubeConfiguration] using hfalse

private theorem rooting_charge_from_lower_cut (ω : ℤ → Bool) (hω : HasEnds ω)
    (L : ℤ) (hL₀ : L ≤ 0) (hL : ∀ z < L, ω z = true) :
    charge ω = ({z : ℤ | L ≤ z ∧ ω z = true}.ncard : ℤ) + L := by
  classical
  let p : Set ℤ := {z | 0 ≤ z ∧ ω z = true}
  let q : Set ℤ := {z | L ≤ z ∧ z < 0 ∧ ω z = true}
  let r : Set ℤ := {z | z < 0 ∧ ω z = false}
  obtain ⟨R, hR⟩ := hω.2
  have hp : p.Finite := (Set.finite_Ico 0 R).subset (by
    intro z hz
    exact ⟨hz.1, by
      by_contra hn
      have hf := hR z (by omega)
      simp_all [p]⟩)
  have hq : q.Finite := (Set.finite_Ico L 0).subset (by
    intro z hz
    exact ⟨hz.1, hz.2.1⟩)
  have hr : r.Finite := (Set.finite_Ico L 0).subset (by
    intro z hz
    exact ⟨by
      by_contra hn
      have ht := hL z (by omega)
      simp_all [r], hz.1⟩)
  have hu : {z : ℤ | L ≤ z ∧ ω z = true} = p ∪ q := by
    ext z
    simp only [p, q, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hz, hw⟩
      by_cases hz₀ : 0 ≤ z
      · exact Or.inl ⟨hz₀, hw⟩
      · exact Or.inr ⟨hz, by omega, hw⟩
    · rintro (⟨hz, hw⟩ | ⟨hz, _, hw⟩)
      · exact ⟨le_trans hL₀ hz, hw⟩
      · exact ⟨hz, hw⟩
  have hi : Set.Ico L 0 = q ∪ r := by
    ext z
    simp only [q, r, Set.mem_union, Set.mem_Ico, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hzL, hz₀⟩
      cases hw : ω z
      · exact Or.inr ⟨hz₀, rfl⟩
      · exact Or.inl ⟨hzL, hz₀, rfl⟩
    · rintro (⟨hzL, hz₀, _⟩ | ⟨hz₀, hw⟩)
      · exact ⟨hzL, hz₀⟩
      · refine ⟨?_, hz₀⟩
        by_contra hn
        have ht := hL z (by omega)
        rw [hw] at ht
        contradiction
  have hd₁ : Disjoint p q := Set.disjoint_left.mpr (by
    intro z hz hz'
    exact (not_lt_of_ge hz.1) hz'.2.1)
  have hd₂ : Disjoint q r := Set.disjoint_left.mpr (by
    intro z hz hz'
    simp_all [q, r])
  have he₁ := Set.ncard_union_eq hd₁ hp hq
  have he₂ := Set.ncard_union_eq hd₂ hq hr
  rw [← hi, Set.ncard_Ico, Int.card_Ico] at he₂
  unfold charge
  rw [hu, he₁]
  change (p.ncard : ℤ) - r.ncard = ((p.ncard + q.ncard : ℕ) : ℤ) + L
  have he₂' := congrArg (fun k : ℕ => (k : ℤ)) he₂
  push_cast at he₂' ⊢
  omega

private def rootingBoolInt (b : Bool) : ℤ := if b then 1 else 0

private def rootingFiberDisagreement (ω η : ℤ → Bool) : Set ℤ :=
  {z | ω z ≠ η z}

private theorem rootingFiberDisagreement_finite (ω η : ℤ → Bool)
    (hω : HasEnds ω) (hη : HasEnds η) : (rootingFiberDisagreement ω η).Finite := by
  obtain ⟨⟨Lω, hLω⟩, ⟨Rω, hRω⟩⟩ := hω
  obtain ⟨⟨Lη, hLη⟩, ⟨Rη, hRη⟩⟩ := hη
  apply (Set.finite_Ico (min Lω Lη) (max Rω Rη)).subset
  intro z hz
  have hzlo : min Lω Lη ≤ z := by
    by_contra hn
    have hωz := hLω z (by omega)
    have hηz := hLη z (by omega)
    exact hz (hωz.trans hηz.symm)
  have hzhi : z < max Rω Rη := by
    by_contra hn
    have hωz := hRω z (by omega)
    have hηz := hRη z (by omega)
    exact hz (hωz.trans hηz.symm)
  exact ⟨hzlo, hzhi⟩

private noncomputable def rootingFiberDisagreementSum (ω η : ℤ → Bool)
    (hω : HasEnds ω) (hη : HasEnds η) : ℤ := by
  classical
  let hfin := rootingFiberDisagreement_finite ω η hω hη
  exact Finset.sum hfin.toFinset
    (fun z => rootingBoolInt (ω z) - rootingBoolInt (η z))

private noncomputable def rootingFiberDisagreementSubsum (ω η : ℤ → Bool)
    (hω : HasEnds ω) (hη : HasEnds η) : ℤ := by
  classical
  let hfin := rootingFiberDisagreement_finite ω η hω hη
  letI : Fintype {z : ℤ // z ∈ rootingFiberDisagreement ω η} := hfin.fintype
  exact Finset.univ.sum
    (fun a : {z : ℤ // z ∈ rootingFiberDisagreement ω η} =>
      rootingBoolInt (ω a.1) - rootingBoolInt (η a.1))

private theorem rootingFiberDisagreementSubsum_eq_sum (ω η : ℤ → Bool)
    (hω : HasEnds ω) (hη : HasEnds η) :
    rootingFiberDisagreementSubsum ω η hω hη =
      rootingFiberDisagreementSum ω η hω hη := by
  classical
  let hfin := rootingFiberDisagreement_finite ω η hω hη
  letI : Fintype {z : ℤ // z ∈ rootingFiberDisagreement ω η} := hfin.fintype
  let e := hfin.subtypeEquivToFinset
  calc
    rootingFiberDisagreementSubsum ω η hω hη =
        Finset.univ.sum
          (fun a : {z : ℤ // z ∈ hfin.toFinset} =>
            rootingBoolInt (ω a.1) - rootingBoolInt (η a.1)) := by
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = Finset.sum hfin.toFinset
        (fun z => rootingBoolInt (ω z) - rootingBoolInt (η z)) := by
      exact Finset.sum_attach hfin.toFinset
        (fun z => rootingBoolInt (ω z) - rootingBoolInt (η z))
    _ = rootingFiberDisagreementSum ω η hω hη := by
      simp [rootingFiberDisagreementSum, Finset.sum_sub_distrib]

private theorem rootingFiberDisagreementSum_eq_charge_sub (ω η : ℤ → Bool)
    (hω : HasEnds ω) (hη : HasEnds η) :
    rootingFiberDisagreementSum ω η hω hη = charge ω - charge η := by
  classical
  obtain ⟨⟨Lω, hLω⟩, ⟨Rω, hRω⟩⟩ := hω
  obtain ⟨⟨Lη, hLη⟩, ⟨Rη, hRη⟩⟩ := hη
  let L := min 0 (min Lω Lη)
  let R := max Rω Rη
  have hL₀ : L ≤ 0 := by dsimp [L]; exact min_le_left _ _
  have hLLω : L ≤ Lω := by
    dsimp [L]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hLLη : L ≤ Lη := by
    dsimp [L]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hRRω : Rω ≤ R := by dsimp [R]; exact le_max_left _ _
  have hRRη : Rη ≤ R := by dsimp [R]; exact le_max_right _ _
  have hLω' (z : ℤ) (hz : z < L) : ω z = true := hLω z (lt_of_lt_of_le hz hLLω)
  have hLη' (z : ℤ) (hz : z < L) : η z = true := hLη z (lt_of_lt_of_le hz hLLη)
  have hRω' (z : ℤ) (hz : z ≥ R) : ω z = false := hRω z (le_trans hRRω hz)
  have hRη' (z : ℤ) (hz : z ≥ R) : η z = false := hRη z (le_trans hRRη hz)
  let I := Finset.Ico L R
  have hsetω : {z : ℤ | L ≤ z ∧ ω z = true} =
      (I.filter (fun z => ω z = true) : Finset ℤ) := by
    ext z
    change (L ≤ z ∧ ω z = true) ↔ z ∈ I.filter (fun z => ω z = true)
    rw [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨hzL, hw⟩
      have hzR : z < R := by
        by_contra hn
        have hf := hRω' z (by omega)
        simp [hf] at hw
      exact ⟨⟨hzL, hzR⟩, hw⟩
    · rintro ⟨⟨hzL, _⟩, hw⟩
      exact ⟨hzL, hw⟩
  have hsetη : {z : ℤ | L ≤ z ∧ η z = true} =
      (I.filter (fun z => η z = true) : Finset ℤ) := by
    ext z
    change (L ≤ z ∧ η z = true) ↔ z ∈ I.filter (fun z => η z = true)
    rw [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨hzL, hw⟩
      have hzR : z < R := by
        by_contra hn
        have hf := hRη' z (by omega)
        simp [hf] at hw
      exact ⟨⟨hzL, hzR⟩, hw⟩
    · rintro ⟨⟨hzL, _⟩, hw⟩
      exact ⟨hzL, hw⟩
  have hsumω :
      (({z : ℤ | L ≤ z ∧ ω z = true}.ncard : ℕ) : ℤ) =
        ∑ z ∈ I, rootingBoolInt (ω z) := by
    rw [hsetω, Set.ncard_coe_finset]
    calc
      ((I.filter (fun z => ω z = true)).card : ℤ) =
          ∑ z ∈ I.filter (fun z => ω z = true), (1 : ℤ) := by simp
      _ = ∑ z ∈ I, (if ω z = true then (1 : ℤ) else 0) := by
        rw [Finset.sum_filter]
      _ = ∑ z ∈ I, rootingBoolInt (ω z) := by
        simp [rootingBoolInt]
  have hsumη :
      (({z : ℤ | L ≤ z ∧ η z = true}.ncard : ℕ) : ℤ) =
        ∑ z ∈ I, rootingBoolInt (η z) := by
    rw [hsetη, Set.ncard_coe_finset]
    calc
      ((I.filter (fun z => η z = true)).card : ℤ) =
          ∑ z ∈ I.filter (fun z => η z = true), (1 : ℤ) := by simp
      _ = ∑ z ∈ I, (if η z = true then (1 : ℤ) else 0) := by
        rw [Finset.sum_filter]
      _ = ∑ z ∈ I, rootingBoolInt (η z) := by
        simp [rootingBoolInt]
  have hω' : HasEnds ω := ⟨⟨Lω, hLω⟩, ⟨Rω, hRω⟩⟩
  have hη' : HasEnds η := ⟨⟨Lη, hLη⟩, ⟨Rη, hRη⟩⟩
  let hDiff := rootingFiberDisagreement_finite ω η hω' hη'
  have hchargeω := rooting_charge_from_lower_cut ω hω' L hL₀ hLω'
  have hchargeη := rooting_charge_from_lower_cut η hη' L hL₀ hLη'
  have hsum :
      ∑ z ∈ I, (rootingBoolInt (ω z) - rootingBoolInt (η z)) =
        (∑ z ∈ I, rootingBoolInt (ω z)) - (∑ z ∈ I, rootingBoolInt (η z)) := by
    rw [Finset.sum_sub_distrib]
  have hcancel :
      ((∑ z ∈ I, rootingBoolInt (ω z)) + L) -
        ((∑ z ∈ I, rootingBoolInt (η z)) + L) =
      (∑ z ∈ I, rootingBoolInt (ω z)) - (∑ z ∈ I, rootingBoolInt (η z)) := by
    ring
  change Finset.sum hDiff.toFinset
      (fun z => rootingBoolInt (ω z) - rootingBoolInt (η z)) = charge ω - charge η
  rw [hchargeω, hchargeη, hsumω, hsumη]
  rw [hcancel]
  rw [← hsum]
  have hsupport : rootingFiberDisagreement ω η ⊆ I := by
    intro z hz
    have hzL : L ≤ z := by
      by_contra hn
      have ht := hLω' z (by omega)
      have ht' := hLη' z (by omega)
      exact hz (ht.trans ht'.symm)
    have hzR : z < R := by
      by_contra hn
      have ht := hRω' z (by omega)
      have ht' := hRη' z (by omega)
      exact hz (ht.trans ht'.symm)
    exact Finset.mem_Ico.mpr ⟨hzL, hzR⟩
  have hfilter : hDiff.toFinset = I.filter
      (fun z => ω z ≠ η z) := by
    ext z
    change (z ∈ hDiff.toFinset) ↔ z ∈ I.filter (fun w => ω w ≠ η w)
    rw [Finset.mem_filter]
    constructor
    · intro hz
      have hd : z ∈ rootingFiberDisagreement ω η := hDiff.mem_toFinset.mp hz
      exact ⟨hsupport hd, hd⟩
    · rintro ⟨_, hd⟩
      exact hDiff.mem_toFinset.mpr hd
  have hsumFilter :
      Finset.sum (I.filter (fun w => ω w ≠ η w))
          (fun z => rootingBoolInt (ω z) - rootingBoolInt (η z)) =
        Finset.sum I (fun z => rootingBoolInt (ω z) - rootingBoolInt (η z)) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z hz
    by_cases hd : ω z = η z <;> simp [hd]
  rw [hfilter, hsumFilter]

private def rootingFinInt (N : ℕ+) (p : Fin N × ℤ) : ℤ :=
  ((p.1.val : ℕ) : ℤ) + p.2 * ((N : ℕ) : ℤ)

private def rootingIntFin (N : ℕ+) (x : ℤ) : Fin N × ℤ :=
  (⟨(x % ((N : ℕ) : ℤ)).toNat, by
      have hN : (0 : ℤ) < ((N : ℕ) : ℤ) := by exact_mod_cast N.pos
      have hlt := Int.emod_lt_of_pos x hN
      have hrem := Int.toNat_of_nonneg (Int.emod_nonneg x hN.ne')
      have hlt' : ((x % ((N : ℕ) : ℤ)).toNat : ℤ) < ((N : ℕ) : ℤ) := by
        rw [hrem]
        exact hlt
      exact_mod_cast hlt'⟩, x / ((N : ℕ) : ℤ))

private def rootingFinIntEquiv (N : ℕ+) : Fin N × ℤ ≃ ℤ where
  toFun := rootingFinInt N
  invFun := rootingIntFin N
  left_inv p := by
    rcases p with ⟨⟨r, hr⟩, q⟩
    apply Prod.ext
    · apply Fin.ext
      simp only [rootingFinInt, rootingIntFin]
      have hr0 : (0 : ℤ) ≤ (r : ℕ) := Nat.cast_nonneg _
      have hrN : (r : ℤ) < ((N : ℕ) : ℤ) := by exact_mod_cast hr
      have hrem : ((r : ℤ) + q * ((N : ℕ) : ℤ)) % ((N : ℕ) : ℤ) = r := by
        rw [show q * ((N : ℕ) : ℤ) = ((N : ℕ) : ℤ) * q by ring,
          Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr0 hrN]
      rw [hrem]
      simp
    · simp only [rootingFinInt, rootingIntFin]
      have hrN : ((r : ℕ) : ℤ) < ((N : ℕ) : ℤ) := by exact_mod_cast hr
      have hN0 : ((N : ℕ) : ℤ) ≠ 0 := by exact_mod_cast N.ne_zero
      rw [show q * ((N : ℕ) : ℤ) = ((N : ℕ) : ℤ) * q by ring]
      rw [Int.add_mul_ediv_left]
      · simp [Int.ediv_eq_zero_of_lt (by exact_mod_cast Nat.zero_le r) hrN]
      · exact hN0
  right_inv x := by
    change rootingFinInt N (rootingIntFin N x) = x
    simp only [rootingFinInt, rootingIntFin]
    have hN : (0 : ℤ) < ((N : ℕ) : ℤ) := by exact_mod_cast N.pos
    have hrem := Int.emod_nonneg x hN.ne'
    rw [show (((x % ((N : ℕ) : ℤ)).toNat : ℕ) : ℤ) =
        x % ((N : ℕ) : ℤ) by exact Int.toNat_of_nonneg hrem]
    simpa [mul_comm] using Int.emod_add_mul_ediv x ((N : ℕ) : ℤ)

private def rootingIntFinEquiv (N : ℕ+) : ℤ ≃ ℤ × Fin N :=
  (rootingFinIntEquiv N).symm.trans (Equiv.prodComm (Fin N) ℤ)

private theorem rootingIntFinEquiv_finInt (N : ℕ+) (p : Fin N × ℤ) :
    rootingIntFinEquiv N (rootingFinIntEquiv N p) = (p.2, p.1) := by
  change Equiv.prodComm (Fin N) ℤ
    ((rootingFinIntEquiv N).symm (rootingFinIntEquiv N p)) = (p.2, p.1)
  rw [(rootingFinIntEquiv N).symm_apply_apply p]
  rfl

private theorem rootingFinIntEquiv_intFin (N : ℕ+) (x : ℤ) :
    rootingFinIntEquiv N ((rootingIntFinEquiv N x).2, (rootingIntFinEquiv N x).1) = x := by
  simpa [rootingIntFinEquiv, Equiv.trans_apply] using
    (rootingFinIntEquiv N).symm_apply_apply x

private def rootingRebaseIndex (n Θ₁ : ℕ+)
    (v : Fin n × Fin n × ℤ) : ℤ × Fin n × Fin Θ₁ :=
  (rootingFinIntEquiv n (v.1, (rootingIntFinEquiv Θ₁ v.2.2).1),
    (v.2.1, (rootingIntFinEquiv Θ₁ v.2.2).2))

private def rootingUnbaseIndex (n Θ₁ : ℕ+)
    (s : ℤ × Fin n × Fin Θ₁) : Fin n × Fin n × ℤ :=
  ((rootingIntFinEquiv n s.1).2,
    (s.2.1, (rootingIntFinEquiv Θ₁).symm
      ((rootingIntFinEquiv n s.1).1, s.2.2)))

private def rootingRebaseIndexEquiv (n Θ₁ : ℕ+) :
    (Fin n × Fin n × ℤ) ≃ (ℤ × Fin n × Fin Θ₁) where
  toFun := rootingRebaseIndex n Θ₁
  invFun := rootingUnbaseIndex n Θ₁
  left_inv v := by
    rcases v with ⟨x, y, z⟩
    change rootingUnbaseIndex n Θ₁ (rootingRebaseIndex n Θ₁ (x, y, z)) = (x, y, z)
    dsimp [rootingUnbaseIndex, rootingRebaseIndex]
    apply Prod.ext
    · exact congrArg Prod.snd
        (rootingIntFinEquiv_finInt n (x, (rootingIntFinEquiv Θ₁ z).1))
    · apply Prod.ext
      · rfl
      · have hpair := rootingIntFinEquiv_finInt n (x, (rootingIntFinEquiv Θ₁ z).1)
        rw [hpair]
        exact (rootingIntFinEquiv Θ₁).symm_apply_apply z
  right_inv s := by
    rcases s with ⟨x, y, z⟩
    change rootingRebaseIndex n Θ₁ (rootingUnbaseIndex n Θ₁ (x, y, z)) = (x, y, z)
    dsimp [rootingUnbaseIndex, rootingRebaseIndex]
    have hpair := (rootingIntFinEquiv Θ₁).apply_symm_apply
      ((rootingIntFinEquiv n x).1, z)
    apply Prod.ext
    · rw [hpair]
      exact rootingFinIntEquiv_intFin n x
    · apply Prod.ext
      · rfl
      · rw [hpair]

private abbrev RootingVerticalIndex (n : ℕ+) := Fin (n : ℕ) × Fin (n : ℕ) × ℤ

private abbrev RootingCubeQuotient (n Θ₁ Θ₂ : ℕ+) :=
  (ℤ × ℤ × ℤ) ⧸ TiltedIsing.Impl.Lozenge.physicalLattice n Θ₁ Θ₂

private abbrev RootingSortingIndex (n Θ₁ : ℕ+) :=
  ℤ × Fin (n : ℕ) × Fin (Θ₁ : ℕ)

private def rootingVerticalPoint {n : ℕ+} (v : RootingVerticalIndex n) :
    ℤ × ℤ × ℤ :=
  (((v.1.val : ℕ) : ℤ), ((v.2.1.val : ℕ) : ℤ), v.2.2)

/-- The canonical vertical representative of a cube modulo the two physical periods. -/
private def rootingVerticalRepresentative (n Θ₁ Θ₂ : ℕ+)
    (c : ℤ × ℤ × ℤ) : RootingVerticalIndex n :=
  let a := rootingIntFinEquiv n c.1
  let b := rootingIntFinEquiv n c.2.1
  (a.2, (b.2, c.2.2 + a.1 * ((Θ₁ : ℕ) : ℤ) + b.1 * ((Θ₂ : ℕ) : ℤ)))

private theorem rootingIntFinEquiv_add_mul (N : ℕ+) (x : ℤ) :
    (((rootingIntFinEquiv N x).2.val : ℕ) : ℤ) +
      (rootingIntFinEquiv N x).1 * ((N : ℕ) : ℤ) = x := by
  have h := rootingFinIntEquiv_intFin N x
  change rootingFinInt N ((rootingIntFinEquiv N x).2,
    (rootingIntFinEquiv N x).1) = x at h
  simpa [rootingFinInt] using h

private theorem rootingCube_difference_mem_physicalLattice (n Θ₁ Θ₂ : ℕ+)
    (c : ℤ × ℤ × ℤ) :
    c - rootingVerticalPoint (rootingVerticalRepresentative n Θ₁ Θ₂ c) ∈
      TiltedIsing.Impl.Lozenge.physicalLattice n Θ₁ Θ₂ := by
  rcases c with ⟨x, y, z⟩
  let a := rootingIntFinEquiv n x
  let b := rootingIntFinEquiv n y
  have ha := rootingIntFinEquiv_add_mul n x
  have hb := rootingIntFinEquiv_add_mul n y
  have hdiff : (x, y, z) - rootingVerticalPoint
      (rootingVerticalRepresentative n Θ₁ Θ₂ (x, y, z)) =
        TiltedIsing.Impl.Lozenge.physicalPeriods n Θ₁ Θ₂ (a.1, b.1) := by
    apply Prod.ext
    · dsimp [rootingVerticalRepresentative, rootingVerticalPoint, a, b,
        TiltedIsing.Impl.Lozenge.physicalPeriods]
      omega
    · apply Prod.ext
      · dsimp [rootingVerticalRepresentative, rootingVerticalPoint, a, b,
          TiltedIsing.Impl.Lozenge.physicalPeriods]
        omega
      · dsimp [rootingVerticalRepresentative, rootingVerticalPoint, a, b,
          TiltedIsing.Impl.Lozenge.physicalPeriods]
        ring
  change (x, y, z) - rootingVerticalPoint
      (rootingVerticalRepresentative n Θ₁ Θ₂ (x, y, z)) ∈
    (TiltedIsing.Impl.Lozenge.physicalPeriods n Θ₁ Θ₂).range
  exact ⟨(a.1, b.1), hdiff.symm⟩

private theorem rootingCube_eq_verticalRepresentative_mod_periods
    (n Θ₁ Θ₂ : ℕ+) (c : ℤ × ℤ × ℤ) :
    (QuotientAddGroup.mk c : RootingCubeQuotient n Θ₁ Θ₂) =
      QuotientAddGroup.mk
        (rootingVerticalPoint (rootingVerticalRepresentative n Θ₁ Θ₂ c) : ℤ × ℤ × ℤ) := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  exact rootingCube_difference_mem_physicalLattice n Θ₁ Θ₂ c

private def rootingSortingPoint {n Θ₁ : ℕ+} (s : RootingSortingIndex n Θ₁) :
    ℤ × ℤ × ℤ :=
  (s.1, ((s.2.1.val : ℕ) : ℤ), ((s.2.2.val : ℕ) : ℤ))

private def rootingSpinDifference (n Θ₁ Θ₂ : ℕ+)
    (H φ : ℤ × ℤ → ℤ) (c : ℤ × ℤ × ℤ) : ℤ :=
  rootingBoolInt (occupiedCubeConfiguration H c) -
    rootingBoolInt (occupiedCubeConfiguration φ c)

private def rootingVerticalMismatch (n Θ₁ Θ₂ : ℕ+)
    (H φ : ℤ × ℤ → ℤ) (v : RootingVerticalIndex n) : Prop :=
  occupiedCubeConfiguration H (rootingVerticalPoint v) ≠
    occupiedCubeConfiguration φ (rootingVerticalPoint v)

private def rootingSortingMismatch (n Θ₁ Θ₂ : ℕ+)
    (H φ : ℤ × ℤ → ℤ) (s : RootingSortingIndex n Θ₁) : Prop :=
  occupiedCubeConfiguration H (rootingSortingPoint s) ≠
    occupiedCubeConfiguration φ (rootingSortingPoint s)

private theorem rootingGraphFiberEnds (H : ℤ × ℤ → ℤ) (x : ℤ × ℤ) :
    HasEnds (fun z => occupiedCubeConfiguration H (x.1, x.2, z)) := by
  refine ⟨⟨H x, ?_⟩, ⟨H x, ?_⟩⟩
  · intro z hz
    simp [occupiedCubeConfiguration, hz]
  · intro z hz
    simp [occupiedCubeConfiguration, not_lt.mpr hz]

private theorem occupiedCube_period₁ (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosHeights n Θ₁ Θ₂)
    (x y z k : ℤ) :
    occupiedCubeConfiguration H
        (x + k * ((n : ℕ) : ℤ), y, z - k * ((Θ₁ : ℕ) : ℤ)) =
      occupiedCubeConfiguration H (x, y, z) := by
  have hp := physicalHeight_shift₁ n Θ₁ Θ₂ H hH (x, y) k
  change decide (z - k * ((Θ₁ : ℕ) : ℤ) < H (x + k * ((n : ℕ) : ℤ), y)) =
    decide (z < H (x, y))
  exact Bool.decide_congr (by rw [hp]; omega)

private theorem occupiedCube_period₂ (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosHeights n Θ₁ Θ₂)
    (x y z k : ℤ) :
    occupiedCubeConfiguration H
        (x, y + k * ((n : ℕ) : ℤ), z - k * ((Θ₂ : ℕ) : ℤ)) =
      occupiedCubeConfiguration H (x, y, z) := by
  have hp := physicalHeight_shift₂ n Θ₁ Θ₂ H hH (x, y) k
  change decide (z - k * ((Θ₂ : ℕ) : ℤ) <
      H (x, y + k * ((n : ℕ) : ℤ))) = decide (z < H (x, y))
  exact Bool.decide_congr (by rw [hp]; omega)

private theorem rootingOccupied_eq_verticalRepresentative (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosHeights n Θ₁ Θ₂)
    (c : ℤ × ℤ × ℤ) :
    occupiedCubeConfiguration H c = occupiedCubeConfiguration H
      (rootingVerticalPoint (rootingVerticalRepresentative n Θ₁ Θ₂ c)) := by
  rcases c with ⟨x, y, z⟩
  let a := rootingIntFinEquiv n x
  let b := rootingIntFinEquiv n y
  let rX : ℤ := ((a.2.val : ℕ) : ℤ)
  let rY : ℤ := ((b.2.val : ℕ) : ℤ)
  let zRep : ℤ := z + a.1 * ((Θ₁ : ℕ) : ℤ) + b.1 * ((Θ₂ : ℕ) : ℤ)
  have ha := rootingIntFinEquiv_add_mul n x
  have hb := rootingIntFinEquiv_add_mul n y
  have hx : rX + a.1 * ((n : ℕ) : ℤ) = x := by dsimp [rX]; exact ha
  have hy : rY + b.1 * ((n : ℕ) : ℤ) = y := by dsimp [rY]; exact hb
  have hz : zRep - a.1 * ((Θ₁ : ℕ) : ℤ) = z + b.1 * ((Θ₂ : ℕ) : ℤ) := by
    dsimp [zRep]
    ring
  have h₁ := occupiedCube_period₁ n Θ₁ Θ₂ H hH rX rY zRep a.1
  change occupiedCubeConfiguration H
      (rX + a.1 * ((n : ℕ) : ℤ), rY,
        zRep - a.1 * ((Θ₁ : ℕ) : ℤ)) =
    occupiedCubeConfiguration H (rX, rY, zRep) at h₁
  rw [hx, hz] at h₁
  have h₂ := occupiedCube_period₂ n Θ₁ Θ₂ H hH x rY
    (z + b.1 * ((Θ₂ : ℕ) : ℤ)) b.1
  change occupiedCubeConfiguration H
      (x, rY + b.1 * ((n : ℕ) : ℤ),
        z + b.1 * ((Θ₂ : ℕ) : ℤ) - b.1 * ((Θ₂ : ℕ) : ℤ)) =
    occupiedCubeConfiguration H (x, rY, z + b.1 * ((Θ₂ : ℕ) : ℤ)) at h₂
  rw [hy] at h₂
  have hcancel : z + b.1 * ((Θ₂ : ℕ) : ℤ) - b.1 * ((Θ₂ : ℕ) : ℤ) = z := by ring
  rw [hcancel] at h₂
  calc
    occupiedCubeConfiguration H (x, y, z) =
        occupiedCubeConfiguration H (x, rY, z + b.1 * ((Θ₂ : ℕ) : ℤ)) := h₂
    _ = occupiedCubeConfiguration H (rX, rY, zRep) := h₁
    _ = occupiedCubeConfiguration H
        (rootingVerticalPoint (rootingVerticalRepresentative n Θ₁ Θ₂ (x, y, z))) := rfl

private theorem rootingOccupied_rebase (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosHeights n Θ₁ Θ₂)
    (v : RootingVerticalIndex n) :
    occupiedCubeConfiguration H (rootingSortingPoint (rootingRebaseIndexEquiv n Θ₁ v)) =
      occupiedCubeConfiguration H (rootingVerticalPoint v) := by
  rcases v with ⟨x, y, z⟩
  let q := (rootingIntFinEquiv Θ₁ z).1
  let r := (rootingIntFinEquiv Θ₁ z).2
  have hdiv : ((r.val : ℕ) : ℤ) + q * ((Θ₁ : ℕ) : ℤ) = z := by
    change rootingFinInt Θ₁ (r, q) = z
    exact rootingFinIntEquiv_intFin Θ₁ z
  have hx :
      (rootingRebaseIndexEquiv n Θ₁ (x, y, z)).1 =
        ((x.val : ℕ) : ℤ) + q * ((n : ℕ) : ℤ) := by
    change rootingFinInt n (x, q) = _
    rfl
  have hp := physicalHeight_shift₁ n Θ₁ Θ₂ H hH
    (((x.val : ℕ) : ℤ), ((y.val : ℕ) : ℤ)) q
  change decide (((rootingSortingPoint (rootingRebaseIndexEquiv n Θ₁ (x, y, z))).2.2) <
      H ((rootingSortingPoint (rootingRebaseIndexEquiv n Θ₁ (x, y, z))).1,
        (rootingSortingPoint (rootingRebaseIndexEquiv n Θ₁ (x, y, z))).2.1)) =
    decide (z < H (((x.val : ℕ) : ℤ), ((y.val : ℕ) : ℤ)))
  rw [show (rootingSortingPoint (rootingRebaseIndexEquiv n Θ₁ (x, y, z))).1 =
      ((x.val : ℕ) : ℤ) + q * ((n : ℕ) : ℤ) from hx]
  rw [show (rootingSortingPoint (rootingRebaseIndexEquiv n Θ₁ (x, y, z))).2.1 =
      ((y.val : ℕ) : ℤ) from rfl]
  change decide (((r.val : ℕ) : ℤ) <
      H (((x.val : ℕ) : ℤ) + q * ((n : ℕ) : ℤ), ((y.val : ℕ) : ℤ))) =
    decide (z < H (((x.val : ℕ) : ℤ), ((y.val : ℕ) : ℤ)))
  exact Bool.decide_congr (by rw [hp]; omega)

private theorem rootingVerticalMismatch_finite (n Θ₁ Θ₂ : ℕ+)
    (H φ : ℤ × ℤ → ℤ) :
    {v : RootingVerticalIndex n | rootingVerticalMismatch n Θ₁ Θ₂ H φ v}.Finite := by
  classical
  have hline (x y : Fin (n : ℕ)) :
      {z : ℤ | occupiedCubeConfiguration H
          (((x.val : ℕ) : ℤ), ((y.val : ℕ) : ℤ), z) ≠
        occupiedCubeConfiguration φ (((x.val : ℕ) : ℤ), ((y.val : ℕ) : ℤ), z)}.Finite := by
    exact rootingFiberDisagreement_finite
      (fun z => occupiedCubeConfiguration H (((x.val : ℕ) : ℤ), ((y.val : ℕ) : ℤ), z))
      (fun z => occupiedCubeConfiguration φ (((x.val : ℕ) : ℤ), ((y.val : ℕ) : ℤ), z))
      (rootingGraphFiberEnds H (((x.val : ℕ) : ℤ), ((y.val : ℕ) : ℤ)))
      (rootingGraphFiberEnds φ (((x.val : ℕ) : ℤ), ((y.val : ℕ) : ℤ)))
  let S : Set (RootingVerticalIndex n) :=
    {v | rootingVerticalMismatch n Θ₁ Θ₂ H φ v}
  have hS : S = ⋃ x : Fin (n : ℕ), ⋃ y : Fin (n : ℕ),
      (fun z : ℤ => (x, y, z)) ''
        {z : ℤ | occupiedCubeConfiguration H
            (((x.val : ℕ) : ℤ), ((y.val : ℕ) : ℤ), z) ≠
          occupiedCubeConfiguration φ (((x.val : ℕ) : ℤ), ((y.val : ℕ) : ℤ), z)} := by
    ext ⟨x, y, z⟩
    simp [S, rootingVerticalMismatch, rootingVerticalPoint]
  change S.Finite
  rw [hS]
  exact Set.finite_iUnion (fun x => Set.finite_iUnion (fun y =>
    (hline x y).image (fun z => (x, y, z))))

private def rootingQuotientMismatch (n Θ₁ Θ₂ : ℕ+)
    (H φ : ℤ × ℤ → ℤ) : Set (RootingCubeQuotient n Θ₁ Θ₂) :=
  (QuotientAddGroup.mk : (ℤ × ℤ × ℤ) → RootingCubeQuotient n Θ₁ Θ₂) ''
    {c : ℤ × ℤ × ℤ | occupiedCubeConfiguration H c ≠ occupiedCubeConfiguration φ c}

/-- The signed spin difference has finite support on the physical quotient. Every quotient class
has a vertical representative, where the two graph columns disagree on only finitely many levels
(§6.2.3 [`sec:hmsos-rooting`]). -/
private theorem rootingQuotientMismatch_finite (n Θ₁ Θ₂ : ℕ+)
    (H φ : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosHeights n Θ₁ Θ₂)
    (hφ : φ ∈ physicalHmsosHeights n Θ₁ Θ₂) :
    (rootingQuotientMismatch n Θ₁ Θ₂ H φ).Finite := by
  classical
  have hvertical := rootingVerticalMismatch_finite n Θ₁ Θ₂ H φ
  have hfiniteImage :
      ((fun v : RootingVerticalIndex n =>
        (QuotientAddGroup.mk (rootingVerticalPoint v) :
          RootingCubeQuotient n Θ₁ Θ₂)) ''
        {v : RootingVerticalIndex n | rootingVerticalMismatch n Θ₁ Θ₂ H φ v}).Finite :=
    hvertical.image _
  apply hfiniteImage.subset
  intro q hq
  rcases hq with ⟨c, hc, hmis⟩
  let v := rootingVerticalRepresentative n Θ₁ Θ₂ c
  have hHrep := rootingOccupied_eq_verticalRepresentative n Θ₁ Θ₂ H hH c
  have hφrep := rootingOccupied_eq_verticalRepresentative n Θ₁ Θ₂ φ hφ c
  have hmisrep : rootingVerticalMismatch n Θ₁ Θ₂ H φ v := by
    change occupiedCubeConfiguration H (rootingVerticalPoint v) ≠
      occupiedCubeConfiguration φ (rootingVerticalPoint v)
    rw [← hHrep, ← hφrep]
    exact hc
  refine ⟨v, hmisrep, ?_⟩
  calc
    QuotientAddGroup.mk (rootingVerticalPoint v) = QuotientAddGroup.mk c :=
      (rootingCube_eq_verticalRepresentative_mod_periods n Θ₁ Θ₂ c).symm
    _ = q := hmis

private theorem rootingRebaseMismatch_iff (n Θ₁ Θ₂ : ℕ+)
    (H φ : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosHeights n Θ₁ Θ₂)
    (hφ : φ ∈ physicalHmsosHeights n Θ₁ Θ₂) (v : RootingVerticalIndex n) :
    rootingVerticalMismatch n Θ₁ Θ₂ H φ v ↔
      rootingSortingMismatch n Θ₁ Θ₂ H φ (rootingRebaseIndexEquiv n Θ₁ v) := by
  simp only [rootingVerticalMismatch, rootingSortingMismatch]
  rw [rootingOccupied_rebase n Θ₁ Θ₂ H hH v,
    rootingOccupied_rebase n Θ₁ Θ₂ φ hφ v]

private theorem rootingFiberDisagreementSubsum_eq_charge_sub
    (ω η : ℤ → Bool) (hω : HasEnds ω) (hη : HasEnds η) :
    rootingFiberDisagreementSubsum ω η hω hη = charge ω - charge η := by
  rw [rootingFiberDisagreementSubsum_eq_sum, rootingFiberDisagreementSum_eq_charge_sub]

private theorem rootingVerticalSum_eq_volume_sub (n Θ₁ Θ₂ : ℕ+)
    (H φ : ℤ × ℤ → ℤ)
    [Fintype {v : RootingVerticalIndex n // rootingVerticalMismatch n Θ₁ Θ₂ H φ v}] :
    (∑ v : {v : RootingVerticalIndex n // rootingVerticalMismatch n Θ₁ Θ₂ H φ v},
      rootingSpinDifference n Θ₁ Θ₂ H φ (rootingVerticalPoint v.1)) =
      rootingVolume n H - rootingVolume n φ := by
  classical
  have hline (x y : Fin (n : ℕ)) :
      {z : ℤ | occupiedCubeConfiguration H
          (((x.val : ℕ) : ℤ), ((y.val : ℕ) : ℤ), z) ≠
        occupiedCubeConfiguration φ (((x.val : ℕ) : ℤ), ((y.val : ℕ) : ℤ), z)}.Finite := by
    exact rootingFiberDisagreement_finite
      (fun z => occupiedCubeConfiguration H (((x.val : ℕ) : ℤ), ((y.val : ℕ) : ℤ), z))
      (fun z => occupiedCubeConfiguration φ (((x.val : ℕ) : ℤ), ((y.val : ℕ) : ℤ), z))
      (rootingGraphFiberEnds H (((x.val : ℕ) : ℤ), ((y.val : ℕ) : ℤ)))
      (rootingGraphFiberEnds φ (((x.val : ℕ) : ℤ), ((y.val : ℕ) : ℤ)))
  letI (x : Fin (n : ℕ)) (y : Fin (n : ℕ)) :
      Fintype {z : ℤ //
        occupiedCubeConfiguration H (((x.val : ℕ) : ℤ), ((y.val : ℕ) : ℤ), z) ≠
          occupiedCubeConfiguration φ (((x.val : ℕ) : ℤ), ((y.val : ℕ) : ℤ), z)} :=
    (hline x y).fintype
  let e :
      {v : RootingVerticalIndex n // rootingVerticalMismatch n Θ₁ Θ₂ H φ v} ≃
        Σ x : Fin (n : ℕ), Σ y : Fin (n : ℕ),
          {z : ℤ //
            occupiedCubeConfiguration H (((x.val : ℕ) : ℤ), ((y.val : ℕ) : ℤ), z) ≠
              occupiedCubeConfiguration φ (((x.val : ℕ) : ℤ), ((y.val : ℕ) : ℤ), z)} := {
    toFun := fun v => ⟨v.1.1, v.1.2.1, ⟨v.1.2.2, by
      simpa [rootingVerticalMismatch, rootingVerticalPoint] using v.2⟩⟩
    invFun := fun p => ⟨(p.1, p.2.1, p.2.2.1), by
      simpa [rootingVerticalMismatch, rootingVerticalPoint] using p.2.2.2⟩
    left_inv := by
      intro v
      rcases v with ⟨⟨x, y, z⟩, hv⟩
      rfl
    right_inv := by
      intro p
      rcases p with ⟨x, y, ⟨z, hz⟩⟩
      rfl
  }
  have hfiber (x y : Fin (n : ℕ)) :
      rootingFiberDisagreementSubsum
          (fun z => occupiedCubeConfiguration H
            (((x.val : ℕ) : ℤ), ((y.val : ℕ) : ℤ), z))
          (fun z => occupiedCubeConfiguration φ
            (((x.val : ℕ) : ℤ), ((y.val : ℕ) : ℤ), z))
          (rootingGraphFiberEnds H (((x.val : ℕ) : ℤ), ((y.val : ℕ) : ℤ)))
          (rootingGraphFiberEnds φ (((x.val : ℕ) : ℤ), ((y.val : ℕ) : ℤ))) =
        H (((x.val : ℕ) : ℤ), ((y.val : ℕ) : ℤ)) -
          φ (((x.val : ℕ) : ℤ), ((y.val : ℕ) : ℤ)) := by
    rw [rootingFiberDisagreementSubsum_eq_charge_sub]
    simp only [occupiedCubeConfiguration]
    rw [charge_graphColumn, charge_graphColumn]
  calc
    _ = ∑ p : Σ x : Fin (n : ℕ), Σ y : Fin (n : ℕ),
          {z : ℤ //
            occupiedCubeConfiguration H (((x.val : ℕ) : ℤ), ((y.val : ℕ) : ℤ), z) ≠
              occupiedCubeConfiguration φ (((x.val : ℕ) : ℤ), ((y.val : ℕ) : ℤ), z)},
          rootingSpinDifference n Θ₁ Θ₂ H φ
            (( ((p.1.val : ℕ) : ℤ), ((p.2.1.val : ℕ) : ℤ), p.2.2.1)) := by
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = ∑ x : Fin (n : ℕ), ∑ y : Fin (n : ℕ),
          (H (((x.val : ℕ) : ℤ), ((y.val : ℕ) : ℤ)) -
            φ (((x.val : ℕ) : ℤ), ((y.val : ℕ) : ℤ))) := by
      simp only [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      rw [← hfiber x y]
      simp only [rootingFiberDisagreementSubsum]
      rfl
    _ = rootingVolume n H - rootingVolume n φ := by
      simp [rootingVolume, Finset.sum_sub_distrib]

private theorem rootingSortingSum_eq_zero (n Θ₁ Θ₂ : ℕ+)
    (H φ : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosHeights n Θ₁ Θ₂)
    (hφ : φ ∈ physicalHmsosHeights n Θ₁ Θ₂)
    (hT1 : rootingT1Config H = occupiedCubeConfiguration φ)
    [Fintype {s : RootingSortingIndex n Θ₁ //
      rootingSortingMismatch n Θ₁ Θ₂ H φ s}] :
    (∑ s : {s : RootingSortingIndex n Θ₁ //
        rootingSortingMismatch n Θ₁ Θ₂ H φ s},
      rootingSpinDifference n Θ₁ Θ₂ H φ (rootingSortingPoint s.1)) = 0 := by
  classical
  have hσ : HasFiberEnds 0 (occupiedCubeConfiguration H) :=
    physicalConfig_hasFiberEnds₀ n Θ₁ Θ₂ H hH
  have hline (y : Fin (n : ℕ)) (z : Fin (Θ₁ : ℕ)) :
      {x : ℤ | occupiedCubeConfiguration H
          (x, ((y.val : ℕ) : ℤ), ((z.val : ℕ) : ℤ)) ≠
        occupiedCubeConfiguration φ
          (x, ((y.val : ℕ) : ℤ), ((z.val : ℕ) : ℤ))}.Finite := by
    exact rootingFiberDisagreement_finite
      (fun x => occupiedCubeConfiguration H
        (x, ((y.val : ℕ) : ℤ), ((z.val : ℕ) : ℤ)))
      (fun x => occupiedCubeConfiguration φ
        (x, ((y.val : ℕ) : ℤ), ((z.val : ℕ) : ℤ)))
      (by
        have h := hσ (0, ((y.val : ℕ) : ℤ), ((z.val : ℕ) : ℤ))
        change HasEnds (fun x : ℤ => occupiedCubeConfiguration H
          (x, ((y.val : ℕ) : ℤ), ((z.val : ℕ) : ℤ))) at h
        exact h)
      (by
        have hends := physicalConfig_hasFiberEnds₀ n Θ₁ Θ₂ φ hφ
        have h := hends (0, ((y.val : ℕ) : ℤ), ((z.val : ℕ) : ℤ))
        change HasEnds (fun x : ℤ => occupiedCubeConfiguration φ
          (x, ((y.val : ℕ) : ℤ), ((z.val : ℕ) : ℤ))) at h
        exact h)
  letI (y : Fin (n : ℕ)) (z : Fin (Θ₁ : ℕ)) :
      Fintype {x : ℤ //
        occupiedCubeConfiguration H (x, ((y.val : ℕ) : ℤ), ((z.val : ℕ) : ℤ)) ≠
          occupiedCubeConfiguration φ (x, ((y.val : ℕ) : ℤ), ((z.val : ℕ) : ℤ))} :=
    (hline y z).fintype
  let e :
      {s : RootingSortingIndex n Θ₁ // rootingSortingMismatch n Θ₁ Θ₂ H φ s} ≃
        Σ y : Fin (n : ℕ), Σ z : Fin (Θ₁ : ℕ),
          {x : ℤ //
            occupiedCubeConfiguration H (x, ((y.val : ℕ) : ℤ), ((z.val : ℕ) : ℤ)) ≠
              occupiedCubeConfiguration φ (x, ((y.val : ℕ) : ℤ), ((z.val : ℕ) : ℤ))} := {
    toFun := fun s => ⟨s.1.2.1, s.1.2.2, ⟨s.1.1, by
      simpa [rootingSortingMismatch, rootingSortingPoint] using s.2⟩⟩
    invFun := fun p => ⟨(p.2.2.1, p.1, p.2.1), by
      simpa [rootingSortingMismatch, rootingSortingPoint] using p.2.2.2⟩
    left_inv := by
      intro s
      rcases s with ⟨⟨x, y, z⟩, hs⟩
      rfl
    right_inv := by
      intro p
      rcases p with ⟨y, ⟨z, ⟨x, hx⟩⟩⟩
      rfl
  }
  have hlineCharge (y : Fin (n : ℕ)) (z : Fin (Θ₁ : ℕ)) :
      charge (fun x => occupiedCubeConfiguration φ
        (x, ((y.val : ℕ) : ℤ), ((z.val : ℕ) : ℤ))) =
      charge (fun x => occupiedCubeConfiguration H
        (x, ((y.val : ℕ) : ℤ), ((z.val : ℕ) : ℤ))) := by
    rw [← hT1]
    have htc := tetris_preserves_charge 0 (occupiedCubeConfiguration H) hσ
      (0, ((y.val : ℕ) : ℤ), ((z.val : ℕ) : ℤ))
    change charge (fun x => rootingT1Config H
        (x, ((y.val : ℕ) : ℤ), ((z.val : ℕ) : ℤ))) =
      charge (fun x => occupiedCubeConfiguration H
        (x, ((y.val : ℕ) : ℤ), ((z.val : ℕ) : ℤ))) at htc
    exact htc
  have hfiberZero (y : Fin (n : ℕ)) (z : Fin (Θ₁ : ℕ)) :
      rootingFiberDisagreementSubsum
          (fun x => occupiedCubeConfiguration H
            (x, ((y.val : ℕ) : ℤ), ((z.val : ℕ) : ℤ)))
          (fun x => occupiedCubeConfiguration φ
            (x, ((y.val : ℕ) : ℤ), ((z.val : ℕ) : ℤ)))
          (by
            have h := hσ (0, ((y.val : ℕ) : ℤ), ((z.val : ℕ) : ℤ))
            change HasEnds (fun x : ℤ => occupiedCubeConfiguration H
              (x, ((y.val : ℕ) : ℤ), ((z.val : ℕ) : ℤ))) at h
            exact h)
          (by
            have hends := physicalConfig_hasFiberEnds₀ n Θ₁ Θ₂ φ hφ
            have h := hends (0, ((y.val : ℕ) : ℤ), ((z.val : ℕ) : ℤ))
            change HasEnds (fun x : ℤ => occupiedCubeConfiguration φ
              (x, ((y.val : ℕ) : ℤ), ((z.val : ℕ) : ℤ))) at h
            exact h) = 0 := by
    rw [rootingFiberDisagreementSubsum_eq_charge_sub]
    exact sub_eq_zero.mpr (hlineCharge y z).symm
  calc
    _ = ∑ p : (Σ y : Fin (n : ℕ), Σ z : Fin (Θ₁ : ℕ),
          {x : ℤ //
            occupiedCubeConfiguration H (x, ((y.val : ℕ) : ℤ), ((z.val : ℕ) : ℤ)) ≠
              occupiedCubeConfiguration φ (x, ((y.val : ℕ) : ℤ), ((z.val : ℕ) : ℤ))}),
          rootingSpinDifference n Θ₁ Θ₂ H φ
            (p.2.2.1, ((p.1.val : ℕ) : ℤ), ((p.2.1.val : ℕ) : ℤ)) := by
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = ∑ y : Fin (n : ℕ), ∑ z : Fin (Θ₁ : ℕ), 0 := by
      simp only [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro y hy
      apply Finset.sum_congr rfl
      intro z hz
      rw [← hfiberZero y z]
      simp only [rootingFiberDisagreementSubsum]
      rfl
    _ = 0 := by simp

/-- The height represented by the first sorting image inherits the physical HMSOS conditions
from the input height, provided its two period equations hold. The second-coordinate monotonicity
comes from preservation of antitonicity under sorting (§6.2.3 [`sec:hmsos-rooting`]). -/
private theorem rootingT1Height_physical (n Θ₁ Θ₂ : ℕ+)
    (H φ : ℤ × ℤ → ℤ) (hH : H ∈ physicalHmsosHeights n Θ₁ Θ₂)
    (hφPeriods : ∀ x : ℤ × ℤ,
      φ (x.1 + ((n : ℕ) : ℤ), x.2) = φ x - ((Θ₁ : ℕ) : ℤ) ∧
      φ (x.1, x.2 + ((n : ℕ) : ℤ)) = φ x - ((Θ₂ : ℕ) : ℤ))
    (hT1 : rootingT1Config H = occupiedCubeConfiguration φ) :
    φ ∈ physicalHmsosHeights n Θ₁ Θ₂ := by
  have hσ : HasFiberEnds 0 (occupiedCubeConfiguration H) :=
    physicalConfig_hasFiberEnds₀ n Θ₁ Θ₂ H hH
  have hmonoσ : AntitoneIn 1 (occupiedCubeConfiguration H) := by
    intro c
    rcases c with ⟨x, y, z⟩
    change occupiedCubeConfiguration H (x, y + 1, z) ≤
      occupiedCubeConfiguration H (x, y, z)
    have hmono := (hH (x, y)).2.2
    by_cases hz : z < H (x, y + 1)
    · have hz' : z < H (x, y) := lt_of_lt_of_le hz hmono
      simp [occupiedCubeConfiguration, hz, hz']
    · simp [occupiedCubeConfiguration, hz]
  have hmonoT1 : AntitoneIn 1 (rootingT1Config H) := by
    exact tetris_preserves_monotone 0 1 (by decide) (occupiedCubeConfiguration H) hσ hmonoσ
  have hmonoφ : AntitoneIn 1 (occupiedCubeConfiguration φ) := by
    rw [← hT1]
    exact hmonoT1
  have hperiod : occupiedCubeConfiguration φ ∈ physicalHmsosConfigurations n Θ₁ Θ₂ := by
    refine ⟨?_, φ, ?_, ?_⟩
    · intro c
      rcases c with ⟨x, y, z⟩
      constructor
      · change decide (z - ((Θ₁ : ℕ) : ℤ) < φ (x + ((n : ℕ) : ℤ), y)) =
          decide (z < φ (x, y))
        have hp := (hφPeriods (x, y)).1
        rw [hp]
        exact Bool.decide_congr (by omega)
      · change decide (z - ((Θ₂ : ℕ) : ℤ) < φ (x, y + ((n : ℕ) : ℤ))) =
          decide (z < φ (x, y))
        have hp := (hφPeriods (x, y)).2
        rw [hp]
        exact Bool.decide_congr (by omega)
    · intro x z
      rfl
    · intro x z hz
      have hm := hmonoφ (x.1, x.2, z)
      change occupiedCubeConfiguration φ (x.1, x.2 + 1, z) ≤
        occupiedCubeConfiguration φ (x.1, x.2, z) at hm
      rw [hz] at hm
      exact le_antisymm (Bool.le_true _) hm
  exact (physical_hmsos_occupied_configuration n Θ₁ Θ₂ φ).mpr hperiod

/-- The first sorting step preserves the volume charge for every physical periodic height whose
image is represented by a height with the same periods. Its second-coordinate monotonicity follows
from sorting and is derived in the proof. The proof establishes finite support on the quotient by
the periods and reindexes the signed spin difference from vertical fibers to sorting-fiber orbits
(§6.2.3 [`sec:hmsos-rooting`]). -/
theorem rooting_volume_preserved (n Θ₁ Θ₂ : ℕ+) :
    ∀ H : ℤ × ℤ → ℤ, H ∈ physicalHmsosHeights n Θ₁ Θ₂ →
      ∀ φ : ℤ × ℤ → ℤ,
        (∀ x : ℤ × ℤ,
          φ (x.1 + ((n : ℕ) : ℤ), x.2) = φ x - ((Θ₁ : ℕ) : ℤ) ∧
          φ (x.1, x.2 + ((n : ℕ) : ℤ)) = φ x - ((Θ₂ : ℕ) : ℤ)) →
        rootingT1Config H = occupiedCubeConfiguration φ →
          rootingVolume n H = rootingVolume n φ := by
  intro H hH φ hφPeriods hT1
  classical
  have hφ : φ ∈ physicalHmsosHeights n Θ₁ Θ₂ :=
    rootingT1Height_physical n Θ₁ Θ₂ H φ hH hφPeriods hT1
  let V := {v : RootingVerticalIndex n // rootingVerticalMismatch n Θ₁ Θ₂ H φ v}
  let S := {s : RootingSortingIndex n Θ₁ // rootingSortingMismatch n Θ₁ Θ₂ H φ s}
  let e : V ≃ S := {
    toFun := fun v => ⟨rootingRebaseIndexEquiv n Θ₁ v.1,
      (rootingRebaseMismatch_iff n Θ₁ Θ₂ H φ hH hφ v.1).mp v.2⟩
    invFun := fun s => ⟨(rootingRebaseIndexEquiv n Θ₁).symm s.1, by
      have hiff := rootingRebaseMismatch_iff n Θ₁ Θ₂ H φ hH hφ
        ((rootingRebaseIndexEquiv n Θ₁).symm s.1)
      apply hiff.mpr
      rw [(rootingRebaseIndexEquiv n Θ₁).apply_symm_apply]
      exact s.2⟩
    left_inv := by
      intro v
      apply Subtype.ext
      exact (rootingRebaseIndexEquiv n Θ₁).symm_apply_apply v.1
    right_inv := by
      intro s
      apply Subtype.ext
      exact (rootingRebaseIndexEquiv n Θ₁).apply_symm_apply s.1
  }
  letI : Fintype V := (rootingVerticalMismatch_finite n Θ₁ Θ₂ H φ).fintype
  letI : Fintype S := Fintype.ofEquiv V e
  have hsum :
      (∑ v : V, rootingSpinDifference n Θ₁ Θ₂ H φ (rootingVerticalPoint v.1)) =
        (∑ s : S, rootingSpinDifference n Θ₁ Θ₂ H φ (rootingSortingPoint s.1)) := by
    exact Fintype.sum_equiv e _ _ (by
      intro v
      change rootingSpinDifference n Θ₁ Θ₂ H φ (rootingVerticalPoint v.1) =
        rootingSpinDifference n Θ₁ Θ₂ H φ (rootingSortingPoint
          (rootingRebaseIndexEquiv n Θ₁ v.1))
      unfold rootingSpinDifference
      rw [rootingOccupied_rebase n Θ₁ Θ₂ H hH v.1,
        rootingOccupied_rebase n Θ₁ Θ₂ φ hφ v.1])
  have hvertical := rootingVerticalSum_eq_volume_sub n Θ₁ Θ₂ H φ
  have hsorting := rootingSortingSum_eq_zero n Θ₁ Θ₂ H φ hH hφ hT1
  have hvol : rootingVolume n H - rootingVolume n φ = 0 := by
    calc
      rootingVolume n H - rootingVolume n φ =
          ∑ v : V, rootingSpinDifference n Θ₁ Θ₂ H φ (rootingVerticalPoint v.1) :=
        hvertical.symm
      _ = ∑ s : S, rootingSpinDifference n Θ₁ Θ₂ H φ (rootingSortingPoint s.1) := hsum
      _ = 0 := hsorting
  exact sub_eq_zero.mp hvol

end TiltedIsing.Impl.Transfer

end
