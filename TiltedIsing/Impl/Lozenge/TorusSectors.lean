-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.TorusLift

/-!
# Active and inactive coordinate directions

The zero-face-count clause of the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`], follows
directly from the constructed surface, without an oriented-area summation.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open TiltedIsing.Impl.Tetris

/-- Positive physical slopes prevent orientation collisions even on the
smallest torus. This removes the earlier sufficient restriction `n ≥ 3`. -/
theorem quotientOffset_injective_positive (n Θ₁ Θ₂ : ℕ+) :
    Function.Injective (fun i =>
      (QuotientAddGroup.mk (honeycombOffset i) : DiagonalTorus n Θ₁ Θ₂)) := by
  intro i j hij
  let t := honeycombOffset i-honeycombOffset j
  have ht : t ∈ diagonalLattice n Θ₁ Θ₂ := QuotientAddGroup.eq_iff_sub_mem.mp hij
  obtain ⟨⟨p,q⟩,hpq⟩ := ht
  have hn : (1 : ℤ) ≤ (n : ℕ) := by exact_mod_cast n.pos
  have h₁ : (1 : ℤ) ≤ (Θ₁ : ℕ) := by exact_mod_cast Θ₁.pos
  have h₂ : (1 : ℤ) ≤ (Θ₂ : ℕ) := by exact_mod_cast Θ₂.pos
  let N : ℤ := torusArea n Θ₁ Θ₂
  have hNge : (n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ) ≤ N := by
    dsimp [N,torusArea]
    push_cast
    have hh := mul_le_mul_of_nonneg_right hn
      (show (0 : ℤ) ≤ (n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ) by omega)
    simpa using hh
  have hN : 0 < N := by omega
  have ht₁ : |t.1| ≤ 1 := by fin_cases i <;> fin_cases j <;> norm_num [t,honeycombOffset]
  have ht₂ : |t.2| ≤ 1 := by fin_cases i <;> fin_cases j <;> norm_num [t,honeycombOffset]
  have ht₃ : |t.1-t.2| ≤ 1 := by fin_cases i <;> fin_cases j <;> norm_num [t,honeycombOffset]
  have hf₁ : N*p = (n : ℕ)*t.1+(Θ₂ : ℕ)*(t.1-t.2) := by
    rw [← hpq,diagonalPeriods_apply]
    dsimp [N,torusArea]
    push_cast
    ring
  have hf₂ : N*q = (n : ℕ)*t.2+(Θ₁ : ℕ)*(t.2-t.1) := by
    rw [← hpq,diagonalPeriods_apply]
    dsimp [N,torusArea]
    push_cast
    ring
  have hz (z D : ℤ) (hD : D < N) (hbound : |N*z| ≤ D) : z = 0 := by
    by_contra hz
    have habs : 1 ≤ |z| := by have hh := abs_pos.mpr hz; omega
    have hh := mul_le_mul_of_nonneg_left habs hN.le
    rw [abs_mul,abs_of_pos hN] at hbound
    omega
  have hp0 : p = 0 := by
    apply hz p ((n : ℕ)+(Θ₂ : ℕ)) (by omega)
    rw [hf₁]
    calc
      _ ≤ |(n : ℕ)*t.1|+|(Θ₂ : ℕ)*(t.1-t.2)| := abs_add_le _ _
      _ ≤ (n : ℕ)+(Θ₂ : ℕ) := by
        rw [abs_mul,abs_mul,abs_of_nonneg (by omega : (0 : ℤ) ≤ (n : ℕ)),
          abs_of_nonneg (by omega : (0 : ℤ) ≤ (Θ₂ : ℕ))]
        nlinarith [mul_le_mul_of_nonneg_left ht₁ (show (0 : ℤ) ≤ (n : ℕ) by omega),
          mul_le_mul_of_nonneg_left ht₃ (show (0 : ℤ) ≤ (Θ₂ : ℕ) by omega)]
  have hq0 : q = 0 := by
    apply hz q ((n : ℕ)+(Θ₁ : ℕ)) (by omega)
    rw [hf₂]
    calc
      _ ≤ |(n : ℕ)*t.2|+|(Θ₁ : ℕ)*(t.2-t.1)| := abs_add_le _ _
      _ ≤ (n : ℕ)+(Θ₁ : ℕ) := by
        rw [abs_mul,abs_mul,abs_of_nonneg (by omega : (0 : ℤ) ≤ (n : ℕ)),
          abs_of_nonneg (by omega : (0 : ℤ) ≤ (Θ₁ : ℕ)),abs_sub_comm t.2 t.1]
        nlinarith [mul_le_mul_of_nonneg_left ht₂ (show (0 : ℤ) ≤ (n : ℕ) by omega),
          mul_le_mul_of_nonneg_left ht₃ (show (0 : ℤ) ≤ (Θ₁ : ℕ) by omega)]
  have ht0 : t = (0,0) := by simpa [hp0,hq0,diagonalPeriods_apply] using hpq.symm
  fin_cases i <;> fin_cases j <;> simp [t,honeycombOffset] at ht0 <;> rfl

/-- Indexed neighbors are distinct for every positive physical period datum. -/
theorem quotientNeighbor_injective_positive (n Θ₁ Θ₂ : ℕ+)
    (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :
    Function.Injective (quotientNeighbor (diagonalLattice n Θ₁ Θ₂) v) := by
  intro i j hij
  have h := congrArg Prod.fst hij
  simp only [quotientNeighbor,add_right_inj] at h
  apply quotientOffset_injective_positive n Θ₁ Θ₂
  cases hv : v.2 <;> simpa [hv] using h

/-- Zero quotient count excludes that orientation in every planar lift. -/
theorem lozengeCount_zero_no_label (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (i : Fin 3)
    (hi : lozengeCount n Θ₁ Θ₂ M i = 0) (p : DiagonalTorus n Θ₁ Θ₂) :
    M.orientation (p,true) ≠ i := by
  intro h
  letI : Nonempty {q : DiagonalTorus n Θ₁ Θ₂ // M.orientation (q,true) = i} := ⟨⟨p,h⟩⟩
  have hpos : 0 < lozengeCount n Θ₁ Θ₂ M i := Nat.card_pos
  omega

/-- A monotone configuration with no normal-`i` faces is constant on each
`i`-fiber. The statement includes fibers that are entirely occupied or vacant. -/
theorem Monotone3.unit_period_of_no_face {σ : ℤ × ℤ × ℤ → Bool}
    (hσ : Monotone3 σ) (i : Fin 3) (hi : ∀ c, ¬ IsSurfacePlaquette σ c i) :
    Function.Periodic σ (unitVec i) := by
  intro c
  have h := hσ (c+unitVec i) i
  simp only [add_sub_cancel_right] at h
  have hn := hi c
  cases hc : σ c <;> cases hd : σ (c+unitVec i) <;>
    simp_all [IsSurfacePlaquette]

/-- Inactive directions of a matching are constant on their full reference
fibers, including in degenerate sectors (the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). -/
theorem matchingSurface_unit_period_of_count_zero (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (i : Fin 3) (hi : lozengeCount n Θ₁ Θ₂ M i = 0) :
    Function.Periodic
      (matchingSurface (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)))
      (unitVec i) := by
  let m := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  apply (matchingSurface_monotone m).unit_period_of_no_face i
  intro c hc
  obtain ⟨p,hp,_⟩ := matchingSurface_face m c i hc
  exact lozengeCount_zero_no_label n Θ₁ Θ₂ M i hi (QuotientAddGroup.mk p) hp

/-- Any coordinate direction has a positive integer multiple whose projection
is in the diagonal period lattice. This uses the actual finite quotient. -/
theorem diagonalProjection_torusArea_smul_mem (n Θ₁ Θ₂ : ℕ+) (i : Fin 3) :
    diagonalProjection ((torusArea n Θ₁ Θ₂ : ℤ) • unitVec i) ∈ diagonalLattice n Θ₁ Θ₂ := by
  apply (QuotientAddGroup.eq_zero_iff _).mp
  rw [map_zsmul, QuotientAddGroup.mk_zsmul]
  have h : Nat.card (DiagonalTorus n Θ₁ Θ₂) •
      (QuotientAddGroup.mk (diagonalProjection (unitVec i)) : DiagonalTorus n Θ₁ Θ₂) = 0 :=
    card_nsmul_eq_zero'
  rw [diagonalTorus_card] at h
  simpa only [natCast_zsmul] using h

/-- A zero face count gives an actual nonzero coordinate-axis period in
`Γ_M`, not merely a period of the unlabeled quotient graph (the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). -/
theorem matchingPeriodLattice_axis_of_count_zero (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (i : Fin 3) (hi : lozengeCount n Θ₁ Θ₂ M i = 0) :
    ∃ k : ℤ, k ≠ 0 ∧ k • unitVec i ∈
      matchingPeriodLattice (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) := by
  let m := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  let k : ℤ := torusArea n Θ₁ Θ₂
  let t : diagonalLattice n Θ₁ Θ₂ :=
    ⟨diagonalProjection (k • unitVec i), diagonalProjection_torusArea_smul_mem n Θ₁ Θ₂ i⟩
  have hp : Function.Periodic (matchingSurface m) (k • unitVec i) :=
    (matchingSurface_unit_period_of_count_zero n Θ₁ Θ₂ M i hi).zsmul k
  have he := matchingPeriodHom_unique m t (k • unitVec i) rfl hp
  refine ⟨k,?_,t,he.symm⟩
  dsimp [k,torusArea]
  have hnp := n.pos
  positivity

/-- A monotone configuration with a nonzero coordinate-axis period is already
invariant under one coordinate step. -/
theorem Monotone3.unit_period_of_axis_period {σ : ℤ × ℤ × ℤ → Bool}
    (hσ : Monotone3 σ) (i : Fin 3) {k : ℤ} (hk : k ≠ 0)
    (hp : Function.Periodic σ (k • unitVec i)) : Function.Periodic σ (unitVec i) := by
  suffices ∀ (k : ℤ), 0 < k → Function.Periodic σ (k • unitVec i) →
      Function.Periodic σ (unitVec i) by
    rcases lt_or_gt_of_ne hk with h | h
    · apply this (-k) (by omega)
      simpa only [neg_smul] using hp.neg
    · exact this k h hp
  intro k hk hp
  apply hσ.unit_period_of_no_face i
  intro c hc
  have htrue : σ (c+k • unitVec i) = true := (hp c).trans hc.1
  have hl := hσ.lower_n (c+k • unitVec i) i (k-1).toNat htrue
  have he : c+k • unitVec i-((k-1).toNat : ℤ) • unitVec i = c+unitVec i := by
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ k-1)]
    simp only [sub_smul, one_smul]
    abel
  rw [he] at hl
  exact Bool.noConfusion (hc.2.symm.trans hl)

/-- Projection onto the other two coordinates in cyclic order, so its
determinant is the corresponding oriented face-count minor (the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). -/
def sectorProjection (i : Fin 3) : (ℤ × ℤ × ℤ) →+ HexCoord where
  toFun c := if i = 0 then (c.2.1,c.2.2) else if i = 1 then (c.2.2,c.1) else (c.1,c.2.1)
  map_zero' := by fin_cases i <;> rfl
  map_add' c d := by fin_cases i <;> rfl

/-- The kernel of a coordinate projection is exactly its coordinate axis. -/
theorem sectorProjection_eq_zero_iff (i : Fin 3) (v : ℤ × ℤ × ℤ) :
    sectorProjection i v = 0 ↔ ∃ k : ℤ, v = k • unitVec i := by
  fin_cases i <;> rcases v with ⟨x,y,z⟩ <;>
    simp [sectorProjection, unitVec, Prod.ext_iff] <;> omega

/-- A positive count produces an actual face of that orientation in the
reference surface. -/
theorem matchingSurface_face_of_count_pos (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (i : Fin 3) (hi : 0 < lozengeCount n Θ₁ Θ₂ M i) :
    ∃ c, IsSurfacePlaquette
      (matchingSurface (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))) c i := by
  obtain ⟨⟨q,hq⟩⟩ := (Nat.card_pos_iff.mp hi).1
  obtain ⟨p,rfl⟩ := QuotientAddGroup.mk_surjective q
  let m := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  have hlabel : m.val (blackVertex p) = i := hq
  exact ⟨matchingFaceCube m p, hlabel ▸ matchingFaceCube_surface m p⟩

/-- Active coordinate projections have no kernel on the matching period
lattice, including arbitrarily small positive orientation densities. -/
theorem matchingPeriodLattice_projection_injective_of_count_pos (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (i : Fin 3) (hi : 0 < lozengeCount n Θ₁ Θ₂ M i) :
    Set.InjOn (sectorProjection i)
      (matchingPeriodLattice (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))) := by
  let m := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  intro v hv w hw he
  have hmem := (matchingPeriodLattice m).sub_mem hv hw
  have hz : sectorProjection i (v-w) = 0 := by rw [map_sub,he,sub_self]
  obtain ⟨k,hk⟩ := (sectorProjection_eq_zero_iff i (v-w)).mp hz
  by_cases hk0 : k = 0
  · exact sub_eq_zero.mp (by simpa [hk0] using hk)
  · obtain ⟨t,ht⟩ := hmem
    have hp : Function.Periodic (matchingSurface m) (k • unitVec i) := by
      intro c
      rw [← hk, ← ht]
      exact matchingSurface_periodic m t c
    have hunit := (matchingSurface_monotone m).unit_period_of_axis_period i hk0 hp
    obtain ⟨c,hc⟩ := matchingSurface_face_of_count_pos n Θ₁ Θ₂ M i hi
    have heq := hunit c
    rw [hc.1,hc.2] at heq
    cases heq

end TiltedIsing.Impl.Lozenge

end
