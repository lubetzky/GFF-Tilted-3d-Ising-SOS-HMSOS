-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquettePairSum
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquettePairSum
import all TiltedIsing.Impl.Reference.GMT17PrintedTopWordSum
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopOrders
import TiltedIsing.Impl.Reference.GMT17PrintedTopBareCarry
import TiltedIsing.Impl.Reference.GMT17PrintedMixedModes
import all TiltedIsing.Impl.Reference.GMT17PrintedMomentum
import Mathlib.Tactic

/-! # The prepared printed two-leg plaquette occurrence -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private theorem groupedPfaffian_one_pair {I : Type*} (C : Leg → Leg → ℂ)
    (vertex : I → Fin 1) (F : I → PlaneField) (a b : I) :
    planeGroupedConnectedPfaffian C vertex [a, b] F = planeFieldCovariance C (F a) (F b) := by
  classical
  let P : Finpartition (Finset.univ : Finset (Fin 1)) := Finpartition.indiscrete (by simp)
  have h : (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 1)))) = {P} := by
    ext Q
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact finOne_partition_eq Q
  have hp (i j : I) : P.part (vertex i) = P.part (vertex j) := by
    rw [Fin.eq_zero (vertex i), Fin.eq_zero (vertex j)]
  have hc : P.parts.card = 1 := by simp [P, Finpartition.indiscrete]
  unfold planeGroupedConnectedPfaffian
  rw [h, Finset.sum_singleton, hc]
  change (-1 : ℂ) ^ (1 - 1 : ℕ) * (((1 - 1 : ℕ).factorial : ℂ)) *
    planePfaffian (fun i j => if P.part (vertex i) = P.part (vertex j) then
      planeFieldCovariance C (F i) (F j) else 0) 2 [a, b] = _
  have hcov : (fun i j => if P.part (vertex i) = P.part (vertex j) then
      planeFieldCovariance C (F i) (F j) else 0) =
      (fun i j => planeFieldCovariance C (F i) (F j)) :=
    funext fun i => funext fun j => ite_eq_left (hp i j)
  rw [hcov]
  simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
  rw [planePfaffian]
  change (∑ i : Fin 1, (-1 : ℂ) ^ i.val * planeFieldCovariance C (F a) (F ([b].get i)) *
    planePfaffian (fun i j => planeFieldCovariance C (F i) (F j)) 1 ([b].eraseIdx i.val)) = _
  rw [Fin.sum_univ_one]
  simp [planePfaffian]

private theorem plaquette_complement_displacements (i j u v : Fin 4)
    (hij : i ≠ j) (huv : u ≠ v)
    (hiu : i ≠ u) (hiv : i ≠ v) (hju : j ≠ u) (hjv : j ≠ v) :
    let a := plaquetteOffset i - plaquetteOffset j
    let r := plaquetteOffset v - plaquetteOffset u
    a.1 % 2 = a.2 % 2 ∨ r = e₁ ∨ r = -e₁ ∨ r = e₂ ∨ r = -e₂ := by
  revert i j u v hij huv hiu hiv hju hjv
  decide

private theorem bareFieldAt_site_of_mem_support {x : Position} {v : Leg}
    (hv : v ∈ (bareFieldAt x).support) : v.1 = x := by
  by_contra h
  have hz : bareFieldAt x v = 0 := by
    simp only [bareFieldAt, Finsupp.finsetSum_apply, Finsupp.smul_apply]
    apply Finset.sum_eq_zero
    intro c _
    have hn : (x, c) ≠ v := fun he => h (congrArg Prod.fst he).symm
    rw [planeFieldAt, Finsupp.single_eq_of_ne' hn, smul_zero]
  exact (Finsupp.mem_support_iff.mp hv) hz

private theorem plaquette_fast_word_cases (a : ℝ) (x : Position)
    (M : PlaneGroupedMonomial 0)
    (hM : (⟨0, M⟩ : WeightedWord) ∈ contractFastWords 0 0
      (fun _ : Fin 1 => (⟨1, ⟨BareEndpoint.plaquette.activity a,
        fun i => bareFieldAt (x + plaquetteOffset i)⟩⟩ : WeightedWord))) :
    M.weight = 0 ∨ ∀ w : Fin 2 → Leg,
      (∀ i, w i ∈ (M.field i).support) →
      let r := (w 1).1 - (w 0).1
      r = e₁ ∨ r = -e₁ ∨ r = e₂ ∨ r = -e₂ := by
  classical
  unfold contractFastWords at hM
  obtain ⟨d, _, hd⟩ := List.mem_flatMap.mp hM
  obtain ⟨e, _, he⟩ := List.mem_filterMap.mp hd
  dsimp only at he
  split at he
  · cases he
  · rename_i hne
    have hword := Option.some.inj he
    have hd0 : d.val = 0 := congrArg Sigma.fst hword
    obtain ⟨d, hd⟩ := d
    dsimp at hd0
    subst d
    cases hword
    let degree : Fin 1 → ℕ := fun _ => 1
    let D : PlaneWickDatum 1 0 := ⟨degree, e, fun _ => (0, 0)⟩
    have hlen := selection_fast_length e
    change (planeInternalSlots D).length + 2 = 2 * (∑ _ : Fin 1, 2) at hlen
    rw [Fin.sum_univ_one] at hlen
    obtain ⟨u, v, hfast⟩ := List.length_eq_two.mp (show (planeInternalSlots D).length = 2 by omega)
    have hu : u ∉ Set.range e := (planeInternalSlots_mem D u).mp (by rw [hfast]; simp)
    have hv : v ∉ Set.range e := (planeInternalSlots_mem D v).mp (by rw [hfast]; simp)
    have huv : u ≠ v := by
      have hh := (planeSlots_nodup D.degree).filter
        (fun j => decide (j ∉ Set.range D.external))
      change (planeInternalSlots D).Nodup at hh
      simpa [hfast] using hh
    have hs {b c : PlaneSlot degree} (h : b.2 = c.2) : b = c := by
      obtain ⟨i, b⟩ := b
      obtain ⟨j, c⟩ := c
      have hi : i = j := Subsingleton.elim _ _
      subst j
      cases h
      rfl
    have hgeom := plaquette_complement_displacements u.2 v.2 (e 0).2 (e 1).2
      (fun h => huv (hs h)) (fun h => (by decide : (0 : Fin 2) ≠ 1) (e.injective (hs h)))
      (fun h => hu ⟨0, (hs h).symm⟩) (fun h => hu ⟨1, (hs h).symm⟩)
      (fun h => hv ⟨0, (hs h).symm⟩) (fun h => hv ⟨1, (hs h).symm⟩)
    rcases hgeom with hpar | hslow
    · left
      let F (b : PlaneSlot degree) := bareFieldAt (x + plaquetteOffset b.2)
      have hline : planeTopPhysicalLine (plaquetteOffset u.2 - plaquetteOffset v.2) = 0 := by
        rw [planeTopPhysicalLine_eq_chiral_pair]
        split_ifs <;> first | rfl | omega
      have hzero : planeGroupedConnectedPfaffian (dressedLine 0 0) Sigma.fst
          (planeInternalSlots D) F = 0 := by
        rw [hfast, groupedPfaffian_one_pair]
        dsimp only [F]
        rw [covariance_bareFieldAt, show (x + plaquetteOffset u.2) - (x + plaquetteOffset v.2) =
          plaquetteOffset u.2 - plaquetteOffset v.2 by abel, hline]
      change ((0 + 1).factorial : ℂ)⁻¹ * planeExternalSign D *
        planeGroupedConnectedPfaffian (dressedLine 0 0) Sigma.fst (planeInternalSlots D) F * _ = 0
      rw [hzero, mul_zero, zero_mul]
    · right
      intro w hw
      have hsite (i : Fin 2) : (w i).1 = x + plaquetteOffset (e i).2 :=
        bareFieldAt_site_of_mem_support (hw i)
      change _ = e₁ ∨ _ = -e₁ ∨ _ = e₂ ∨ _ = -e₂
      rw [hsite 0, hsite 1]
      have hr : x + plaquetteOffset (e 1).2 - (x + plaquetteOffset (e 0).2) =
          plaquetteOffset (e 1).2 - plaquetteOffset (e 0).2 := by abel
      rw [hr]
      exact hslow

private theorem plaquette_preparedWord_diagonal_zero (z : ℝ) (c : Fin 4) (p : Momentum)
    (M : WeightedWord)
    (hM : ∀ h : M.1 = 0,
      M.2.weight = 0 ∨ ∀ w : Fin 2 → Leg,
        (∀ i, w i ∈ ((h ▸ M.2 : PlaneGroupedMonomial 0).field i).support) →
        let r := (w 1).1 - (w 0).1
        r = e₁ ∨ r = -e₁ ∨ r = e₂ ∨ r = -e₂) :
    (prepareWord z M).symbol 0 (fun _ => c) ![-p, p] = 0 := by
  classical
  unfold TreeWords.symbol
  apply List.sum_eq_zero
  intro o ho
  obtain ⟨N, hN, rfl⟩ := List.mem_map.mp ho
  split
  · rename_i hd
    have hm : M.1 = 0 := (prepareWord_mem_degree hN).symm.trans hd
    obtain ⟨m, M⟩ := M
    change m = 0 at hm
    subst m
    rw [prepareWord] at hN
    obtain ⟨w, hw, hN⟩ := List.mem_flatMap.mp hN
    rw [Finset.mem_toList, Fintype.mem_piFinset] at hw
    change N ∈ [⟨0, ⟨_, quadraticRemainderWord w⟩⟩] at hN
    obtain rfl := List.mem_singleton.mp hN
    rcases hM rfl with hzero | hunit
    · simp [show M.weight = 0 from hzero]
    · change (_ : ℂ) * wordSymbol (quadraticRemainderWord w) (fun _ => c) ![-p, p] = 0
      rw [quadraticRemainder_diagonal_eq_relative, diagonalRemainderWave_zero_of_unit_displacement
        _ _ (hunit w hw), ite_self, mul_zero]
  · rfl

private theorem plaquette_topWords_diagonal_zero (a z : ℝ) (c : Fin 4) (p : Momentum)
    (v : ShellTree.Positions 0 ⟨0, fun _ => BareEndpoint.plaquette⟩) :
    let τ : ShellTree 0 := ⟨0, fun _ => BareEndpoint.plaquette⟩
    let s : ShellHistory 0 := fun _ => (bareCoordinate a, 0)
    TreeWords.symbol ((τ.words a 0 s 0 v).flatMap (prepareWord z)) 0 (fun _ => c) ![-p, p] = 0 := by
  classical
  intro τ s
  let W : WeightedWord := ⟨1, ⟨BareEndpoint.plaquette.activity a,
    fun i => bareFieldAt (0 + plaquetteOffset i)⟩⟩
  let T := contractFastWords 0 0 (fun _ : Fin 1 => W)
  let P := BareEndpoint.plaquette.words a 0 ++ T
  let children : Fin 1 → TreeWords := Fin.cases (BareEndpoint.plaquette.words a 0)
    (fun i => BareEndpoint.plaquette.words a (0 + (v.2 i).1))
  have hc : children = fun _ => [W] := by
    funext i
    rw [Fin.eq_zero i]
    rfl
  have ht : τ.words a 0 s 0 v = P := by
    change contractChildren 0 0 children = P
    rw [hc, contractChildren, contractFastChildren_singletons]
    rfl
  rw [ht]
  unfold TreeWords.symbol
  rw [list_sum_map_flatMap]
  apply List.sum_eq_zero
  intro o ho
  obtain ⟨M, hM, rfl⟩ := List.mem_map.mp ho
  change (prepareWord z M).symbol 0 (fun _ => c) ![-p, p] = 0
  apply plaquette_preparedWord_diagonal_zero
  intro hm
  rcases List.mem_append.mp hM with hbare | hfast
  · obtain rfl := List.mem_singleton.mp hbare
    exact ((by decide : (1 : ℕ) ≠ 0) hm).elim
  · obtain ⟨m, M⟩ := M
    change m = 0 at hm
    subst m
    exact plaquette_fast_word_cases a 0 M hfast

/-- The actual printed two-leg plaquette child at the first receiver has
zero prepared value on every inner packet. The top contraction supplies
the physical fast pair before the inherited fields are resolved. -/
theorem printedPreparedBarePlaquette_preparedQuadratic_pairing_zero
    (a z : ℝ) (q : Probe 1 2)
    (v : ShellTree.Positions 0 ⟨0, fun _ => BareEndpoint.plaquette⟩) :
    let τ : ShellTree 0 := ⟨0, fun _ => BareEndpoint.plaquette⟩
    let s : ShellHistory 0 := fun _ => (bareCoordinate a, 0)
    torusPairing q (TreeWords.symbol ((τ.words a 0 s 0 v).flatMap (prepareWord z)) 0 q.color) = 0 := by
  intro τ s
  by_cases hc : q.color 0 = q.color 1
  swap
  · exact mixed_inner_torusPairing_zero 0 q hc _
  let c := q.color 0
  have hcolor : q.color = fun _ => c := by
    funext i
    fin_cases i
    · rfl
    · exact hc.symm
  have hdiag (c' : Fin 4) : ∃ m : ℤ × ℤ, fermiPoint c' + fermiPoint c' = momentumShift m := by
    fin_cases c'
    · exact ⟨0, by simp [fermiPoint, momentumShift]⟩
    · exact ⟨(1, 0), by apply Prod.ext <;> simp [fermiPoint, momentumShift] <;> ring⟩
    · exact ⟨(1, 1), by apply Prod.ext <;> simp [fermiPoint, momentumShift] <;> ring⟩
    · exact ⟨(0, 1), by apply Prod.ext <;> simp [fermiPoint, momentumShift] <;> ring⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ × ℤ, (∑ i : Fin 2, fermiPoint (q.color i)) = momentumShift m := by
    rw [hcolor, Fin.sum_univ_two]
    exact hdiag c
  unfold torusPairing
  have h (p : FreeMomenta 1) :
      TreeWords.symbol ((τ.words a 0 s 0 v).flatMap (prepareWord z)) 0 q.color
        (torusConservingMomenta q.color p) *
        ∏ i, (q.packet i).density (torusConservingMomenta q.color p i) = 0 := by
    by_cases hp : p 0 ∈ allowedModes 1
    · obtain ⟨h₁, h₂⟩ := inner_allowedModes_abs_lt 0 hp
      have hz : (conservingMomenta p) 0 ∈ centralCell := by
        change -(∑ i, p i) ∈ centralCell
        rw [Fin.sum_univ_one]
        exact ⟨⟨by dsimp; linarith [(abs_lt.mp h₁).2, Real.pi_pos],
            by dsimp; linarith [(abs_lt.mp h₁).1, Real.pi_pos]⟩,
          ⟨by dsimp; linarith [(abs_lt.mp h₂).2, Real.pi_pos],
            by dsimp; linarith [(abs_lt.mp h₂).1, Real.pi_pos]⟩⟩
      have htuple : conservingMomenta p = ![-p 0, p 0] := by
        funext i
        fin_cases i <;> simp [conservingMomenta]
      rw [torusConservingMomenta_eq_of_mem hm hz, htuple]
      have hs : TreeWords.symbol ((τ.words a 0 s 0 v).flatMap (prepareWord z)) 0 q.color ![-p 0, p 0] = 0 := by
        rw [hcolor]
        exact plaquette_topWords_diagonal_zero a z c (p 0) v
      rw [hs, zero_mul]
    · have hz : (q.packet 1).density (p 0) = 0 := by
        by_contra h
        exact hp ((q.packet 1).supported h)
      rw [Finset.prod_eq_zero (Finset.mem_univ (1 : Fin 2)) hz, mul_zero]
  simp only [h, MeasureTheory.integral_zero, mul_zero]

/-- The complete printed placement sum in the quadratic plaquette
fibre is zero, also for a prescribed ratio different from the measured one. -/
theorem printedPreparedBarePlaquette_preparedQuadratic_chargeSum_zero
    (a z : ℝ) (q : Probe 1 2) :
    let τ : ShellTree 0 := ⟨0, fun _ => BareEndpoint.plaquette⟩
    let past : ShellHistory 0 := fun _ => (bareCoordinate a, 0)
    (∑ γ : Fin 2 → Fin 4, ∑' p : τ.Positions 0, torusPairing (preparedParentChargeProbe q γ)
      (TreeWords.symbol ((τ.words a 0 past 0 p).flatMap (prepareWord z)) 0 γ)) = 0 := by
  intro τ past
  apply Finset.sum_eq_zero
  intro γ _
  have h (p : τ.Positions 0) : torusPairing (preparedParentChargeProbe q γ)
      (TreeWords.symbol ((τ.words a 0 past 0 p).flatMap (prepareWord z)) 0 γ) = 0 :=
    printedPreparedBarePlaquette_preparedQuadratic_pairing_zero a z (preparedParentChargeProbe q γ) p
  simp only [h, tsum_zero]

end TiltedIsing.Impl.Reference.GMT17Printed
