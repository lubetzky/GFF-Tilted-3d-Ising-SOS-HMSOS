-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBranchPairingAddresses
public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedPreparedFourierTest
import all TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBranchPairingIntegral
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchor
import all TiltedIsing.Impl.Reference.GMT17PrintedTopAnchoring
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondParentPoint
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshBinaryStarts
import Mathlib.Tactic

/-! # Routed Fourier products of a fixed unary pairing -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native MeasureTheory

private theorem unary_fermiPoint_pair (c : Fin 4) :
    fermiPoint c + fermiPoint c = momentumShift
      (if c = 0 then (0, 0) else if c = 1 then (1, 0) else if c = 2 then (1, 1) else (0, 1)) := by
  fin_cases c <;> simp [fermiPoint, momentumShift, Prod.ext_iff] <;> ring

private theorem unary_momentumShift_sum {ι : Type*} [Fintype ι] (m : ι → Position) :
    (∑ i, momentumShift (m i)) = momentumShift (∑ i, m i) := by
  apply Prod.ext <;> simp [momentumShift, Prod.fst_sum, Prod.snd_sum, Int.cast_sum, Finset.mul_sum]

private theorem unary_fermi_sum_add {n l m : ℕ}
    (e : (Fin m × Fin 2 ⊕ Fin (l + 1)) ≃ Fin (n + 1))
    (γ : Fin l.succ → Fin 4) (c : Fin m → Fin 4) :
    let color (i : Fin (n + 1)) := Sum.elim (fun u : Fin m × Fin 2 => c u.1) γ (e.symm i)
    ∃ u : Position, (∑ i, fermiPoint (color i)) = (∑ i, fermiPoint (γ i)) + momentumShift u := by
  intro color
  let h (u : Fin m × Fin 2 ⊕ Fin (l + 1)) := fermiPoint (Sum.elim (fun v => c v.1) γ u)
  have hs : (∑ i, fermiPoint (color i)) = ∑ u, h u := e.symm.sum_comp h
  rw [hs]
  simp only [h, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr,
    Fin.sum_univ_two, unary_fermiPoint_pair, unary_momentumShift_sum]
  exact ⟨_, add_comm _ _⟩

/-- The Fourier packet density of each unary fast line occupies one
integration variable, independently of the endpoint location. Its two
legs have opposite momenta and the same color, so they add only a
reciprocal Fermi shift to the outgoing conservation equation. -/
theorem printedUnaryPairing_fourierProduct {n l m J : ℕ}
    (hJ : 1 ≤ J) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (e : (Fin m × Fin 2 ⊕ Fin (l + 1)) ≃ Fin (n + 1))
    (γ : Fin (l + 1) → Fin 4) (q : FreeMomenta l) (c : Fin m → Fin 4)
    (hq : ∀ i, torusConservingMomenta γ q i ∈ allowedModes J) (sign : ℂ) :
    let color (i : Fin (n + 1)) := Sum.elim (fun u : Fin m × Fin 2 => c u.1) γ (e.symm i)
    let k := torusConservingMomenta γ q
    ∃ (K : FreeMomenta m → FreeMomenta n) (g : FreeMomenta m → ℂ),
      Measurable K ∧ Integrable g ∧
      (∀ p, g p ≠ 0 → ∀ i, torusConservingMomenta color (K p) i ∈ allowedModes J) ∧
      ∀ (x : Fin (n + 1) → Position),
        ((∏ t, dressedLine J z (x (e (.inl (t, 0))), c t) (x (e (.inl (t, 1))), c t)) *
          ∏ i, positionCharacter (-(k i)) (x (e (.inr i)))) * sign =
        ∫ p, (∏ i, positionCharacter (-(torusConservingMomenta color (K p) i)) (x i)) * g p := by
  classical
  intro color k
  let B : ℂ := (((2 * Real.pi : ℝ) : ℂ) ^ 2)⁻¹
  let packet (t : Fin m) := printedPreparedFastPacket J hJ z hz (c t)
  let A (p : FreeMomenta m) (u : Fin m × Fin 2 ⊕ Fin (l + 1)) :=
    Sum.elim (fun t : Fin m × Fin 2 => if t.2 = 0 then p t.1 else -p t.1) k u
  let full (p : FreeMomenta m) (i : Fin (n + 1)) := A p (e.symm i)
  let K (p : FreeMomenta m) (i : Fin n) := full p i.succ
  let g (p : FreeMomenta m) := (∏ t, B * (packet t).density (p t)) * sign
  have hg : Integrable g := by
    refine (Integrable.fintype_prod (f := fun t p => B * (packet t).density p) ?_).mul_const sign
    intro t
    have hzero (p : Momentum) : positionCharacter (-p) (0 : Position) = 1 := by
      simp [positionCharacter]
    simpa only [hzero, one_mul] using
      ((packet t).integrable_inverseFourier 0).const_mul B
  have hK : Measurable K := by
    apply Measurable.of_eval
    intro i
    change Measurable (fun p => A p (e.symm i.succ))
    rcases e.symm i.succ with ⟨t, f⟩ | i
    · by_cases hf : f = 0
      · simpa only [A, Sum.elim_inl, hf, ite_true] using (measurable_pi_apply t : Measurable fun p : FreeMomenta m => p t)
      · simp only [A, Sum.elim_inl, hf, ite_false]
        fun_prop
    · exact measurable_const
  have hFull (p : FreeMomenta m) (hp : g p ≠ 0) : ∀ i, full p i ∈ allowedModes J := by
    have hPacket (t : Fin m) : p t ∈ allowedModes J := by
      apply (packet t).supported
      intro h0
      have hprod : (∏ t, B * (packet t).density (p t)) = 0 :=
        Finset.prod_eq_zero (f := fun t => B * (packet t).density (p t))
          (Finset.mem_univ t) (by rw [h0, mul_zero])
      exact hp (by simp only [g, hprod, zero_mul])
    intro i
    change A p (e.symm i) ∈ allowedModes J
    rcases e.symm i with ⟨t, f⟩ | i
    · change (if f = 0 then p t else -p t) ∈ allowedModes J
      split_ifs
      · exact hPacket t
      · exact positive_allowedModes_neg hJ (hPacket t)
    · exact hq i
  have hEq (p : FreeMomenta m) (hp : g p ≠ 0) : torusConservingMomenta color (K p) = full p := by
    have hsum : (∑ i, full p i) = ∑ i, k i := by
      change (∑ i, A p (e.symm i)) = _
      rw [e.symm.sum_comp (A p)]
      simp [A, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two]
    obtain ⟨u, hu⟩ := unary_fermi_sum_add e γ c
    let R := (∑ i, fermiPoint (γ i)) - ∑ i, q i
    obtain ⟨v, hv⟩ := wrapMomentum_residual R
    change R - wrapMomentum R = momentumShift v at hv
    have hs : (∑ i, k i) = wrapMomentum R + ∑ i, q i := by
      simp only [k, torusConservingMomenta, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, R]
    have h0 : (∑ i, fermiPoint (color i)) - ∑ i, K p i =
        full p 0 + momentumShift (v + u) := by
      rw [hu, show (∑ i, K p i) = (∑ i, k i) - full p 0 from by
        rw [← hsum, Fin.sum_univ_succ]; dsimp only [K]; abel,
        hs, show momentumShift (v + u) = momentumShift v + momentumShift u from by
          apply Prod.ext <;> simp [momentumShift, Int.cast_add, mul_add],
        ← hv]
      dsimp only [R]
      abel
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    change wrapMomentum ((∑ i, fermiPoint (color i)) - ∑ i, K p i) = full p 0
    have ⟨h₁, h₂⟩ := allowedModes_abs_lt J (hFull p hp 0)
    have hCell : full p 0 ∈ centralCell := by
      have hπ := Real.pi_pos
      obtain ⟨h₁L, h₁R⟩ := abs_lt.mp h₁
      obtain ⟨h₂L, h₂R⟩ := abs_lt.mp h₂
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    rw [h0, wrapMomentum_add_shift, wrapMomentum_eq_of_mem hCell]
  refine ⟨K, g, hK, hg, fun p hp i => by rw [hEq p hp]; exact hFull p hp i, fun x => ?_⟩
  have hProd (p : FreeMomenta m) :
      (∏ i, positionCharacter (-(full p i)) (x i)) =
        (∏ t, positionCharacter (-(p t)) (x (e (.inl (t, 0))) - x (e (.inl (t, 1))))) *
          ∏ i, positionCharacter (-(k i)) (x (e (.inr i))) := by
    rw [← e.prod_comp (fun i => positionCharacter (-(full p i)) (x i)), Fintype.prod_sum_type,
      Fintype.prod_prod_type]
    simp only [full, Equiv.symm_apply_apply, A, Sum.elim_inl, Sum.elim_inr, Fin.prod_univ_two,
      ite_true, ite_eq_right (by decide : (1 : Fin 2) ≠ 0), neg_neg]
    congr 1
    exact Finset.prod_congr rfl fun _ _ => by
      rw [sub_eq_add_neg, preparedParent_positionCharacter_add_site]
      congr 1
      simp [positionCharacter]
  let G (t : Fin m) (p : Momentum) := positionCharacter (-p)
    (x (e (.inl (t, 0))) - x (e (.inl (t, 1)))) * (B * (packet t).density p)
  let slow := ∏ i, positionCharacter (-(k i)) (x (e (.inr i)))
  have hInt : (∫ p, (∏ i, positionCharacter (-(torusConservingMomenta color (K p) i)) (x i)) * g p) =
      ∫ p : FreeMomenta m, (∏ t, G t (p t)) * (slow * sign) := by
    apply integral_congr_ae
    refine ae_of_all _ fun p => ?_
    change (∏ i, positionCharacter (-(torusConservingMomenta color (K p) i)) (x i)) * g p =
      (∏ t, G t (p t)) * (slow * sign)
    by_cases hp : g p = 0
    · have hzero :
          ((∏ t, positionCharacter (-(p t))
              (x (e (.inl (t, 0))) - x (e (.inl (t, 1))))) * slow) * g p =
            (∏ t, G t (p t)) * (slow * sign) := by
        simp only [G, g, Finset.prod_mul_distrib]
        ring
      rw [← hzero, hp, mul_zero, mul_zero]
    · rw [hEq p hp, hProd]
      simp only [G, g, Finset.prod_mul_distrib, slow]
      ring
  rw [hInt, integral_mul_const, integral_fintype_prod_volume_eq_prod]
  rw [mul_assoc]
  apply congrArg (· * (slow * sign))
  apply Finset.prod_congr rfl
  intro t _
  rw [dressedLine, ← printedPreparedFastPacket_at J hJ z hz]
  simp only [packetAt, G, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun p => by ring

/-- The unary pairing product is a finite sum of conserving Fourier
maps, one for every common color on the two ends of each fast line. -/
theorem printedUnaryPairing_point_fourierMaps {n l m J : ℕ}
    (hJ : 1 ≤ J) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (e : (Fin m × Fin 2 ⊕ Fin (l + 1)) ≃ Fin (n + 1))
    (γ : Fin (l + 1) → Fin 4) (q : FreeMomenta l)
    (hq : ∀ i, torusConservingMomenta γ q i ∈ allowedModes J) (sign : ℂ) :
    let color (c : Fin m → Fin 4) (i : Fin (n + 1)) :=
      Sum.elim (fun u : Fin m × Fin 2 => c u.1) γ (e.symm i)
    let k := torusConservingMomenta γ q
    ∃ (K : (Fin m → Fin 4) → FreeMomenta m → FreeMomenta n)
      (g : (Fin m → Fin 4) → FreeMomenta m → ℂ)
      (hK : ∀ c, Measurable (K c)) (hg : ∀ c, Integrable (g c)),
      (∀ c p, g c p ≠ 0 → ∀ i, torusConservingMomenta (color c) (K c p) i ∈ allowedModes J) ∧
      ∀ u : Fin (n + 1) → Leg,
        ((∏ t, dressedLine J z (u (e (.inl (t, 0)))) (u (e (.inl (t, 1))))) *
          ∏ i, fieldSymbol (γ i) (k i) (planeFieldAt (u (e (.inr i))))) * sign =
        ∑ c : Fin m → Fin 4, (printedBranchFourierResponse volume (color c)
          (torusConservingMomenta (color c) ∘ K c)
          ((printedBranchConservingTuple_measurable (color c)).comp (hK c))
          (g c) (hg c)) (planeFieldAt ∘ u) := by
  classical
  intro color k
  choose K g hK hg hSupp hValue using fun c : Fin m → Fin 4 =>
    printedUnaryPairing_fourierProduct hJ z hz e γ q c hq sign
  refine ⟨K, g, hK, hg, hSupp, fun u => ?_⟩
  let a (t : Fin m) := (u (e (.inl (t, 0)))).2
  let val (c : Fin m → Fin 4) := (printedBranchFourierResponse volume (color c)
    (torusConservingMomenta (color c) ∘ K c)
    ((printedBranchConservingTuple_measurable (color c)).comp (hK c)) (g c) (hg c))
      (planeFieldAt ∘ u)
  have hZero (c : Fin m → Fin 4) (i : Fin (n + 1)) (h : (u i).2 ≠ color c i) :
      val c = 0 := by
    simp only [val, printedBranchFourierResponse_apply, Function.comp_apply, fieldSymbol_point]
    have hprod (p : FreeMomenta m) : (∏ i, if (u i).2 = color c i then
        positionCharacter (-(torusConservingMomenta (color c) (K c p) i)) (u i).1 else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right h)
    simp only [hprod, zero_mul, integral_zero]
  change _ = ∑ c, val c
  rw [Finset.sum_eq_single a (fun b _ hb => ?_) (fun h => False.elim (h (Finset.mem_univ a)))]
  swap
  · obtain ⟨t, ht⟩ := Function.ne_iff.mp hb
    apply hZero b (e (.inl (t, 0)))
    simpa only [color, Equiv.symm_apply_apply, Sum.elim_inl, a] using (Ne.symm ht)
  by_cases hColor : ∀ i, (u i).2 = color a i
  · have hPair (t : Fin m) :
        dressedLine J z (u (e (.inl (t, 0)))) (u (e (.inl (t, 1)))) =
          dressedLine J z ((u (e (.inl (t, 0)))).1, a t) ((u (e (.inl (t, 1)))).1, a t) := by
      have hl := hColor (e (.inl (t, 0)))
      have hr := hColor (e (.inl (t, 1)))
      simp only [color, Equiv.symm_apply_apply, Sum.elim_inl] at hl hr
      exact congrArg₂ (dressedLine J z) (Prod.ext rfl hl) (Prod.ext rfl hr)
    have hSlow (i : Fin (l + 1)) : (u (e (.inr i))).2 = γ i := by
      simpa [color] using hColor (e (.inr i))
    simp only [hPair, fieldSymbol_point, hSlow, ite_true]
    rw [hValue a (fun i => (u i).1)]
    simp only [val, printedBranchFourierResponse_apply]
    simp only [Function.comp_apply, fieldSymbol_point, hColor, ite_true]
    rfl
  · obtain ⟨i, hi⟩ := not_forall.mp hColor
    rw [hZero a i hi]
    obtain ⟨i, rfl⟩ := e.surjective i
    rcases i with ⟨t, f⟩ | i
    · have hr : (u (e (.inl (t, 1)))).2 ≠ a t := by
        fin_cases f
        · exact False.elim (hi (by simp [color, a]))
        · simpa [color] using hi
      have hz : dressedLine J z (u (e (.inl (t, 0)))) (u (e (.inl (t, 1)))) = 0 := by
        simp [dressedLine, planeCovariance, a, Ne.symm hr]
      rw [Finset.prod_eq_zero (Finset.mem_univ t) hz, zero_mul, zero_mul]
    · have hh : (u (e (.inr i))).2 ≠ γ i := by simpa [color] using hi
      have hz : fieldSymbol (γ i) (k i) (planeFieldAt (u (e (.inr i)))) = 0 := by
        simp only [fieldSymbol_point, ite_eq_right hh]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero, zero_mul]

end TiltedIsing.Impl.Reference.GMT17Printed
