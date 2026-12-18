-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticConjugateVertex
import all TiltedIsing.Impl.Reference.C3QuarticConjugateVertex
import all TiltedIsing.Impl.Reference.GMT17PureLocalInversion
import Mathlib.Tactic

/-! # Real quartic and scalar kinetic probes from the discrete symmetries -/

public section

namespace TiltedIsing.Impl.Reference

open TwoBlock GMT20Parameters

private theorem sortedQuartic_basis {m : ℕ} {a b : Fin m} (hab : a < b) :
    basis m {phiIdx a false, phiIdx a true, phiIdx b false, phiIdx b true} =
      gen (phiIdx a false) * gen (phiIdx a true) * gen (phiIdx b false) * gen (phiIdx b true) := by
  have hmid : phiIdx a true < phiIdx b false := by
    change 2*a.val+1 < 2*b.val+0
    omega
  exact basis_quad (phiIdx_false_lt_true a) hmid (phiIdx_false_lt_true b)

private theorem signedModeMap_quarticExchange_coord {m : ℕ}
    (e : Equiv.Perm (Fin m)) (V : Alg m) {a b : Fin m} (hab : a < b)
    (ha : e a = b) (hb : e b = a) :
    let S : Finset (Fin (4*m)) := {phiIdx a false, phiIdx a true, phiIdx b false, phiIdx b true}
    (basis m).coord S (signedModeMap e V) = (basis m).coord S V := by
  classical
  intro S
  have hS : S.map (signedModeIndex e).toEmbedding = S := by
    simp only [S, Finset.map_insert, Finset.map_singleton, Equiv.toEmbedding_apply]
    have hf (p : Bool) : signedModeIndex e (phiIdx a p) = phiIdx b p := by
      change signedModeIndex e (fieldIndex (false,a,p)) = fieldIndex (false,b,p)
      rw [signedModeIndex_fieldIndex, ha]
    have hg (p : Bool) : signedModeIndex e (phiIdx b p) = phiIdx a p := by
      change signedModeIndex e (fieldIndex (false,b,p)) = fieldIndex (false,a,p)
      rw [signedModeIndex_fieldIndex, hb]
    simp only [hf, hg]
    ext i
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hBasis : signedModeMap e (basis m S) = basis m S := by
    change signedModeMap e (basis m
      {phiIdx a false, phiIdx a true, phiIdx b false, phiIdx b true}) = _
    rw [sortedQuartic_basis hab]
    have hφ (x : Fin m) (p : Bool) :
        signedModeMap e (gen (phiIdx x p)) =
          (if p then (-1 : ℂ) else 1) • gen (phiIdx (e x) p) := signedModeMap_phi e x p
    simp only [map_mul, hφ, ha, hb, Bool.false_eq_true, ite_false, ite_true, one_smul,
      neg_smul, mul_neg, neg_mul, neg_neg]
    exact swap_phi_pairs _ _ _ _
  have hlin : ((basis m).coord S).comp (signedModeMap e).toLinearMap = (basis m).coord S := by
    apply (basis m).ext
    intro U
    by_cases h : U = S
    · rw [h]
      exact congrArg ((basis m).coord S) hBasis
    · obtain ⟨z,hz⟩ := signedModeMap_basis e U
      have hm : U.map (signedModeIndex e).toEmbedding ≠ S := fun he =>
        h (Finset.map_injective _ (he.trans hS.symm))
      simp [hz, Module.Basis.coord_apply, Ne.symm h, Ne.symm hm]
  exact LinearMap.congr_fun hlin V

private theorem conjugateModes_quarticExchange_coord {m : ℕ}
    (e : Equiv.Perm (Fin m)) (V : Alg m) {a b : Fin m} (hab : a ≠ b)
    (ha : e a = b) (hb : e b = a) :
    let S : Finset (Fin (4*m)) := {phiIdx a false, phiIdx a true, phiIdx b false, phiIdx b true}
    (basis m).coord S (packet7C3ConjugateModes e V) = star ((basis m).coord S V) := by
  intro S
  change (basis m).coord S (signedModeMap e (packet7C3ConjugateAlg m V)) = _
  have hs : (basis m).coord S (signedModeMap e (packet7C3ConjugateAlg m V)) =
      (basis m).coord S (packet7C3ConjugateAlg m V) := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact signedModeMap_quarticExchange_coord e _ h ha hb
    · have hS : S = {phiIdx b false, phiIdx b true, phiIdx a false, phiIdx a true} := by
        ext i
        simp only [S, Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [hS]
      exact signedModeMap_quarticExchange_coord e _ h hb ha
  rw [hs, packet7C3ConjugateAlg_coord]

/-- Chirality exchange fixes the four-index support of the native quartic
probe, with a positive exterior sign. -/
theorem packet7C3QuarticKernel_conjugateExchange (c L : ℝ) (V : Alg (irDim c L)) :
    let e := packet7C3ModeRelabel (Equiv.refl _) (fun _ => Iff.rfl) packet7C3ExchangeChirality
    quarticKernel c L (packet7C3ConjugateModes e V) = star (quarticKernel c L V) := by
  classical
  intro e
  unfold quarticKernel
  split_ifs with hn
  · let a := irEquiv c L (⟨(0,0),hn⟩,1)
    let b := irEquiv c L (⟨(0,0),hn⟩,-1)
    have hab : a ≠ b := fun h => (by norm_num : (1 : ℤˣ) ≠ -1)
      (congrArg Prod.snd ((irEquiv c L).injective h))
    have ha : e a = b := packet7C3ModeRelabel_apply _ _ _ _ _
    have hb : e b = a := by
      calc
        e b = irEquiv c L (⟨(0,0),hn⟩,-(-1 : ℤˣ)) :=
          packet7C3ModeRelabel_apply (Equiv.refl _) (fun _ => Iff.rfl) packet7C3ExchangeChirality
            ⟨(0,0),hn⟩ (-1)
        _ = a := congrArg (irEquiv c L) (Prod.ext rfl (neg_neg (1 : ℤˣ)))
    have h := conjugateModes_quarticExchange_coord e V hab ha hb
    simp only [map_mul (starRingEnd ℂ), map_pow (starRingEnd ℂ), Complex.star_def, Complex.conj_ofReal]
    exact congrArg (((L : ℂ)^6) * ·) h
  · simp

private theorem twoPointKernel_conjugateReflect {c L : ℝ} (hc : 0 < c) (hL : 0 < L)
    (V : Alg (irDim c L)) (n : ℤ × ℤ) (w : ℤˣ) :
    let e := packet7C3ModeRelabel packet7C3ReflectEquiv
      (fun _ => packet7C3ReflectMode_mem_irModes hc hL) (Equiv.refl ℤˣ)
    twoPointKernel c L (packet7C3ConjugateModes e V) (packet7C3ReflectEquiv n) w =
      -star (twoPointKernel c L V n w) := by
  classical
  intro e
  by_cases hn : n ∈ irModes c L
  · have hr : packet7C3ReflectEquiv n ∈ irModes c L :=
      (packet7C3ReflectMode_mem_irModes hc hL).2 hn
    unfold twoPointKernel
    rw [dite_eq_left hn, dite_eq_left hr]
    have h := packet7C3ConjugateModes_pairCoeff e (irEquiv c L (⟨n,hn⟩,w)) V
    rw [show e (irEquiv c L (⟨n,hn⟩,w)) =
      irEquiv c L (⟨packet7C3ReflectEquiv n,hr⟩,w) from packet7C3ModeRelabel_apply _ _ _ _ _] at h
    simp only [h, map_mul (starRingEnd ℂ), map_pow (starRingEnd ℂ), Complex.star_def, Complex.conj_ofReal, mul_neg]
  · have hnr : packet7C3ReflectEquiv n ∉ irModes c L :=
      fun h => hn ((packet7C3ReflectMode_mem_irModes hc hL).1 h)
    simp [twoPointKernel, hn, hnr]

/-- Reflection exchanges the top and bottom corners of the kinetic
finite-difference probe. Its momentum sign cancels the field sign. -/
theorem packet7C3FiniteGradTwo_conjugateReflect {c L : ℝ} (hc : 0 < c) (hL : 0 < L)
    (V : Alg (irDim c L)) (w : ℤˣ) :
    let e := packet7C3ModeRelabel packet7C3ReflectEquiv
      (fun _ => packet7C3ReflectMode_mem_irModes hc hL) (Equiv.refl ℤˣ)
    ((finiteLocalValues c L (packet7C3ConjugateModes e V)).grad w).2 =
      star (((finiteLocalValues c L V).grad w).2) := by
  intro e
  have h (n : ℤ × ℤ) : twoPointKernel c L (packet7C3ConjugateModes e V)
      (packet7C3ReflectEquiv n) w = -star (twoPointKernel c L V n w) :=
    twoPointKernel_conjugateReflect hc hL V n w
  have h₀ := h (0,0)
  have h₁ := h (-1,0)
  have h₂ := h (0,-1)
  have h₃ := h (-1,-1)
  rw [show packet7C3ReflectEquiv (0,0) = (0,-1) by rfl] at h₀
  rw [show packet7C3ReflectEquiv (-1,0) = (-1,-1) by rfl] at h₁
  rw [show packet7C3ReflectEquiv (0,-1) = (0,0) by norm_num [packet7C3ReflectEquiv,
    Function.Involutive.toPerm, packet7C3ReflectMode]] at h₂
  rw [show packet7C3ReflectEquiv (-1,-1) = (-1,0) by norm_num [packet7C3ReflectEquiv,
    Function.Involutive.toPerm, packet7C3ReflectMode]] at h₃
  dsimp only [finiteLocalValues]
  rw [h₀, h₁, h₂, h₃]
  simp only [star_mul, star_div₀, star_sub, star_add, Complex.star_def, Complex.conj_ofReal, map_ofNat]
  ring

end TiltedIsing.Impl.Reference
