-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeGeneratedTranslation
import TiltedIsing.Impl.Reference.GMT17NativeMomentumSeparation
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic

/-! # Conservation of momentum for generated finite quadratic kernels

Two labeled Fourier probes read the actual exterior coefficient. The
product of their physical translation characters must be one wherever
that coefficient is nonzero. On the inner support only diagonal flavor
can survive. -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock
open scoped BigOperators

private theorem character_add_position (p : ℝ × ℝ) (x y : Position) :
    positionCharacter p (x + y) = positionCharacter p x * positionCharacter p y := by
  unfold positionCharacter
  rw [← Complex.exp_add]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add]
  push_cast
  ring

private theorem character_add_momentum (p q : ℝ × ℝ) (x : Position) :
    positionCharacter (p + q) x = positionCharacter p x * positionCharacter q x := by
  unfold positionCharacter
  rw [← Complex.exp_add]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add]
  push_cast
  ring

private theorem character_neg_fermi (γ : Fin 4) (t : Position) :
    positionCharacter (-fermiPoint γ) t = fermiPhase γ t := by
  have h := character_add_momentum (fermiPoint γ) (-fermiPoint γ) t
  rw [add_neg_cancel] at h
  have hzero : positionCharacter (0 : ℝ × ℝ) t = 1 := by simp [positionCharacter]
  rw [hzero] at h
  have he : fermiPhase γ t * fermiPhase γ t = 1 := by rw [← pow_two, fermiPhase_sq]
  apply mul_left_cancel₀ (show fermiPhase γ t ≠ 0 from Complex.exp_ne_zero _)
  exact h.symm.trans he.symm

private noncomputable def probeVector {n : ℕ} (k l : Site n) (a b : Fin 4)
    (x : Position) (γ : Fin 4) : Gen 1 :=
  (if γ = a then positionCharacter (finiteModeMomentum k) x • Pi.single 0 1 else 0) +
    (if γ = b then positionCharacter (-finiteModeMomentum l) x • Pi.single 1 1 else 0)

private noncomputable def probeLinear (n : ℕ) (k l : Site n) (a b : Fin 4) :
    Gen (pairCount n) →ₗ[ℂ] Gen 1 :=
  (Pi.basisFun ℂ (Fin (4 * pairCount n))).constr ℂ fun i =>
    if hi : InPhiBlock i then
      let u := internalLeg n ⟨i.val + 2 * pairCount n, by unfold InPhiBlock at hi; omega⟩
      probeVector k l a b u.1 u.2
    else 0

private theorem probeLinear_field (n : ℕ) (k l : Site n) (a b : Fin 4)
    (x : Site n) (γ : Fin 4) :
    probeLinear n k l a b (Pi.single (fieldIndex x γ) 1) =
      probeVector k l a b (liftSite x) γ := by
  rw [probeLinear, ← Pi.basisFun_apply ℂ _ (fieldIndex x γ), Module.Basis.constr_basis,
    dite_eq_left (inPhi_fieldIndex n x γ)]
  change probeVector k l a b (internalLeg n (internalIndex n x γ)).1
    (internalLeg n (internalIndex n x γ)).2 = _
  rw [internalLeg_internalIndex]

private theorem probeLinear_majorana (n : ℕ) (k l : Site n) (a b : Fin 4)
    (x : Position) (γ : Fin 4) :
    probeLinear n k l a b (majoranaVector n x γ) = probeVector k l a b x γ := by
  let y := reduceSite n x
  let q : Position := (x.1 / (side n : ℤ), x.2 / (side n : ℤ))
  have hx : liftSite y + periodDisplacement n q = x := liftSite_reduce_add_period n x
  have hs : seamSign n x = windingSign q := by
    rw [← hx, seamSign_add_period, seamSign_lift, mul_one]
  have hs' := positionCharacter_finiteMode_period n (reflectMode n l) q
  rw [finiteModeMomentum_reflect] at hs'
  have hs₁ := positionCharacter_finiteMode_period n k q
  rw [majoranaVector, map_smul, probeLinear_field n k l a b, hs, ← hx,
    reduceSite_add_period, reduceSite_lift]
  change windingSign q • probeVector k l a b (liftSite y) γ = _
  unfold probeVector
  simp only [smul_add, character_add_position, hs₁, hs']
  split_ifs <;> simp only [smul_zero, smul_smul, mul_comm (windingSign q)]

private noncomputable def probePhase {n : ℕ} (k l : Site n) (a b : Fin 4)
    (t : Position) (i : Fin 4) : ℂ :=
  if i = 0 then fermiPhase a t * positionCharacter (finiteModeMomentum k) t
  else if i = 1 then fermiPhase b t * positionCharacter (-finiteModeMomentum l) t
  else 1

private theorem probe_intertwines (n : ℕ) (k l : Site n) (a b : Fin 4)
    (t : Position) (V : Alg (pairCount n)) :
    ExteriorAlgebra.map (probeLinear n k l a b) (translateSlow n t V) =
      torus (probePhase k l a b t) (ExteriorAlgebra.map (probeLinear n k l a b) V) := by
  have h : (ExteriorAlgebra.map (probeLinear n k l a b)).comp (translateSlow n t) =
      (torus (probePhase k l a b t)).comp (ExteriorAlgebra.map (probeLinear n k l a b)) := by
    apply ExteriorAlgebra.hom_ext
    refine (Pi.basisFun ℂ _).ext fun i => ?_
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
      ExteriorAlgebra.map_apply_ι, Pi.basisFun_apply, translateSlow]
    by_cases hi : InPhiBlock i
    · obtain ⟨x, γ, rfl⟩ := exists_fieldIndex_of_inPhi n i hi
      rw [← majoranaVector_lift, translateSlowGen_majoranaVector, map_smul,
        probeLinear_majorana, probeLinear_majorana]
      have hgen (u : Fin 4) :
          torus (m := 1) (probePhase k l a b t) (ExteriorAlgebra.ι ℂ (Pi.single u 1)) =
            probePhase k l a b t u • ExteriorAlgebra.ι ℂ (Pi.single u 1) :=
        torus_gen (m := 1) (probePhase k l a b t) u
      have h10 : (1 : Fin 4) ≠ 0 := by decide
      unfold probeVector
      split_ifs <;> simp_all only [map_add, map_zero, map_smul, hgen, probePhase,
        smul_add, smul_smul, smul_zero, character_add_position, add_zero, zero_add,
        h10, ite_true, ite_false, mul_comm, mul_left_comm, mul_assoc]
    · rw [translateSlowGen_single_internal n t hi, ← Pi.basisFun_apply ℂ _ i, probeLinear,
        Module.Basis.constr_basis, dite_eq_right hi]
      simp
  exact AlgHom.congr_fun h V

/-- The coefficient of the ordered two probes with momenta k and −l.
Both generators are distinct even if the input colors agree. -/
noncomputable def twoModeQuadratic (n : ℕ) (V : Alg (pairCount n))
    (k l : Site n) (a b : Fin 4) : ℂ :=
  (basis 1).repr (ExteriorAlgebra.map (probeLinear n k l a b) V) {0, 1}

private theorem twoMode_character_of_invariant (n : ℕ) (V : Alg (pairCount n))
    (k l : Site n) (a b : Fin 4) (t : Position)
    (hV : translateSlow n t V = V) (h : twoModeQuadratic n V k l a b ≠ 0) :
    positionCharacter (finiteModeMomentum k + fermiPoint a -
      (finiteModeMomentum l + fermiPoint b)) t = 1 := by
  have ht := probe_intertwines n k l a b t V
  rw [hV] at ht
  have hs := congrArg (fun W : Alg 1 => (basis 1).repr W ({0, 1} : Finset (Fin 4))) ht
  rw [repr_torus] at hs
  change twoModeQuadratic n V k l a b =
    (∏ i ∈ ({0, 1} : Finset (Fin 4)), probePhase k l a b t i) * twoModeQuadratic n V k l a b at hs
  have hp : (∏ i ∈ ({0, 1} : Finset (Fin 4)), probePhase k l a b t i) = 1 :=
    mul_right_cancel₀ h (hs.symm.trans (one_mul _).symm)
  rw [Finset.prod_insert (by decide), Finset.prod_singleton] at hp
  have h10 : (1 : Fin 4) ≠ 0 := by decide
  simpa only [probePhase, ite_true, h10, ite_false, sub_eq_add_neg, neg_add,
    character_add_momentum, character_neg_fermi, fermiPhase, mul_assoc, mul_comm, mul_left_comm]
    using hp

/-- The conservation law in (6.17) for every nonzero two-mode
coefficient of the actual generated potential on antiperiodic momenta. -/
theorem finitePotential_quadratic_conservation (n j : ℕ) (v : ℝ)
    (k l : Site n) (a b : Fin 4)
    (h : twoModeQuadratic n (finitePotential n v j) k l a b ≠ 0) :
    ∃ m : Position, finiteModeMomentum k + fermiPoint a =
      finiteModeMomentum l + fermiPoint b + momentumShift m := by
  let d := finiteModeMomentum k + fermiPoint a - (finiteModeMomentum l + fermiPoint b)
  have h₁ : positionCharacter d e₁ = 1 :=
    twoMode_character_of_invariant n _ k l a b e₁ (finitePotential_translate n j v e₁) h
  have h₂ : positionCharacter d e₂ = 1 :=
    twoMode_character_of_invariant n _ k l a b e₂ (finitePotential_translate n j v e₂) h
  have hx : Complex.exp ((d.1 : ℂ) * Complex.I) = 1 := by
    simpa [positionCharacter, e₁] using h₁
  have hy : Complex.exp ((d.2 : ℂ) * Complex.I) = 1 := by
    simpa [positionCharacter, e₂] using h₂
  obtain ⟨m₁, hm₁⟩ := Complex.exp_eq_one_iff.mp hx
  obtain ⟨m₂, hm₂⟩ := Complex.exp_eq_one_iff.mp hy
  have hshift (x : ℝ) (m : ℤ) (hm : (x : ℂ) * Complex.I =
      m * (2 * (Real.pi : ℂ) * Complex.I)) : x = 2 * Real.pi * (m : ℝ) := by
    have hh := congrArg Complex.im hm
    norm_num [Complex.mul_im, Complex.mul_re] at hh
    linear_combination hh
  have hd : d = momentumShift (m₁, m₂) := Prod.ext (hshift _ _ hm₁) (hshift _ _ hm₂)
  refine ⟨(m₁, m₂), ?_⟩
  calc
    _ = d + (finiteModeMomentum l + fermiPoint b) := by simp [d]
    _ = _ := by rw [hd, add_comm]

private theorem finiteMode_mem_cell (n : ℕ) (k : Site n) :
    |(finiteModeMomentum k).1| ≤ Real.pi ∧ |(finiteModeMomentum k).2| ≤ Real.pi := by
  have ha (a : ZMod (side n)) :
      |2 * Real.pi / side n * (a.val + (1 / 2 : ℝ)) - Real.pi| ≤ Real.pi := by
    have hL : 0 < (side n : ℝ) := by exact_mod_cast NeZero.pos (side n)
    have hA : (a.val : ℝ) + 1 / 2 ≤ side n := by
      have hlt := ZMod.val_lt a
      have h : (a.val : ℝ) + 1 ≤ side n := by exact_mod_cast Nat.succ_le_iff.mpr hlt
      linarith
    have hp : 0 ≤ 2 * Real.pi / side n := by positivity
    have hright := mul_le_mul_of_nonneg_left hA hp
    rw [div_mul_cancel₀ _ hL.ne'] at hright
    have hleft : 0 ≤ 2 * Real.pi / side n * (a.val + (1 / 2 : ℝ)) := by positivity
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨ha k.1, ha k.2⟩

/-- Mixed-flavor quadratic coefficients vanish on the slow support of
each generated potential. The conservation delta follows from the step. -/
theorem finitePotential_quadratic_mixed_eq_zero (n j : ℕ) (v : ℝ)
    (k l : Site n) (a b : Fin 4) (hab : a ≠ b)
    (hk : cutoff (j + 1) (finiteModeMomentum k) ≠ 0)
    (hl : cutoff (j + 1) (finiteModeMomentum l) ≠ 0) :
    twoModeQuadratic n (finitePotential n v (j + 1)) k l a b = 0 := by
  by_contra h
  obtain ⟨m, hm⟩ := finitePotential_quadratic_conservation n (j + 1) v k l a b h
  exact hab (quadratic_flavor_eq_of_conservation j a b
    (finiteMode_mem_cell n k) (finiteMode_mem_cell n l) hk hl m hm)

end TiltedIsing.Impl.Reference.GMT17Native
