-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickBranchFactors
public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickSchwartzRouting
public import TiltedIsing.Impl.RG.JetKernelSymbolPermutation
import TiltedIsing.Impl.RG.CoefficientRgReferenceWickRoutedSymbols
import all TiltedIsing.Impl.RG.CoefficientRgReferenceVertexSymbols
import Mathlib.Tactic.LinearCombination

/-! # Factorization of the sourced branch into incoming words -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- Offsets for a labelled source belong to the same vertex as its
allocated field word. The routed field test and the source offset
test therefore factor over precisely the original incoming words.
Each child symbol sums over all of its derivative labels and offsets. -/
theorem routeB_routedSourcedVertexProduct_eq_symbols
    {r N m : ℕ} (d : Fin r → ℕ) (π : (Σ v : Fin r, Fin (d v + 2)) ≃ Fin N)
    (X : Fin r → Type*) (K : (v : Fin r) → X v → ℂ)
    (hK : ∀ v, Summable (fun x => ‖K v x‖))
    (pos : (v : Fin r) → X v → Fin (d v + 2) → ℤ × ℤ)
    (jet : (v : Fin r) → X v → Fin (d v + 2) → JetMultiIndex)
    (α : Fin N → Fin 4) (q : Fin N → ℝ × ℝ)
    (owner : Fin m → Fin r) (η : Fin m → ReferenceSamplingPlane)
    (offset : (l : Fin m) → X (owner l) → Fin 2 → ℤ) :
    let slot (v : Fin r) (l : Fin (d v + 2)) := π ⟨v, l⟩
    let x (y : (v : Fin r) → X v) (l : Fin N) := pos (π.symm l).1 (y _) (π.symm l).2
    let a (y : (v : Fin r) → X v) (l : Fin N) := jet (π.symm l).1 (y _) (π.symm l).2
    (∑' y : (v : Fin r) → X v, (∏ v, K v (y v)) *
      (jetSymbolPhase α q (x y) * jetWordMultiplier α (a y) q) *
      ∏ l, Complex.exp (referenceLatticeFourierPairing (η l) (offset l (y (owner l))))) =
      ∏ v, ∑' z : X v, K v z *
        (jetSymbolPhase (α ∘ slot v) (q ∘ slot v) (pos v z) *
          jetWordMultiplier (α ∘ slot v) (jet v z) (q ∘ slot v)) *
        ∏ l : {l : Fin m // owner l = v},
          Complex.exp (referenceLatticeFourierPairing (η l) (offset l (l.property.symm ▸ z))) := by
  intro slot x a
  let F (v : Fin r) (z : X v) := K v z *
    (jetSymbolPhase (α ∘ slot v) (q ∘ slot v) (pos v z) *
      jetWordMultiplier (α ∘ slot v) (jet v z) (q ∘ slot v)) *
    ∏ l : {l : Fin m // owner l = v},
      Complex.exp (referenceLatticeFourierPairing (η l) (offset l (l.property.symm ▸ z)))
  have hF (v : Fin r) : Summable (fun z => ‖F v z‖) := by
    let B := ∑ z : Fin (d v + 2) → JetMultiIndex, ‖jetWordMultiplier (α ∘ slot v) z (q ∘ slot v)‖
    apply ((hK v).mul_right B).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro z
    simp only [F, norm_mul, norm_prod, referenceLatticeFourierPairing_exp_norm,
      Finset.prod_const_one, mul_one]
    have hp : ‖jetSymbolPhase (α ∘ slot v) (q ∘ slot v) (pos v z)‖ = 1 := by
      simp [jetSymbolPhase, Complex.norm_exp]
    rw [hp, one_mul]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun t => ‖jetWordMultiplier (α ∘ slot v) t (q ∘ slot v)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ (jet v z)))
      (norm_nonneg _)
  refine (tsum_congr fun y => ?_).trans (reference_tsum_fin_prod X F hF)
  have hSource :
      (∏ l, Complex.exp (referenceLatticeFourierPairing (η l) (offset l (y (owner l))))) =
      ∏ v, ∏ l : {l : Fin m // owner l = v},
        Complex.exp (referenceLatticeFourierPairing (η l) (offset l (l.property.symm ▸ y v))) := by
    rw [← Fintype.prod_fiberwise owner
      (fun l => Complex.exp (referenceLatticeFourierPairing (η l) (offset l (y (owner l)))))]
    apply Finset.prod_congr rfl
    intro v _
    apply Finset.prod_congr rfl
    rintro ⟨l, hl⟩ _
    subst v
    rfl
  rw [hSource, jetRoutedWord_product_eq_vertexFactors d π α q
    (fun v => jet v (y v)) (fun v => pos v (y v))]
  simp only [F, slot, Finset.prod_mul_distrib]

/-- A sourced reciprocal branch is the product of the routed normalized
shells and the pinned incoming symbols. Absorbing the derivatives into
the incoming words keeps the original Wick permutation on the matched
lines and leaves the source offsets attached to their allocated owners. -/
theorem routeB_sourcedWickBranch_eq_vertexSymbols
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) (hz : ‖z j‖ < 1)
    {r q n m : ℕ} (d : Fin r → ℕ)
    (π : (Σ v : Fin r, Fin (d v + 2)) ≃ Fin (q + q + n))
    (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2)
    (α : Fin n → Fin 4) (u : Fin n → ℝ × ℝ) (p : Fin q → ReferenceSamplingPlane)
    (X : Fin r → Type*) (K : (v : Fin r) → X v → ℂ)
    (hK : ∀ v, Summable (fun x => ‖K v x‖))
    (pos : (v : Fin r) → X v → Fin (d v + 2) → ℤ × ℤ)
    (jet : (v : Fin r) → X v → Fin (d v + 2) → JetMultiIndex)
    (owner : Fin m → Fin r) (η : Fin m → ReferenceSamplingPlane)
    (offset : (l : Fin m) → X (owner l) → Fin 2 → ℤ) :
    let slot (v : Fin r) (l : Fin (d v + 2)) := π ⟨v, l⟩
    let x (y : (v : Fin r) → X v) (l : Fin (q + q + n)) := pos (π.symm l).1 (y _) (π.symm l).2
    let a (y : (v : Fin r) → X v) (l : Fin (q + q + n)) := jet (π.symm l).1 (y _) (π.symm l).2
    let black (e : Fin q) := Fin.castAdd n (Fin.castAdd q (σ e))
    let white (e : Fin q) := Fin.castAdd n (Fin.natAdd q e)
    let ret (i : Fin n) := Fin.natAdd (q + q) i
    let β := Fin.append (Fin.append (fun e => jetBlackLabel (w (σ.symm e)))
      (fun e => jetWhiteLabel (w e))) α
    let t := referenceWickAngularMomentum ∘ p
    let ℓ := Fin.append (Fin.append (t ∘ σ.symm) t) u
    let D' := referenceLatticeOriented D
    let hdet := coefficientRgReferenceOrientedDet_pos D
    let f y e := (coefficientRgComplexReferenceWickGraphLine D' hdet z (some (0 : Fin 1))
      none j (referenceLatticeOrientedFlavor D (w e)) (a y (black e)) (a y (white e)) hz).propagator.spectrum
      (D'.cutoffConvention hdet)
    (∑' y : (v : Fin r) → X v, (∏ v, K v (y v)) *
      (jetSymbolPhase α u (x y ∘ ret) * jetWordMultiplier α (a y ∘ ret) u) *
      (∏ l, Complex.exp (referenceLatticeFourierPairing (η l) (offset l (y (owner l))))) *
      ∏ e, Complex.exp (referenceLatticeFourierPairing (p e)
        ![(x y (black e) - x y (white e)).1, (x y (black e) - x y (white e)).2]) * f y e (p e)) =
      (∏ e, criticalComplexShells D z true j (w e) (t e)) *
        ∏ v, ∑' y : X v, K v y *
          (jetSymbolPhase (β ∘ slot v) (ℓ ∘ slot v) (pos v y) *
            jetWordMultiplier (β ∘ slot v) (jet v y) (ℓ ∘ slot v)) *
          ∏ l : {l : Fin m // owner l = v},
            Complex.exp (referenceLatticeFourierPairing (η l) (offset l (l.property.symm ▸ y))) := by
  intro slot x a black white ret β t ℓ D' hdet f
  let shell := ∏ e, criticalComplexShells D z true j (w e) (t e)
  let H (y : (v : Fin r) → X v) := (∏ v, K v (y v)) *
    (jetSymbolPhase β ℓ (x y) * jetWordMultiplier β (a y) ℓ) *
    ∏ l, Complex.exp (referenceLatticeFourierPairing (η l) (offset l (y (owner l))))
  calc
    _ = ∑' y, H y * shell := by
      apply tsum_congr
      intro y
      have h := coefficientRgReferenceWickBranchFactors D z j hz σ w α u p (a y) (x y)
      dsimp only [H, shell]
      linear_combination ((∏ v, K v (y v)) *
        ∏ l, Complex.exp (referenceLatticeFourierPairing (η l) (offset l (y (owner l))))) * h
    _ = shell * (∑' y, H y) := by rw [tsum_mul_right, mul_comm]
    _ = _ := congrArg (shell * ·)
      (routeB_routedSourcedVertexProduct_eq_symbols d π X K hK pos jet β ℓ owner η offset)

end TiltedIsing.Impl.RG
