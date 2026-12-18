-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFAssembledLog
public import TiltedIsing.Impl.RG.JetKernelOneStepNormalizedContraction
import Mathlib.Tactic

/-! # Canonical selected contractions on a finite spatial section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

/-- Exterior antisymmetrization preserves the polynomial obtained by summing a
complete ordered kernel over the finite positions and labels. This applies
also to the empty retained word. -/
theorem vacuumPlanarSpatial_alternatingPolynomial_eq
    {L X : Type*} [Fintype L] [Fintype X] {n d : ℕ}
    (F : (Fin n → L) → (Fin n → X) → ℂ) (v : L × X → GeneratorSpace d) :
    (∑ a, ∑ x, jetKernelOneStepAlternating F a x •
      ExteriorAlgebra.ιMulti ℂ n (fun j => v (a j, x j))) =
      ∑ a, ∑ x, F a x • ExteriorAlgebra.ιMulti ℂ n (fun j => v (a j, x j)) := by
  classical
  let w (a : Fin n → L) (x : Fin n → X) :=
    ExteriorAlgebra.ιMulti ℂ n (fun j => v (a j, x j))
  let Z a x := F a x • w a x
  have hw (σ : Equiv.Perm (Fin n)) (a : Fin n → L) (x : Fin n → X) :
      w (a ∘ σ) (x ∘ σ) = (σ.sign : ℂ) • w a x := by
    rw [Int.cast_smul_eq_zsmul]
    exact (ExteriorAlgebra.ιMulti ℂ n).map_perm (fun j => v (a j, x j)) σ
  have hterm (σ : Equiv.Perm (Fin n)) (a : Fin n → L) (x : Fin n → X) :
      ((σ.sign : ℂ) * F (a ∘ σ) (x ∘ σ)) • w a x = Z (a ∘ σ) (x ∘ σ) := by
    unfold Z
    rw [hw, smul_smul]
    exact congrArg (fun c : ℂ => c • w a x) (mul_comm _ _)
  have hx (σ : Equiv.Perm (Fin n)) (a : Fin n → L) :
      (∑ x, Z (a ∘ σ) (x ∘ σ)) = ∑ x, Z (a ∘ σ) x :=
    (Equiv.arrowCongr σ.symm (Equiv.refl X)).sum_comp _
  have ha (σ : Equiv.Perm (Fin n)) :
      (∑ a, ∑ x, Z (a ∘ σ) x) = ∑ a, ∑ x, Z a x :=
    (Equiv.arrowCongr σ.symm (Equiv.refl L)).sum_comp (fun a => ∑ x, Z a x)
  change (∑ a, ∑ x, jetKernelOneStepAlternating F a x • w a x) = ∑ a, ∑ x, Z a x
  simp only [jetKernelOneStepAlternating, ← smul_smul, Finset.sum_smul, hterm, ← Finset.smul_sum]
  have hs :
      (∑ a, ∑ x, ∑ σ : Equiv.Perm (Fin n), Z (a ∘ σ) (x ∘ σ)) =
        ∑ σ : Equiv.Perm (Fin n), ∑ a, ∑ x, Z a x := by
    calc
      _ = ∑ a, ∑ σ : Equiv.Perm (Fin n), ∑ x, Z (a ∘ σ) (x ∘ σ) :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ σ : Equiv.Perm (Fin n), ∑ a, ∑ x, Z (a ∘ σ) (x ∘ σ) := Finset.sum_comm
      _ = _ := by simp_rw [hx, ha]
  rw [hs, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀, one_smul]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

/-- One finite BBF color selection, with the original input factorials,
is the polynomial of the canonical alternating output row with its
retained factorial. This is the positive-degree canonical datum. -/
theorem vacuumPlanarSpatial_canonicalDatum_polynomial
    {r m d : ℕ} {L X : Type*} [Fintype L] [Fintype X]
    (a : JetKernelOneStepColorDatum (r + 1))
    (C : Matrix (Fin m) (Fin m) ℂ) (b w : L × X → Fin m)
    (v : L × X → GeneratorSpace d)
    (K : (i : Fin (r + 1)) → (Fin (a.family.words i).length → L) →
      (Fin (a.family.words i).length → X) → ℂ) :
    let slot := jetKernelOneStepInputEnum (fun i => a.degree i + 2)
    let role := jetKernelOneStepInputRole a.selection
      (fun i j => jetKernelOneStepColorRepresentative (a.color i j))
    let c := (∏ i, (((a.family.words i).length.factorial : ℕ) : ℂ))⁻¹
    let f := jetKernelOneStepAlternatingContraction a.family (fun l z => C (b l) (w z)) K
    c • (∑ y : (i : Fin (r+1)) → Fin (a.degree i + 2) → L × X,
      let coord := fun k => y (slot.symm k).1 (slot.symm k).2
      (∏ i, K i (fun j => (y i (Fin.cast (a.length i) j)).1)
          (fun j => (y i (Fin.cast (a.length i) j)).2)) •
        finiteVolumeBBFChoicePolynomial C (jetKernelOneStepInputFamily (fun i => a.degree i + 2))
          role a.balanced (b ∘ coord) (w ∘ coord) (v ∘ coord)) =
      (a.external.factorial : ℂ)⁻¹ •
        (∑ α : Fin a.external → L, ∑ x : Fin a.external → X,
          f α x • ExteriorAlgebra.ιMulti ℂ a.external (fun j => v (α j, x j))) := by
  intro slot role c f
  rw [a.sum_choicePolynomial_eq_contraction C b w v K]
  let g : L × X → L × X → ℂ := fun l z => C (b l) (w z)
  let Q : (Fin a.external → L) → (Fin a.external → X) → ℂ :=
    jetKernelOneStepContraction a.family g K
  let P : (Fin a.external → L) → (Fin a.external → X) → ℂ :=
    jetKernelOneStepNormalizedContraction a.family g K
  let W (R : (Fin a.external → L) → (Fin a.external → X) → ℂ) :=
    ∑ α, ∑ x, R α x • ExteriorAlgebra.ιMulti ℂ a.external (fun j => v (α j, x j))
  let fac : ℂ := a.external.factorial
  change c • W Q = fac⁻¹ • W (jetKernelOneStepAlternating P)
  have hAlt : W (jetKernelOneStepAlternating P) = W P :=
    vacuumPlanarSpatial_alternatingPolynomial_eq P v
  have hP (α : Fin a.external → L) (x : Fin a.external → X) :
      P α x = (fac * c) * Q α x := by
    simp only [P, Q, fac, c, jetKernelOneStepNormalizedContraction,
      jetKernelOneStepDatumNormalization, div_eq_mul_inv]
    rfl
  have hW : W P = (fac * c) • W Q := by
    simp only [W, hP, ← smul_smul, ← Finset.smul_sum]
  have hfac : fac ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  calc
    c • W Q = fac⁻¹ • ((fac * c) • W Q) := by
      rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ hfac, one_mul]
    _ = fac⁻¹ • W P := congrArg (fun Z : Algebra d => fac⁻¹ • Z) hW.symm
    _ = fac⁻¹ • W (jetKernelOneStepAlternating P) :=
      congrArg (fun Z : Algebra d => fac⁻¹ • Z) hAlt.symm

end TiltedIsing.Impl.RG.Packet3

