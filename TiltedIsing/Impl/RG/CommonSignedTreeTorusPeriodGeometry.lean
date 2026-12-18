-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusGrid
public import TiltedIsing.Impl.RG.TorusFatTransformationAreaBridge
import all TiltedIsing.Impl.RG.TorusFatTransformationLocality
import TiltedIsing.Impl.RG.TorusFirstStepImageSelectedLines
import Mathlib.Tactic

/-! # Direct periods in the physical Fourier coordinates -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge

private theorem physicalPeriodVector_mem (B : RGPeriodBasis) (m n : ℤ) :
    rgPeriodVector B m n ∈ rgPeriodLattice B := by
  have h₀ : (B.a, B.c) ∈ rgPeriodLattice B := AddSubgroup.subset_closure ⟨0, by simp⟩
  have h₁ : (B.b, B.d) ∈ rgPeriodLattice B := AddSubgroup.subset_closure ⟨1, by simp⟩
  have h := (rgPeriodLattice B).add_mem ((rgPeriodLattice B).zsmul_mem h₀ m)
    ((rgPeriodLattice B).zsmul_mem h₁ n)
  exact h

private def physicalPeriodHom (B : RGPeriodBasis) : (ℤ × ℤ) →+ rgPeriodLattice B where
  toFun z := ⟨rgPeriodVector B z.1 z.2, physicalPeriodVector_mem B z.1 z.2⟩
  map_zero' := Subtype.ext (by ext <;> simp [rgPeriodVector])
  map_add' u v := Subtype.ext (by
    change rgPeriodVector B (u.1+v.1) (u.2+v.2) =
      rgPeriodVector B u.1 u.2 + rgPeriodVector B v.1 v.2
    ext <;> simp only [rgPeriodVector, Prod.fst_add, Prod.snd_add] <;> ring)

private theorem physicalPeriodHom_bijective (B : RGPeriodBasis) :
    Function.Bijective (physicalPeriodHom B) := by
  constructor
  · intro u v he
    have hcol (z : ℤ × ℤ) : rgTorusPeriodEquiv B (rgIntegerDisplacement z) =
        rgIntegerDisplacement ((physicalPeriodHom B z).val) := by
      change ((z.1 : ℝ) * B.a + (z.2 : ℝ) * B.b, (z.1 : ℝ) * B.c + (z.2 : ℝ) * B.d) =
        (((z.1 * B.a + z.2 * B.b : ℤ) : ℝ), ((z.1 * B.c + z.2 * B.d : ℤ) : ℝ))
      push_cast
      rfl
    have hh := congrArg (fun z => rgIntegerDisplacement (Subtype.val z)) he
    rw [← hcol u, ← hcol v] at hh
    have h := (rgTorusPeriodEquiv B).injective hh
    have hx : (u.1 : ℝ) = (v.1 : ℝ) := congrArg Prod.fst h
    have hy : (u.2 : ℝ) = (v.2 : ℝ) := congrArg Prod.snd h
    exact Prod.ext (by exact_mod_cast hx) (by exact_mod_cast hy)
  · intro v
    obtain ⟨m,n,he⟩ := rgPeriodLattice_mem_integerCoordinates B v.val v.property
    exact ⟨(m,n), Subtype.ext he.symm⟩

/-- The direct integer periods occur in the actual physical character
lattice. The same change of coordinates extends to its real period map. -/
noncomputable def physicalTorusPeriodBasis (T : RGTorusShape) :
    InfraredTorusPeriodBasis (torusFirstStepModePeriodLattice T) where
  period := (AddEquiv.ofBijective (physicalPeriodHom T.basis) (physicalPeriodHom_bijective T.basis)).trans
    (torusFirstStep_periodModeEquiv T)
  linear := (rgTorusPeriodEquiv T.basis).trans ((LinearEquiv.refl ℝ ℝ).prodCongr (LinearEquiv.neg ℝ))
  integral z := by
    change ((z.1 : ℝ) * T.basis.a + (z.2 : ℝ) * T.basis.b,
      -((z.1 : ℝ) * T.basis.c + (z.2 : ℝ) * T.basis.d)) =
      (((z.1*T.basis.a + z.2*T.basis.b : ℤ) : ℝ), ((-(z.1*T.basis.c + z.2*T.basis.d) : ℤ) : ℝ))
    push_cast
    rfl

/-- The normalized forward period matrix costs at most its Frobenius
norm in the Euclidean coordinates used by the shell. -/
private theorem physicalPeriod_frobenius (a b c d : ℝ) (x : ℝ × ℝ) :
    momentumNorm (a*x.1+b*x.2,c*x.1+d*x.2) ≤ rgMatrixFrobenius a b c d * momentumNorm x := by
  have hN := momentumNorm_nonneg x
  have hF : 0 ≤ rgMatrixFrobenius a b c d := Real.sqrt_nonneg _
  apply (sq_le_sq₀ (momentumNorm_nonneg _) (mul_nonneg hF hN)).mp
  rw [mul_pow]
  unfold momentumNorm rgMatrixFrobenius
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  nlinarith [sq_nonneg (a*x.2-b*x.1), sq_nonneg (c*x.2-d*x.1)]

/-- The shape bound on an admitted physical torus supplies both period
bounds needed by reciprocal counting and short-lift winding. -/
theorem physicalTorusPeriodBounds (T : RGTorusShape) (H : ℝ) (hH : 0 < H)
    (hT : rgTorusShapeNorm T ≤ H) :
    let P := physicalTorusPeriodBasis T
    let N : ℝ := (T.scale : ℕ)
    (∀ x, momentumNorm (P.linear x) ≤ H * N * momentumNorm x) ∧
    (∀ x, H⁻¹ * N * momentumNorm x ≤ momentumNorm (P.linear x)) := by
  intro P N
  let B := T.basis
  have hN : 0 < N := by
    change (0 : ℝ) < ((T.scale : ℕ) : ℝ)
    exact_mod_cast T.scale.property
  let F := rgMatrixFrobenius (B.a/N) (B.b/N) (B.c/N) (B.d/N)
  let I := rgMatrixFrobenius (N*B.i₁₁) (N*B.i₁₂) (N*B.i₂₁) (N*B.i₂₂)
  have hF : F ≤ H := (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hT
  have hI : I ≤ H := (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hT
  have hscale (q : ℝ × ℝ) : momentumNorm (N • q) = N * momentumNorm q :=
    momentumNorm_scale q N hN
  have hforward (x : ℝ × ℝ) :
      P.linear x = N • ((B.a/N)*x.1 + (B.b/N)*x.2, -((B.c/N)*x.1+(B.d/N)*x.2)) := by
    change (x.1 * B.a + x.2 * B.b, -(x.1 * B.c + x.2 * B.d)) = _
    ext <;> change _ = N * _ <;> field_simp <;> ring
  have hinv (x : ℝ × ℝ) :
      N • P.linear.symm x = ((N*B.i₁₁)*x.1+(N*B.i₁₂)*(-x.2),
        (N*B.i₂₁)*x.1+(N*B.i₂₂)*(-x.2)) := by
    ext <;> dsimp [P, physicalTorusPeriodBasis, rgTorusPeriodEquiv, torusCutCoordinates, B] <;> ring
  constructor
  · intro x
    rw [hforward, hscale]
    have he : ∀ (a b : ℝ), momentumNorm (a,-b) = momentumNorm (a,b) := by
      intro a b
      simp [momentumNorm]
    rw [he]
    calc
      _ ≤ N * (F * momentumNorm x) := mul_le_mul_of_nonneg_left
        (physicalPeriod_frobenius _ _ _ _ x) hN.le
      _ ≤ N * (H * momentumNorm x) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hF (momentumNorm_nonneg x)) hN.le
      _ = _ := by ring
  · intro x
    have h := physicalPeriod_frobenius (N*B.i₁₁) (N*B.i₁₂) (N*B.i₂₁) (N*B.i₂₂)
      ((P.linear x).1,-(P.linear x).2)
    have he (y : ℝ × ℝ) : momentumNorm (y.1,-y.2) = momentumNorm y := by simp [momentumNorm]
    simp only [he] at h
    rw [← hinv, P.linear.symm_apply_apply, hscale] at h
    have h' := h.trans (mul_le_mul_of_nonneg_right hI (momentumNorm_nonneg _))
    apply le_of_mul_le_mul_left _ hH
    calc
      H * (H⁻¹ * N * momentumNorm x) = N * momentumNorm x := by
        rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hH.ne', one_mul]
      _ ≤ H * momentumNorm (P.linear x) := h'

end TiltedIsing.Impl.RG.Packet3

