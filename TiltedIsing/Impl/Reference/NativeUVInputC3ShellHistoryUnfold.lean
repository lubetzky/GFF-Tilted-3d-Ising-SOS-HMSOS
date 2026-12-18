-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellHistoryTest
public import TiltedIsing.Impl.Reference.NativeUVInputC3MixedHistoryIntegrability

/-! # Unfolding the actual tested native history after root pinning -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- All selected lines in the actual native history may be replaced by
their planar kernels by extending the rooted translations to the plane.
The residual determinant and the signed retained test still use the torus. -/
theorem nativeUVC3ShellHistoryTest_rooted_unfold
    {b q n d : ℕ} (a : GaussianOccurrenceFamily (Fin (b+1)) (q+q+n))
    (ha : ∀ v, Even (a.words v).length) (hn : Even n)
    (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hside : 1 ≤ L)
    (M h : ℕ) (hM : h+1 ≤ M) (root : Fin (b+1))
    (χ ψ : Fin q → Bool) (f g : Fin (b+1) → ℕ)
    (pick : Fin (q+q+n) ≃ Σ i, Fin (f i)) (owner_place : ∀ k, a.owner k = (pick k).1)
    (j : Fin n ⊕ Fin 0) (F : ((Fin n ⊕ Fin 0) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (K : ℝ) (hK : ∀ u, ‖F u‖ ≤ K)
    (pos : ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) :
    let S := H.1.val
    let hist := H.2.val
    let I := {i : Fin (b+1) // i ≠ root}
    let v (k : Fin (q+q+n)) := pos (pick k).1 (.inl (pick k).2)
    let x (i : Fin q) := v (Fin.castAdd n (Fin.castAdd q i))
    let y (i : Fin q) := v (Fin.castAdd n (Fin.natAdd q i))
    let out := Sum.elim (fun i : Fin n => v (Fin.natAdd (q+q) i)) Fin.elim0
    let ZT (z : I → ReferenceUVSquareTorus L) (i : Fin (b+1)) :=
      referenceUV_squareCellLift L (if hi : i ≠ root then z ⟨i, hi⟩ else 0)
    let ZP (z : I → ℝ × ℝ) (i : Fin (b+1)) := if hi : i ≠ root then z ⟨i, hi⟩ else 0
    let A z i := x i + ZP z (a.blackVertex i)
    let B z i := y i + ZP z (a.whiteVertex i)
    let own := Sum.elim (fun i : Fin n => a.owner (Fin.natAdd (q+q) i)) Fin.elim0
    let O z i := out i + ZP z (own i)
    let R z := nativeUVC3ShellOccurrenceCovariance L hL (h+1 : ℕ) M χ ψ (A z) (B z)
    let P z := referenceUV_bandOccurrenceCovariance (fun ω u =>
      shellInverseFourierInterpolation (nativeUVC3ShellPropagator (h+1 : ℕ) ω) (-u)) χ ψ (A z) (B z)
    let s := (a.wickSign * (contractionHistorySign hist : ℂ)) *
      (monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ n e)
    (∫ z : I → ReferenceUVSquareTorus L,
      nativeUVC3ShellHistoryTest a e u S hist L hL M (h+1 : ℕ) χ ψ f g pick Fin.elim0 j F
        (fun i k => pos i k + ZT z i) ∂Measure.pi (fun _ : I => (volume : Measure (ReferenceUVSquareTorus L)))) =
      s * ∫ z, nativeUVC3TestedMixedHistory a S hist L j F (O z) (P z) (R z) := by
  classical
  intro S hist I v x y out ZT ZP A B own O R P s
  let xt (z : I → ReferenceUVSquareTorus L) i := x i + ZT z (a.blackVertex i)
  let yt (z : I → ReferenceUVSquareTorus L) i := y i + ZT z (a.whiteVertex i)
  let ot (z : I → ReferenceUVSquareTorus L) i := out i + ZT z (own i)
  let Rt z := nativeUVC3ShellOccurrenceCovariance L hL (h+1 : ℕ) M χ ψ (xt z) (yt z)
  let src : Fin 0 → Σ i, Fin (g i) := Fin.elim0
  have he (z : I → ReferenceUVSquareTorus L) :
      nativeUVC3ShellHistoryTest a e u S hist L hL M (h+1 : ℕ) χ ψ f g pick Fin.elim0 j F
        (fun i k => pos i k + ZT z i) =
        s * nativeUVC3TestedMixedHistory a S hist L j F (ot z) (Rt z) (Rt z) := by
    rw [nativeUVC3ShellHistoryTest_add a e u S hist L hL M (h+1 : ℕ) χ ψ f g pick Fin.elim0 j F
      owner_place pos (ZT z)]
    have ho : (Sum.elim (fun i : Fin n => v (Fin.natAdd (q+q) i))
          (fun i : Fin 0 => pos (src i).1 (.inr (src i).2))) = out := by
      funext i
      cases i with
      | inl i => rfl
      | inr i => exact Fin.elim0 i
    have hown : (Sum.elim (fun i : Fin n => a.owner (Fin.natAdd (q+q) i))
          (fun i : Fin 0 => (src i).1)) = own := by
      funext i
      cases i with
      | inl i => rfl
      | inr i => exact Fin.elim0 i
    simp only [v] at ho
    rw [ho, hown]
    simp only [nativeUVC3TestedMixedHistory, referenceUV_markedDensity, Matrix.submatrix_id_id,
      map_smul, smul_eq_mul, s, ot, Rt, xt, yt, x, y, v]
    ring
  simp_rw [he, integral_const_mul]
  refine congrArg (s * ·) ?_
  have hS := nativeUVC3MixedHistory_integral_of_bounded a ha hn H L hL hside M h hM root χ ψ
    x y j F hF K hK out
  have hZT (z : I → ReferenceUVSquareTorus L) (i : Fin (b+1)) :
      ZT z i = ZP (fun l => referenceUV_squareCellLift L (z l)) i := by
    by_cases hi : i = root <;> simp [ZT, ZP, hi, referenceUV_squareCellLift_zero]
  simpa only [Rt, ot, xt, yt, hZT] using hS

end TiltedIsing.Impl.Reference
