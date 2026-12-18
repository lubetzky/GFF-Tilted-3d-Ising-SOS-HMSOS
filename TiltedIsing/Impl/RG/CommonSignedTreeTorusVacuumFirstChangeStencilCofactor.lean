-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeBorderPressure
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeCofactor
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeCofactor
import TiltedIsing.Impl.RG.ForestFormulaTensor
import Mathlib.Tactic

/-! # Pressure estimate on the integrated hard-mixed cofactor -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Matrix MeasureTheory
open scoped InnerProductSpace TensorProduct

/-- The actual hard-mixed cofactor retains the full patch determinant
when the complete left stencil has a small Gram remainder from the
mixed plane and quotient deltas. The extra border costs exactly the
selected lines and the marked pair. This estimate applies also when
the marked minor is singular. -/
theorem shellResidualMarkedColumn_mul_patchDet_le_of_leftStencil
    {V H X Y : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    [DecidableEq X] [DecidableEq Y] [Nonempty X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {q n : ℕ} (S : Finset (ForestPair V)) (b w : Fin q → V)
    (h : ContractionHistory q S.toList.length) (hn : n+1 = q-S.toList.length)
    (i j : Fin (n+1)) (C P A : Matrix (Fin q) (Fin q) ℂ)
    (hA : ∀ a k, A a k ≠ 0 → b a = b k)
    (keep : Fin q → Bool)
    (hkeep : ∀ k : Fin (n+1), keep (contractionResidualWhite h (k.cast hn)) = decide (k < j))
    (x y : Fin q → X) (π : X → Y) (a c : Fin q → ℂ)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hc : ∀ k, ‖c k‖ ≤ 1)
    (U W : Fin q → H) {B : ℝ} (hB : ∀ k, (∑ a, ‖A a k‖) ≤ B)
    (hGram : ∀ i k, (A * Matrix.of (fun i k => if keep k then P i k else C i k)) i k =
      a i * (if (if keep k then decide (x i = y k) else decide (π (x i) = π (y k))) then 1 else 0) * c k +
      ⟪U i,W k⟫_ℂ) :
    ‖shellResidualMarkedColumn S b w h C P (j.cast hn) (Pi.single (i.cast hn) 1)‖ * ‖A.det‖ ≤
      ((∏ i, (1+‖U i‖)) * ∏ k, (1+‖W k‖)) *
        Real.exp ((B+1) * (q-n : ℕ)) * (4 : ℝ)^(q-n) := by
  classical
  let e := finCongr hn
  let g := forestEdgeSetGraph (fun a : ForestPair V => a.1.1) (fun a : ForestPair V => a.1.2) S
  let p := forestEdgeParameters (fun a : ForestPair V => a.1.1) (fun a : ForestPair V => a.1.2) S
  let cube := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
  let _ : IsFiniteMeasure (volume.restrict cube) := ⟨by simp [cube, Real.volume_Icc_pi]⟩
  let mixed : Matrix (Fin q) (Fin q) ℂ := fun a k => if keep k then P a k else C a k
  let rows : Fin n ↪ Fin q :=
    (Fin.succAboveEmb i).trans (e.toEmbedding.trans (contractionResidualBlack h))
  let cols : Fin n ↪ Fin q :=
    (Fin.succAboveEmb j).trans (e.toEmbedding.trans (contractionResidualWhite h))
  let f (t : S → ℝ) := ((shellFirstResidualColumn (wickResidualMatrix S b w C t h)
    (wickResidualMatrix S b w P t h) (e j)).updateCol (e j)
      (fun a => wickResidualMatrix S b w
        (fun _ _ => (Pi.single (e i) (1 : ℂ) : Fin (q-S.toList.length) → ℂ) a) t h a (e j))).det
  let budget := ((∏ a, (1+‖U a‖)) * ∏ k, (1+‖W k‖)) *
    Real.exp ((B+1) * (q-n : ℕ)) * (4 : ℝ)^(q-n)
  have hPoint (t : S → ℝ) : ‖f t‖ * ‖A.det‖ ≤ budget := by
    let ρ (a k : Fin q) : ℂ := forestInterpolation g (p t) (b a) (w k)
    let M : Matrix (Fin q) (Fin q) ℂ := fun a k => ρ a k * mixed a k
    let L := (wickResidualMatrix S b w C t h).submatrix e e
    let R := (wickResidualMatrix S b w P t h).submatrix e e
    let z := ρ (contractionResidualBlack h (e i)) (contractionResidualWhite h (e j))
    have hdet : f t =
        ((shellFirstResidualColumn L R j).updateCol j (Pi.single i z)).det := by
      unfold f
      rw [← det_submatrix_equiv_self e]
      congr 1
      ext a k
      have he (l : Fin (n+1)) : e l = l.cast hn := rfl
      by_cases hk : k = j
      · subst k
        by_cases ha : a = i
        · subst a
          simp [Matrix.submatrix_apply, wickResidualMatrix, z, ρ, g, p]
        · have ha' : e a ≠ e i := fun E => ha (e.injective E)
          simp [Matrix.submatrix_apply, wickResidualMatrix, Pi.single_eq_of_ne ha,
            Pi.single_eq_of_ne ha']
      · have hk' : e k ≠ e j := fun E => hk (e.injective E)
        simp [Matrix.submatrix_apply, hk, L, R,
          shellFirstResidualColumn, he, Fin.cast_lt_cast, Fin.cast_inj]
    let mixResidual : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
      fun a k => if k < j then R a k else L a k
    have hminor : mixResidual.submatrix i.succAbove j.succAbove = M.submatrix rows cols := by
      ext a k
      change (if j.succAbove k < j then ρ (rows a) (cols k) * P (rows a) (cols k)
        else ρ (rows a) (cols k) * C (rows a) (cols k)) =
        ρ (rows a) (cols k) * (if keep (cols k) then P (rows a) (cols k) else C (rows a) (cols k))
      have hk : keep (cols k) = decide (j.succAbove k < j) := hkeep (j.succAbove k)
      rw [hk]
      by_cases hlt : j.succAbove k < j <;> simp [hlt]
    rw [hdet, vacuumFirstChange_markedColumn_norm_eq_minor]
    change ‖z‖ * ‖(mixResidual.submatrix i.succAbove j.succAbove).det‖ * ‖A.det‖ ≤ budget
    rw [hminor, mul_assoc]
    have hz : ‖z‖ ≤ 1 := by
      obtain ⟨v, hv, hnorm⟩ := forestInterpolation_exists_complex_unit_gram g (p t)
      unfold z ρ
      rw [← hv]
      exact (norm_inner_le_norm _ _).trans_eq (by rw [hnorm, hnorm, one_mul])
    let rowEq := complementEquivOfEmbedding rows
    let colEq := complementEquivOfEmbedding cols
    obtain ⟨v,hv,hvNorm⟩ := forestInterpolation_tensor_gram (H := H) g (p t)
    have hPatched (i k : Fin q) : (A * M) i k =
        a i * (if (if keep k then decide (x i = y k) else decide (π (x i) = π (y k)))
          then (forestInterpolation g (p t) (b i) (w k) : ℂ) else 0) * c k +
        ⟪U i ⊗ₜ[ℂ] v (b i),W k ⊗ₜ[ℂ] v (w k)⟫_ℂ := by
      have he := congrArg (fun D : Matrix (Fin q) (Fin q) ℂ => D i k)
        (vacuumFirstChange_leftPatch_hardMix b w A C P hA keep
          (fun i j => forestInterpolation g (p t) i j))
      change (A*M) i k = ρ i k * (if keep k then (A*P) i k else (A*C) i k) at he
      have hm : (A*mixed) i k = (if keep k then (A*P) i k else (A*C) i k) := by
        change (∑ l, A i l * (if keep k then P l k else C l k)) =
          if keep k then (∑ l, A i l * P l k) else (∑ l, A i l * C l k)
        split <;> rfl
      have hg' : (A*mixed) i k =
          a i * (if (if keep k then decide (x i = y k) else decide (π (x i) = π (y k)))
            then 1 else 0) * c k + ⟪U i,W k⟫_ℂ := hGram i k
      rw [he, ← hm, hg', hv]
      unfold ρ
      by_cases hk : keep k
      · by_cases heq : x i = y k <;> simp [hk,heq] <;> ring
      · by_cases heq : π (x i) = π (y k) <;> simp [hk,heq] <;> ring
    have hM := vacuumFirstChange_borderedMinor_le_of_deltaGram rowEq colEq M A g (p t)
      b w x y π keep a c ha hc (fun i => U i ⊗ₜ[ℂ] v (b i))
      (fun j => W j ⊗ₜ[ℂ] v (w j)) hB hPatched
    have hMe : ‖(M.submatrix rows cols).det‖ * ‖A.det‖ ≤ budget := by
      simpa only [rowEq, colEq, Function.comp_def, complementEquivOfEmbedding_inl,
        hvNorm, Fintype.card_fin, budget] using hM
    exact (mul_le_of_le_one_left (by positivity) hz).trans hMe
  have hI := MeasureTheory.norm_integral_le_of_norm_le_const (μ := volume.restrict cube)
    (f := fun t => f t * A.det) (C := budget) (Filter.Eventually.of_forall fun t => by
      rw [norm_mul]
      exact hPoint t)
  rw [MeasureTheory.integral_mul_const, norm_mul] at hI
  simpa [f, shellResidualMarkedColumn, e, cube, budget, Real.volume_Icc_pi, Measure.real] using hI

end TiltedIsing.Impl.RG.Packet3

