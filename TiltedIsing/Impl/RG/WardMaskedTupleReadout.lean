-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardAbsoluteTupleReadout
import all TiltedIsing.Impl.Reference.PositionSourceLogReadout
import all TiltedIsing.Impl.Reference.PositionMaskedReads
import all TiltedIsing.Impl.RG.WardNativeSelfContraction
import Mathlib.Tactic

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Grassmann
open GMT20Parameters Packet7R1 TwoBlock

private theorem wardInteractionTuple_move_read {J : Type} [Fintype J] {m n : ℕ}
    (rows : J → Alg m) (C : Matrix (Fin m) (Fin m) ℂ)
    (read₀ read : Alg m →ₗ[ℂ] ℂ) (z factor α : ℂ)
    (hRead : ∀ X, read X = z * read₀ X)
    (x : Alg m) (Y : Fin n → Alg m)
    (h : (∑ k, read₀ (rows k)) = (factor * α) *
      read₀ (phiEmbed (gaussianCovarianceJointCumulant C (fun l =>
        splitAlg (substitute (Fin.cons (α := fun _ => Alg m) x Y l)))))) :
    (∑ k, read (rows k)) = factor *
      read (phiEmbed (gaussianCovarianceJointCumulant C (fun l =>
        splitAlg (substitute (Fin.cons (α := fun _ => Alg m) (α • x) Y l))))) := by
  calc
    _ = z * ∑ k, read₀ (rows k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => hRead (rows k))
    _ = _ := by
      rw [h, cumulantRead_cons_smul, hRead]
      ac_rfl

/-- The signed absolute tuple readout on the native incoming mask applies the
field divisor to the prescribed root and restores Haar on ordinary children. -/
theorem wardAbsoluteTuple_coord_masked
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius D / 2)*L)]
    {r m : ℕ} {f src : Fin (r+1) → ℕ} (hf : ∀ l, Even (f l))
    (β : ∀ l, Fin (f l) → Bool × Bool) (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (keep : Fin m → Σ l, Fin (src l)) (U : ∀ l, VectorMeasure (Slots (f l) (src l)) ℂ)
    [∀ l, IsFiniteMeasure (U l).variation] (ζ : ℂ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius D) L))) (hu : u ≠ ∅) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let Q := nativeReceivingLowModeProjection c L j
    let read := ((basis _).coord u).comp Q.toLinearMap
    let C := Matrix.diagonal (nativeReceivingCovariance D g L j)
    let scale : Fin (r+1) → ℂ := Fin.cases ζ (fun _ => 1)
    let X := rootedJetWord D L (β 0) (dirs 0) (U 0)
    let Y (l : Fin r) := rootedJetWord D L (β l.succ) (dirs l.succ) (referenceUV_restoreCoefficient T (U l.succ))
    let row (K : NativePositionRetainedSubset f β) :=
      K.coefficient (wardAbsoluteShellGeometry D g j L) 0 dirs keep U scale 1
    (∑ k : NativePositionRetainedSubset f β,
      read (rootedJetWord D L k.colors (k.directions dirs) (row k))) =
        (r.factorial : ℂ)⁻¹ * read (phiEmbed (gaussianCovarianceJointCumulant C
          (fun l => splitAlg (substitute (Fin.cons (α := fun _ => Field D L) (rescaleEven ζ X) Y l))))) := by
  classical
  intro c T Q read C scale X Y row
  let V l := if l = 0 then U l else referenceUV_restoreCoefficient T (U l)
  let W (l : Fin (r+1)) := rootedJetWord D L (β l) (dirs l) (V l)
  have hW : W = Fin.cons (α := fun _ => Field D L) X Y := by
    funext l
    refine Fin.cases ?_ (fun k => ?_) l
    · simp only [W, V, X, ite_true, Fin.cons_zero]
    · simp only [W, V, Y, Fin.succ_ne_zero, ite_false, Fin.cons_succ]
  have hScale : (∏ l, scale l ^ (f l/2)) = ζ^(f 0/2) := by
    rw [Fin.prod_univ_succ]
    simp only [scale, Fin.cases_zero, Fin.cases_succ, one_pow, Finset.prod_const_one, mul_one]
  have hDiv : rescaleEven ζ X = ζ^(f 0/2) • X := by
    dsimp only [X]
    rw [rootedJetWord_rescaleEven, rootedJetWord_complex_smul]
  obtain ⟨z, _, hzRead⟩ := coord_receivingProjection c L j u
  let read₀ := (basis _).coord u
  let words (k : NativePositionRetainedSubset f β) := rootedJetWord D L k.colors (k.directions dirs) (row k)
  have h := wardAbsoluteTuple_coord_eq_cumulant D g j hL hf β dirs keep U scale u hu
  change (∑ k, read₀ (words k)) = _ * read₀ (phiEmbed (gaussianCovarianceJointCumulant C
    (fun l => splitAlg (substitute (W l))))) at h
  rw [hScale, hW] at h
  rw [hDiv]
  exact wardInteractionTuple_move_read words C read₀ read z (r.factorial : ℂ)⁻¹ (ζ^(f 0/2)) hzRead X Y h

end TiltedIsing.Impl.RG.Weak51.WardMerger
