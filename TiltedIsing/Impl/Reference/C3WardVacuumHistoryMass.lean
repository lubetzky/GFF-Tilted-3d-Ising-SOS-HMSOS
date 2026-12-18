-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardVacuumTreeMass
public import TiltedIsing.Impl.Reference.C3WardVacuumParity
import TiltedIsing.Impl.RG.ReferenceUVTorusShellHistoryBound
import Mathlib.Tactic

/-! # Restored histories of the outgoing-cutoff scalar shell -/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- Bound one signed Wick history of the scalar shell, including its
interpolated residual determinant and the original restored measures
at its occupied vertices. -/
theorem packet7C3WardVacuumHistory_integral_le
    {n m : ℕ} {f : Fin (n+1) → ℕ}
    (P : GMT20Parameters) (c L : ℝ) [Fact (0 < L)] (hc : 0 < c) (hL : 0 < L)
    (j : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1/2) (root : Fin (n+1))
    (S : Finset (ForestPair (Fin (n+1)))) (hS : S ∈ wickSpanningTrees)
    (b w : Fin m → Σ i, Fin (f i)) (χ ψ : Fin m → Bool)
    (H : JetKernelOneStepCompatibleHistories S.toList (fun k => (b k).1) (fun k => (w k).1))
    (K : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (K i).variation] :
    let G := ReferenceUVSquareTorus L
    let X := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
    let ch (a : Bool) : ℤˣ := if a then 1 else -1
    let C (x : X) : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i k =>
      if χ i = ψ k then
        -packet7C3WardVacuumPosition P c L j z (ch (χ i))
          (x (b i).1 (.inl (b i).2) - x (w k).1 (.inl (w k).2))
      else 0
    let σ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient L (K i))
    let Γ := 2 * (192*c/(Real.pi^2*P.sqrtDisc)/2^j)
    ‖∫ᵛ x, (∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S (fun k => (b k).1) (fun k => (w k).1) (C x) t H.val).det) *
        contractionCovarianceProduct (C x) H.val ∂[ContinuousLinearMap.mul ℝ ℂ; σ]‖ₑ ≤
      (ENNReal.ofReal (Γ^(m-S.toList.length)) * ∏ i, (K i).variation Set.univ) *
        ((volume : Measure G) Set.univ * ∏ k : Fin S.toList.length,
          ∫⁻ x, packet7C3WardVacuumEdgeMass P c L j z
            (ch (χ (jetKernelOneStepHistoryBlackEmbedding H.val k))) x ∂volume) := by
  classical
  intro G X ch C σ Γ
  let V := {v : Fin (n+1) // v ≠ root}
  let T := forestEdgeSetGraph (fun e : ForestPair (Fin (n+1)) => e.1.1) (fun e => e.1.2) S
  let hT : T.Connected := (wickSpanningTrees_isTree hS).connected
  let p := renormalizedAnchorParent T hT root
  let e := jetKernelOneStepParentLineIndex S hS root
  let A (i : V) := jetKernelOneStepHistoryBlackEmbedding H.val (e i)
  let D (i : V) := jetKernelOneStepHistoryWhiteEmbedding H.val (e i)
  let W (x : X) := ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
    (wickResidualMatrix S (fun k => (b k).1) (fun k => (w k).1) (C x) t H.val).det
  have hr (i : Fin (n+1)) (hi : i ≠ root) : T.dist root root < T.dist i root := by
    rw [SimpleGraph.dist_self]
    exact hT.pos_dist_of_ne hi
  have hW (x : X) : ‖W x‖ₑ ≤ ENNReal.ofReal (Γ^(m-S.toList.length)) := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (packet7C3WardVacuumResidualIntegral_le P c L hc hL j z hz χ ψ
      (fun k => x (b k).1 (.inl (b k).2)) (fun k => x (w k).1 (.inl (w k).2))
      S (fun k => (b k).1) (fun k => (w k).1) H.val)
  have hSlot (i : V) : ∃ (a : Fin (f (p i))) (d : Fin (f i.val)), ∀ x : X,
      ‖C x (A i) (D i)‖ₑ ≤
        ‖packet7C3WardVacuumPosition P c L j z (ch (χ (A i)))
          (x i.val (.inl d) - x (p i) (.inl a))‖ₑ := by
    have he : s((b (A i)).1, (w (D i)).1) = s(i.val, p i) :=
      jetKernelOneStep_parent_line_endpoints S hS root _ _ H i
    have hC (x : X) : ‖C x (A i) (D i)‖ₑ ≤
        ‖packet7C3WardVacuumPosition P c L j z (ch (χ (A i)))
          (x (b (A i)).1 (.inl (b (A i)).2) - x (w (D i)).1 (.inl (w (D i)).2))‖ₑ := by
      unfold C
      simp only [Matrix.of_apply]
      split
      · simp only [enorm_neg, le_refl]
      · simp
    rcases Sym2.eq_iff.mp he with ⟨hb,hw⟩ | ⟨hb,hw⟩
    · refine ⟨hw ▸ (w (D i)).2, hb ▸ (b (A i)).2, fun x => (hC x).trans_eq ?_⟩
      generalize b (A i) = b₀ at hb ⊢
      generalize w (D i) = w₀ at hw ⊢
      rcases b₀ with ⟨v,b'⟩
      rcases w₀ with ⟨u,w'⟩
      dsimp only at hb hw
      subst v u
      rfl
    · refine ⟨hb ▸ (b (A i)).2, hw ▸ (w (D i)).2, fun x => (hC x).trans_eq ?_⟩
      generalize b (A i) = b₀ at hb ⊢
      generalize w (D i) = w₀ at hw ⊢
      rcases b₀ with ⟨u,b'⟩
      rcases w₀ with ⟨v,w'⟩
      dsimp only at hb hw
      subst v u
      simp only [← ofReal_norm]
      congr 1
      rw [← neg_sub, packet7C3WardVacuumPosition_norm_neg P c L hc hL j z]
  choose a d hd using hSlot
  have hLines (x : X) : ‖contractionCovarianceProduct (C x) H.val‖ₑ ≤
      ∏ i : V, ‖packet7C3WardVacuumPosition P c L j z (ch (χ (A i)))
        (x i.val (.inl (d i)) - x (p i) (.inl (a i)))‖ₑ := by
    rw [jetKernelOneStep_history_covariance_prod, ← ofReal_norm, norm_prod,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
    rw [← Equiv.prod_comp e (fun k : Fin S.toList.length =>
      ENNReal.ofReal ‖C x (jetKernelOneStepHistoryBlackEmbedding H.val k)
        (jetKernelOneStepHistoryWhiteEmbedding H.val k)‖)]
    exact Finset.prod_le_prod' fun i _ => by simpa only [A,D,ofReal_norm] using hd i x
  have h := packet7C3WardVacuumTree_integral_le_of_pointwise P c L hL j z root
    (fun i => T.dist i root) hr p (renormalizedAnchorParent_decreases T hT root)
    a d (fun i => ch (χ (A i))) K (fun x => W x * contractionCovarianceProduct (C x) H.val)
    (ENNReal.ofReal (Γ^(m-S.toList.length))) (fun x => by
      rw [enorm_mul]
      exact mul_le_mul' (hW x) (hLines x))
  dsimp only [A] at h
  rw [Equiv.prod_comp e (fun k : Fin S.toList.length =>
    ∫⁻ x, packet7C3WardVacuumEdgeMass P c L j z
      (ch (χ (jetKernelOneStepHistoryBlackEmbedding H.val k))) x ∂volume)] at h
  exact h

end TiltedIsing.Impl.Reference
