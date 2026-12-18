-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedMixedHistory
import all TiltedIsing.Impl.RG.SelectedFiniteWindowTransferSubset

/-! # Signed root-frame readout for a balanced retained subset -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The finite Wick expansion of a balanced retained subset on the mixed
measures reads on its root-frame placed histories. -/
theorem stagedMixedRetainedSubset_coord_eq_historySum
    (w : Window) (g : ℝ) (j : ℕ)
    [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    {r t : ℕ} (t₀ : StagedTerm w) (ts : Fin r → StagedTerm w)
    (read : Alg (irDim (packet7InitialRadius w.D) w.L) →ₗ[ℂ] ℂ) :
    let tt : Fin (r+1) → StagedTerm w := Fin.cons t₀ ts
    let f (i : Fin (r+1)) := (tt i).f
    let β (i : Fin (r+1)) : Fin (f i) → Bool × Bool := (tt i).β
    let dirs (i : Fin (r+1)) : Fin (f i) → List (Fin 2) := (tt i).dirs
    ∀ (S : ∀ i, Finset (Fin (f i))) (k : ∀ i, Fin (f i) → Option (Fin t))
      (hk : referenceUV_hasUniquePlacementLabels k) (hS : referenceUV_placedSlots k = S)
      (hb : firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastWhite =
        firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastBlack),
    let R := referenceUV_torusPlacedRole β k
    let q := firstTreeRoleCount R .fastBlack
    let n := firstTreeRoleCount R .external
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) (firstTreeBalancedRoleEnum R hb)
    let pick := centeredProjectedWickSlot β k hb
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
    let C := (packet7C3Parameters w.D).shellCovariance c w.L j (zAt w g j)
    let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
    let dir (i : Fin (r+1)) (l : Fin (f i)) := (dirs i l).map E
    let Y := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
    let V (y : Y) (i : Fin (r+1)) (l : Fin (f i)) :=
      nativeOrdinaryOccurrenceJet c w.L T a (β i l) (dir i l) (y i (.inl l))
    let P (y : Y) (i : Fin (r+1)) :=
      ExteriorAlgebra.ιMulti ℂ (f i) (fun l => if l ∈ S i then (0, phiGen (V y i l))
        else (nativeOrdinaryFastJet c w.L T a (β i l) (dir i l) (y i (.inl l)), 0))
    let out (l : Fin n) := pick (.inr (.inr l))
    let χ (l : Fin q) := (β (pick (.inl l)).1 (pick (.inl l)).2).1
    let ψ (l : Fin q) := (β (pick (.inr (.inl l))).1 (pick (.inr (.inl l))).2).1
    let G := selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L
    let τ (x : Pos n 0) :=
      nativeOrdinaryLabelledRetainedRead c w.L T a read
        (fun l => β (out l).1 (out l).2) (fun l => dir (out l).1 (out l).2) (x ∘ Sum.inl)
    ∀ anchor : Fin n ⊕ Fin 0,
    (∫ᵛ y, read (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C) (P y)))
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct
        (stagedMixedVertexMeasure t₀ ts)]) =
      ∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
        ∫ᵛ x, τ x ∂[ContinuousLinearMap.mul ℝ ℂ;
          nativePositionPlacedHistoryRow (stagedRootFrameGeometry G)
            A pick H 0 χ ψ dirs Fin.elim0 anchor (fun i => (tt i).kernel) 1] := by
  classical
  intro tt f β dirs S k hk hS hb R q n A pick c T a C E dir Y V P out χ ψ G τ anchor
  have hf (i : Fin (r+1)) : Even (f i) := (tt i).even_f
  let wpos (y : Y) (l : Fin n ⊕ Fin 0) :=
    Sum.elim (fun l => y (out l).1 (.inl (out l).2))
      Fin.elim0 l
  let b (i : Fin q) := pick (.inl i)
  let e (i : Fin q) := pick (.inr (.inl i))
  let B (y : Y) := (fun i => y (b i).1 (.inl (b i).2))
  let W (y : Y) := (fun i => y (e i).1 (.inl (e i).2))
  let d (i : Fin q) := dirs (b i).1 (b i).2
  let d' (i : Fin q) := dirs (e i).1 (e i).2
  let cov (y : Y) := G.covariance χ ψ (B y) (W y) d d'
  let μ := referenceUV_coefficientProduct (stagedMixedVertexMeasure t₀ ts)
  let I := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
  let F (H : I) (y : Y) := τ (wpos y) * nativePositionHistoryDensity A (cov y) H.1.val H.2.val
  have heq (y : Y) :
      read (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C) (P y))) =
        ∑ H : I, F H y := by
    let y' (i : Fin (r+1)) := Sum.elim (fun l => y i (.inl l)) Fin.elim0
    have hh := packet8_finiteWindowRetainedSubset_eq_wickDensities w g j hf β dirs S k hk hS hb y'
    dsimp only at hh
    have hh' : gaussianCovarianceJointCumulant (Matrix.diagonal C) (P y) =
        (∑ H : I, nativePositionHistoryDensity A (cov y) H.1.val H.2.val) •
          ExteriorAlgebra.ιMulti ℂ n (fun l => phiGen (V y (out l).1 (out l).2)) := hh
    rw [hh', map_smul, map_smul, smul_eq_mul, Finset.sum_mul]
    have hW : phiEmbed (ExteriorAlgebra.ιMulti ℂ n (fun l => phiGen (V y (out l).1 (out l).2))) =
        ExteriorAlgebra.ιMulti ℂ n (fun l => V y (out l).1 (out l).2) := by
      simp only [phiEmbed, ExteriorAlgebra.map_apply_ιMulti]
      congr 1
      funext l
      exact labelled_phiEmbedGen_occurrenceJet c w.L T a (β (out l).1 (out l).2)
        (dir (out l).1 (out l).2) (y (out l).1 (.inl (out l).2))
    rw [hW]
    refine Finset.sum_congr rfl fun H _ => ?_
    unfold F τ nativeOrdinaryLabelledRetainedRead
    change _ = _ * nativePositionHistoryDensity A (cov y) H.1.val H.2.val
    ac_rfl
  let : ∀ i, IsFiniteMeasure (stagedMixedVertexMeasure t₀ ts i).variation :=
    stagedMixedVertexMeasure_finite t₀ ts
  let : IsFiniteMeasure μ.variation := referenceUV_coefficientProduct_finite _
  obtain ⟨hRead, B₀, hB₀⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded c w.L T a
    read (fun l => β (out l).1 (out l).2) (fun l => dir (out l).1 (out l).2)
  have hTst : Measurable τ :=
    hRead.comp (Measurable.of_eval fun _ => measurable_pi_apply _)
  have hτ (x : Pos n 0) : ‖τ x‖ ≤ B₀ := hB₀ (x ∘ Sum.inl)
  have hF (H : I) : μ.Integrable (F H) := by
    have hB : Measurable B := Measurable.of_eval fun l =>
      (measurable_pi_apply _).comp (measurable_pi_apply (b l).1)
    have hW : Measurable W := Measurable.of_eval fun l =>
      (measurable_pi_apply _).comp (measurable_pi_apply (e l).1)
    have hX : Measurable wpos := by
      apply Measurable.of_eval
      intro l
      cases l with
      | inl l => exact (measurable_pi_apply _).comp (measurable_pi_apply (out l).1)
      | inr l => exact l.elim0
    exact testedHistory_integrable w g j A H μ χ ψ d d' B W hB hW (τ ∘ wpos) (hTst.comp hX)
      B₀ (fun y => hτ (wpos y))
  simp_rw [heq]
  change (∫ᵛ y, (∑ H : I, F H y) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) = _
  rw [VectorMeasure.integral_finsetSum _ (fun H _ => hF H)]
  refine Finset.sum_congr rfl fun H _ => ?_
  have hImage (y : Pos n 0) (k : Fin n ⊕ Fin 0 → ℤ × ℤ) :
      τ (fun l => y l + referenceUV_imageDisplacement T (k l)) = referenceUV_liftSign k * τ y := by
    unfold τ nativeOrdinaryLabelledRetainedRead
    simp only [Function.comp_apply, nativeOrdinaryOccurrenceJet_add_image c w.L T
      (mul_pos (packet7InitialRadius_half_pos w.D) w.pos)]
    rw [AlternatingMap.map_smul_univ, map_smul, smul_eq_mul]
    rfl
  exact stagedMixedHistory_pair_eq_rootFrame_of_retainedImages w g j r q n t₀ ts A pick H
    χ ψ anchor τ hTst B₀ hτ hImage

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
