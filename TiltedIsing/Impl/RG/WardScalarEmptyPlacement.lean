-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledSubsetIntegral
import TiltedIsing.Impl.Reference.LabelledSubsetIdentity
import Mathlib.Tactic

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- The scalar coordinate of a marked position cumulant retains exactly
the all-fast placement. This reduction precedes integration and applies
when the source positions are kept fixed. -/
theorem wardScalarCumulant_eq_emptyPlacement
    {r : ℕ} {f src : Fin (r+1) → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    (hf : ∀ i, Even (f i)) (β : ∀ i, Fin (f i) → Bool × Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let C := Matrix.diagonal (nativeReceivingCovariance D g L j)
    let dir (i : Fin (r+1)) (l : Fin (f i)) := (dirs i l).map (![(1,0),(0,1)] : Fin 2 → ℝ × ℝ)
    let V i l := nativeOrdinaryOccurrenceJet c L T a (β i l) (dir i l) (y i (.inl l))
    let F i l := nativeOrdinaryFastJet c L T a (β i l) (dir i l) (y i (.inl l))
    scalarPart (phiEmbed (gaussianCovarianceJointCumulant C (fun i =>
      splitAlg (substitute (ExteriorAlgebra.ιMulti ℂ (f i) (V i)))))) =
      scalarPart (phiEmbed (gaussianCovarianceJointCumulant C (fun i =>
        ExteriorAlgebra.ιMulti ℂ (f i) (fun l => (F i l, (0 : GeneratorSpace (irDim c L))))))) := by
  classical
  intro c T a C dir V F
  let y₀ (i : Fin (r+1)) : (Fin (f i) ⊕ Fin 0) → ℝ × ℝ :=
    Sum.elim (fun l => y i (.inl l)) Fin.elim0
  let X (K : ∀ i, Finset (Fin (f i))) := gaussianCovarianceJointCumulant C
    (fun i => ExteriorAlgebra.ιMulti ℂ (f i)
      (fun l => if l ∈ K i then (0, phiGen (V i l)) else (F i l, 0)))
  let empty : ∀ i, Finset (Fin (f i)) := fun _ => ∅
  let obs := (scalarPart (m := irDim c L)).comp phiEmbed.toLinearMap
  have hExpand := nativeOrdinaryLabelled_cumulant_eq_retainedSubsetSum c L T a C β dir y₀
  change gaussianCovarianceJointCumulant C (fun i => splitAlg
    (substitute (ExteriorAlgebra.ιMulti ℂ (f i) (V i)))) = ∑ K, X K at hExpand
  rw [hExpand]
  change obs (∑ K, X K) = _
  rw [map_sum, Finset.sum_eq_single empty]
  · simp only [obs, X, empty, Finset.notMem_empty, ite_false,
      LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  · intro K _ hK
    let p := Classical.choice (centeredProjected_placement_exists K)
    have hPos : 0 < ∑ i, (K i).card := by
      obtain ⟨i, hi⟩ : ∃ i, K i ≠ ∅ := by
        by_contra! h
        exact hK (funext h)
      exact (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hi)).trans_le
        (Finset.single_le_sum (fun i _ => Nat.zero_le (K i).card) (Finset.mem_univ i))
    let role := referenceUV_torusPlacedRole β p.val
    by_cases hb : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack
    · have h := nativeOrdinaryLabelledRetainedSubset_eq_wickDensities D g j L
        hf β dirs K p.val p.property.1 p.property.2 hb y₀
      dsimp only at h
      rw [show X K = _ from h]
      simp only [obs, LinearMap.comp_apply, AlgHom.toLinearMap_apply, scalarPart_phiEmbed, map_smul]
      have hExt : firstTreeRoleCount role .external = ∑ i, (K i).card := by
        simpa only [Fintype.card_fin] using
          Fintype.card_congr (nativeCenteredExternalLabels β p.val p.property.1)
      rw [show ∀ v : Fin (firstTreeRoleCount role .external) → GeneratorSpace (irDim c L),
          ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ιMulti ℂ _ v) = 0 from fun v => by
            rw [ExteriorAlgebra.ιMulti_apply, map_list_prod]
            simp only [List.map_ofFn, Function.comp_def, ExteriorAlgebra.algebraMapInv,
              ExteriorAlgebra.lift_ι_apply, LinearMap.zero_apply, List.ofFn_const, List.prod_replicate]
            exact zero_pow (hExt.symm ▸ hPos).ne', smul_zero]
    · let E (l : Fin (∑ i, (K i).card)) : GeneratorSpace (irDim c L) :=
        let v := referenceUV_placedSlotEquiv p.val p.property.1 l
        phiGen (V v.1 v.2.val)
      have hy := funext fun i => labelledRetainedPlaced_word_eq_subset c L T a β dir K p.val
        p.property.1 p.property.2 y₀ i
      change (fun i => nativeOrdinaryPlacedJetWord c L T a β dir p.val E i (y₀ i)) =
        fun i => ExteriorAlgebra.ιMulti ℂ (f i)
          (fun l => if l ∈ K i then (0, phiGen (V i l)) else (F i l, 0)) at hy
      unfold X
      rw [← hy, nativeOrdinaryPlacedJetCumulant_eq_zero_of_unbalanced c L T a C
        β p.val dir E y₀ hb, map_zero]
  · simp

end TiltedIsing.Impl.RG.Weak51.WardMerger
