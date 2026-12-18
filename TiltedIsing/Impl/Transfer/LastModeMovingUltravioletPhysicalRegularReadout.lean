-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularMeanReadout
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletChartCollisions
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletUnbalancedRows
import Mathlib.Tactic

/-! # The regular bulk term in the physical shell chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- Read the regular bulk contribution in exactly the chart of
`lastMode_movingUltraviolet_physicalRegularChartError_of_matchedMember`.
The weights are the two physical field normalizations (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingRegularBulk_physicalChart_eq_orderedRow_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {A : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ A.tori) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (y : Fin 3 → ℂ) {ι : Type*} {C : FirstStepFamilyConstants}
    (D : FirstStepFamilyData ι C) (member : ι) (r : ℝ) (sites : ℕ ≃ HexCoord)
    {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (cut : TorusFirstStepCutoff)
    (τ : Fin 2 → AddChar HexCoord ℂ)
    (n : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n)
    (w : Fin (n + 2) → Fin 2) :
    let Γ := rgPeriodLattice T.basis
    let Λ := torusFirstStepModePeriodLattice T
    let z : Fin (n + 2) → HexCoord ⧸ Γ := Fin.cons 0 q.2
    let gauge := ∏ j, torusFirstStepImageVertexPhase y (torusFirstStepImageLift Γ n q j, q.1 j)
    let x j := -torusFirstStepModeQuotientEquiv T (q.2 j)
    let a := ultravioletWordLabels id q.1 w
    let G := ∏ j, finiteVolumeBBFLegGauge Λ τ (a j.succ).1 (x j)
    let Regular (m : ℕ) := {P : Fin (m + 1) → TorusFirstTreesSmallPattern A T //
      ∀ j, (rgTorusPatternSize (P j).val : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)}
    let p {m : ℕ} (P : Regular m) (j : Fin (m + 1)) :=
      A.planarLift T hT (P.val j).val (P.val j).property
    let hi {m : ℕ} (P : Regular m) (j : Fin (m + 1)) :=
      torusFirstTrees_canonicalLift_injective A T hT (P.val j)
    let c U := ∑' m : ℕ, ∑' P : Regular m,
      lastMode_regularBulkFibreCoordinate Q L M (p P) (hi P) y D member r out sites U /
        ((m + 1).factorial : ℂ)
    let b j := (out j).2
    let pos j := -torusFirstStepModeQuotientEquiv T (out j).1
    let v : ℂ := Fintype.card (HexCoord ⧸ Λ)
    let nsite : ℂ := Fintype.card (HexCoord ⧸ Γ)
    let fourier := lastModeFourierNormalization T
    let rB := r / Real.sqrt cut.cutoff.d.1
    let rW := r * Real.sqrt cut.cutoff.d.1
    let weight (b : Bool) := if b then v * (fourier * (nsite⁻¹ * (rB : ℂ)⁻¹))
      else v⁻¹ * (fourier⁻¹ * (v * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)))
    let coeff (U : Finset (Fin (2 * d))) :=
      (if (U.filter (fun j => b j = true)).card = (U.filter (fun j => b j = false)).card
        then c U else 0) * ∏ i, weight (b (U.orderEmbOfFin rfl i))
    let K := lastMode_ultravioletGroupedSiteRows b pos coeff
    let f := lastMode_movingBulkRowTerm Q L M D member r sites T y n q
    (∀ q₀ : TorusFirstStepImageRow Γ n,
      Summable (fun z => ‖lastMode_movingBulkRowTerm Q L M D member r sites T y n q₀ z‖)) →
    finiteVolumeBBFAlternatingRow Λ τ
      (lastModeUltravioletRelativeRows Λ τ (lastModeUltravioletMeanRows Λ K) n) a x =
    G⁻¹ * (∏ j, weight (q.1 j)) * gauge⁻¹ *
      (if Function.Injective (fun j => (z j, q.1 j)) then
        ∑' u, if torusFirstStepImageBulkLarge T (min A.cstar (18 * A.shapeConstant)⁻¹) u then 0 else f u
      else 0) := by
  intro Γ Λ z gauge x a G Regular p hi c b pos v nsite fourier rB rW weight coeff K f hs
  let η := (torusFirstStepModeQuotientEquiv T).trans (AddEquiv.neg (HexCoord ⧸ Λ))
  let chartOut := out.trans (η.toEquiv.prodCongr (Equiv.refl Bool))
  by_cases hbal : (Finset.univ.filter fun j => q.1 j = true).card =
      (Finset.univ.filter fun j => q.1 j = false).card
  · by_cases hv : Function.Injective (fun j => (z j, q.1 j))
    · rw [ite_eq_left hv]
      have hcoeff (U : Finset (Fin (2 * d))) : (∏ j ∈ U, weight (out j).2) * c U = coeff U := by
        have hprod : (∏ i, weight (b (U.orderEmbOfFin rfl i))) = ∏ j ∈ U, weight (b j) := by
          calc
            _ = ∏ j ∈ Finset.univ.map (U.orderEmbOfFin rfl).toEmbedding, weight (b j) :=
              (Finset.prod_map _ _ _).symm
            _ = _ := by rw [Finset.map_orderEmbOfFin_univ]
        change _ = (if (U.filter (fun j => b j = true)).card =
          (U.filter (fun j => b j = false)).card then c U else 0) * _
        rw [hprod]
        split_ifs with h
        · exact mul_comm _ _
        · have hz (m : ℕ) (P : Regular m) :
              lastMode_regularBulkFibreCoordinate Q L M (p P) (hi P) y D member r out sites U = 0 :=
            lastMode_regularBulkFibreCoordinate_unbalanced Q L M (p P) (hi P) y D member r sites out U h
          simp only [c, hz, zero_div, tsum_zero, mul_zero, zero_mul]
      have h := lastMode_movingRegularBulk_alternatingChart_eq_orderedRow_of_summable
        Q hT L M y D member r sites out Λ η (Equiv.refl Bool) weight τ n q w hbal hv hs
      change finiteVolumeBBFAlternatingRow Λ τ
          (lastModeUltravioletRelativeRows Λ τ (lastModeUltravioletMeanRows Λ
            (lastMode_ultravioletGroupedSiteRows b pos
              (fun U => (∏ j ∈ U, weight (out j).2) * c U))) n) a x = _ at h
      have hG : (∏ j, finiteVolumeBBFLegGauge Λ τ
          (ultravioletWordLabels id ((Equiv.refl Bool) ∘ q.1) w j.succ).1 ((η ∘ q.2) j)) = G := by
        apply Finset.prod_congr rfl
        intro j _
        rfl
      rw [hG] at h
      simpa only [hcoeff, K, f, gauge] using h
    · rw [ite_eq_right hv, mul_zero]
      have hchart := lastMode_ultravioletAlternatingRow_zero_of_collision Λ τ chartOut coeff q.1 w x
      apply hchart
      intro hinj
      apply hv
      intro i j hij
      apply hinj
      change (Fin.cons (α := fun _ => HexCoord ⧸ Λ) 0 x i, q.1 i) =
        (Fin.cons (α := fun _ => HexCoord ⧸ Λ) 0 x j, q.1 j)
      have hpos (k : Fin (n + 2)) :
          Fin.cons (α := fun _ => HexCoord ⧸ Λ) 0 x k = η (z k) := by
        refine Fin.cases ?_ (fun _ => rfl) k
        simp [z]
      rw [hpos, hpos]
      exact congrArg (fun u : (HexCoord ⧸ Γ) × Bool => (η u.1, u.2)) hij
  · have hcoeff (U : Finset (Fin (2 * d)))
        (hU : (U.filter fun j => (chartOut j).2 = true).card ≠
          (U.filter fun j => (chartOut j).2 = false).card) : coeff U = 0 := by
      change (U.filter (fun j => b j = true)).card ≠
        (U.filter (fun j => b j = false)).card at hU
      simp only [coeff, ite_eq_right hU, zero_mul]
    have hchart : finiteVolumeBBFAlternatingRow Λ τ
        (lastModeUltravioletRelativeRows Λ τ (lastModeUltravioletMeanRows Λ K) n) a x = 0 :=
      lastMode_ultravioletAlternatingRow_zero_of_unbalanced Λ τ chartOut coeff q.1 w x hcoeff hbal
    have hf (u) : f u = 0 :=
      lastMode_movingBulkRowTerm_unbalanced Q L M D member r sites T y n q u hbal
    have hsum : (∑' u, if torusFirstStepImageBulkLarge T (min A.cstar (18 * A.shapeConstant)⁻¹) u
        then 0 else f u) = 0 := by simp only [hf, ite_self, tsum_zero]
    rw [hchart, hsum, ite_self, mul_zero]

end TiltedIsing.Impl.Transfer
