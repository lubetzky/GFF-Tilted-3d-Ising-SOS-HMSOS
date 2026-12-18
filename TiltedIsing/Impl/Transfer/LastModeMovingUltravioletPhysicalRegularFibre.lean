-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPhysicalRegularReadout
public import TiltedIsing.Impl.RG.TorusFirstStepImageTorusMass

/-! # The projected tuple fibre in the physical shell chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- The regular physical chart reads the projected tuple fibre at the
original torus character. The periodization and the exterior generator
cutoff use the same rows (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingRegularBulk_physicalChart_eq_projectedFibre_of_summable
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
      (if Function.Injective (torusFirstStepImageRowGenerator T n q) then
        ∑' j : FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))),
          if torusFirstStepImageTorusLarge T (min A.cstar (18 * A.shapeConstant)⁻¹) j then 0 else
            ∑' u : (Fin (n + 1) → Γ) × {i : FirstTreeInputTupleIndex FirstTreeCanonicalInput //
              ∃ hi, torusFirstStepCanonicalTupleProject T i hi = j}, f (u.1, u.2.val)
      else 0) := by
  intro Γ Λ z gauge x a G Regular p hi c b pos v nsite fourier rB rW weight coeff K f hs
  have h := lastMode_movingRegularBulk_physicalChart_eq_orderedRow_of_summable
    Q hT L M y D member r sites out cut τ n q w hs
  have hinj : Function.Injective (torusFirstStepImageRowGenerator T n q) ↔
      Function.Injective (fun j => (z j, q.1 j)) := by
    constructor
    · intro hgen i j hij
      exact hgen (congrArg (torusFirstStepImageSiteEquiv T).symm hij)
    · intro hsites i j hij
      exact hsites ((torusFirstStepImageSiteEquiv T).symm.injective hij)
  have hf := (lastMode_movingPhysicalBulkRegular_eq_tsum_torusTuples_of_summable
    Q L M sites D member r T hT y n q (min A.cstar (18 * A.shapeConstant)⁻¹)
    (min_le_right _ _) (hs q).of_norm).2
  calc
    _ = G⁻¹ * (∏ j, weight (q.1 j)) * gauge⁻¹ *
        (if Function.Injective (fun j => (z j, q.1 j)) then
          ∑' u, if torusFirstStepImageBulkLarge T (min A.cstar (18 * A.shapeConstant)⁻¹) u
            then 0 else f u
        else 0) := h
    _ = _ := by
      by_cases hj : Function.Injective (torusFirstStepImageRowGenerator T n q)
      · rw [ite_eq_left hj, ite_eq_left (hinj.mp hj)]
        change _ * (∑' u, if torusFirstStepImageBulkLarge T (min A.cstar (18 * A.shapeConstant)⁻¹) u
          then 0 else lastMode_movingBulkRowTerm Q L M D member r sites T y n q u) = _
        rw [hf]
      · rw [ite_eq_right hj, ite_eq_right (fun h => hj (hinj.mpr h))]

end TiltedIsing.Impl.Transfer
