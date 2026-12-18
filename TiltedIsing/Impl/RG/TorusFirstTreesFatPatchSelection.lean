-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusEntropyPatchesNode
public import TiltedIsing.Impl.RG.PropFermionInput
public import TiltedIsing.Impl.RG.TemperatureIndexedFamily
import Mathlib.Tactic

/-! # The entropy patches for actual nonzero fat coefficients -/

@[expose] public section

open Classical Filter

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Grassmann
open scoped Topology

/-- For each nonzero actual fat input, select one entropy patch with the uniform determinant
gain and both residual counts. The choice works simultaneously for all normalized unitary
twists, including singular twists (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_actualFatPatchSelection_indexed_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (family : TemperatureIndexedFamily Ξ)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (w : LiquidHoneycombWeights) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ β : ℝ in atTop, let D := family.slice β
        ∀ hβ : β ∈ D.betaRange,
      ∃ N₀ : ℕ, ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
        (C : RGCoefficientSplitCertificate D β hβ ξ hξ)
        (T : RGTorusShape) (hT : T ∈ D.tori), N₀ ≤ T.scale →
        ∀ P : RGTorusPattern T, C.torusFatPart T hT P ≠ 0 →
          ∃ a b : ℝ, ∃ n t : ℕ, ∃ S : SelectedPatchSupport n t,
            ∃ ST : RGTorusPatchSupport T n t,
              n = P.1.card ∧
              ∃ (hB : Set.range S.black =
                  ((torusEntropyPatches_cutOpenSelectedPattern T a b P).black : Set HexCoord))
                (hW : Set.range S.white =
                  ((torusEntropyPatches_cutOpenSelectedPattern T a b P).white : Set HexCoord)),
                ST = torusEntropyPatches_quotientPatchSupport T a b P S hB hW ∧
                (∀ p : Fin t, ∃ V : Finset HexCoord,
                  Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
                    ((V : Set HexCoord) ∪ (V.biUnion (fun x => Finset.univ.image
                      (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)) ∧
                  ∀ i, S.patch i = some p → S.black i ∈ V ∧ S.white i ∈ V) ∧
                (Fintype.card S.Residual : ℝ) ≤ η * P.1.card ∧
              (Fintype.card S.dual.Residual : ℝ) ≤ η * P.1.card ∧
              ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
                Real.exp ((freeDimerPressure w - η) * P.1.card) ≤
                  ‖(rgTorusPatchMatrix ST
                    (torusEntropyPatches_actualBerezinPatchKernel T w y)).det‖ ∧
                ∀ (N : ℕ) (bvec v : Fin n → GeneratorSpace N) (weight : ℂ),
                  weight • (ExteriorAlgebra.ιMulti ℂ n bvec * ExteriorAlgebra.ιMulti ℂ n v) =
                    (weight / (rgTorusPatchMatrix ST
                      (torusEntropyPatches_actualBerezinPatchKernel T w y)).det) •
                      (ExteriorAlgebra.ιMulti ℂ n
                        (fun i => ∑ j, rgTorusPatchMatrix ST
                          (torusEntropyPatches_actualBerezinPatchKernel T w y) j i • bvec j) *
                        ExteriorAlgebra.ιMulti ℂ n v) := by
  let H := max 1 family.shapeConstant
  have hH : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨ε₀, R₀, hpatch⟩ :=
    torusEntropyPatchesNode_uniformWeights_of_shape H hH hexistence hparity η hη
  have heps : ∀ᶠ β in atTop, (family.slice β).epsilon β < ε₀.val :=
    (tendsto_order.1 family.epsilon_tendsto_zero).2 _ ε₀.property
  have hrad : ∀ᶠ β in atTop, 2 * R₀.val ≤ (family.slice β).fatRadius β :=
    (tendsto_atTop.1 family.fatRadius_tendsto_top) _
  filter_upwards [heps, hrad] with β heps hrad
  intro D hβ
  obtain ⟨N₀, hpatch⟩ := hpatch
    ⟨D.epsilon β, D.epsilon_pos β hβ⟩
    ⟨D.fatRadius β / 2, div_pos (D.fatRadius_pos β hβ) (by norm_num)⟩
    heps.le (by dsimp; linarith)
  refine ⟨N₀, ?_⟩
  intro ξ hξ C T hT hN P hP
  have hshape := ((D.bounded_shape T hT).trans (family.shapeConstant_bound β hβ)).trans
    (le_max_right 1 family.shapeConstant)
  exact hpatch w T hshape hN P (C.torus_fat_shape T hT P hP)

/-- Specialize to a constant admissible family. -/
theorem torusFirstTrees_actualFatPatchSelection_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (w : LiquidHoneycombWeights) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange,
      ∃ N₀ : ℕ, ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
        (C : RGCoefficientSplitCertificate D β hβ ξ hξ)
        (T : RGTorusShape) (hT : T ∈ D.tori), N₀ ≤ T.scale →
        ∀ P : RGTorusPattern T, C.torusFatPart T hT P ≠ 0 →
          ∃ a b : ℝ, ∃ n t : ℕ, ∃ S : SelectedPatchSupport n t,
            ∃ ST : RGTorusPatchSupport T n t,
              n = P.1.card ∧
              ∃ (hB : Set.range S.black =
                  ((torusEntropyPatches_cutOpenSelectedPattern T a b P).black : Set HexCoord))
                (hW : Set.range S.white =
                  ((torusEntropyPatches_cutOpenSelectedPattern T a b P).white : Set HexCoord)),
                ST = torusEntropyPatches_quotientPatchSupport T a b P S hB hW ∧
                (∀ p : Fin t, ∃ V : Finset HexCoord,
                  Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
                    ((V : Set HexCoord) ∪ (V.biUnion (fun x => Finset.univ.image
                      (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)) ∧
                  ∀ i, S.patch i = some p → S.black i ∈ V ∧ S.white i ∈ V) ∧
                (Fintype.card S.Residual : ℝ) ≤ η * P.1.card ∧
              (Fintype.card S.dual.Residual : ℝ) ≤ η * P.1.card ∧
              ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
                Real.exp ((freeDimerPressure w - η) * P.1.card) ≤
                  ‖(rgTorusPatchMatrix ST
                    (torusEntropyPatches_actualBerezinPatchKernel T w y)).det‖ ∧
                ∀ (N : ℕ) (bvec v : Fin n → GeneratorSpace N) (weight : ℂ),
                  weight • (ExteriorAlgebra.ιMulti ℂ n bvec * ExteriorAlgebra.ιMulti ℂ n v) =
                    (weight / (rgTorusPatchMatrix ST
                      (torusEntropyPatches_actualBerezinPatchKernel T w y)).det) •
                      (ExteriorAlgebra.ιMulti ℂ n
                        (fun i => ∑ j, rgTorusPatchMatrix ST
                          (torusEntropyPatches_actualBerezinPatchKernel T w y) j i • bvec j) *
                        ExteriorAlgebra.ιMulti ℂ n v) :=
  torusFirstTrees_actualFatPatchSelection_indexed_of_externalInputs (TemperatureIndexedFamily.constant D)
    hparity hexistence w η hη

/-- The actual source-marked fat scalar after division by the selected torus patch
determinant. Only the patch-normalized scalar is estimated here; the transformed occurrence
costs enter the node envelope separately (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_actualFatScalar_le_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (w : LiquidHoneycombWeights) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange,
      ∃ N₀ : ℕ, ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
        (C : RGCoefficientSplitCertificate D β hβ ξ hξ)
        (T : RGTorusShape) (hT : T ∈ D.tori), N₀ ≤ T.scale →
        ∀ P : RGTorusPattern T, C.torusFatPart T hT P ≠ 0 →
          ∃ n t : ℕ, ∃ ST : RGTorusPatchSupport T n t,
            n = P.1.card ∧
            ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
              ∀ (A : RGTorusEdgeOrbit T → ℂ) (ρ : ℝ), (∀ e, ‖A e‖ ≤ ρ) →
                let det := (rgTorusPatchMatrix ST
                  (torusEntropyPatches_actualBerezinPatchKernel T w y)).det
                Real.exp ((freeDimerPressure w - η) * P.1.card) ≤ ‖det‖ ∧
                ‖(rgTorusLabelledFatCoefficient D β hβ ξ hξ hT C w y P *
                    rgTorusPatternSourceMultiplier P A) / det‖ ≤
                  Real.exp ((D.epsilon β + ρ - (freeDimerPressure w - η)) * P.1.card) := by
  filter_upwards [torusFirstTrees_actualFatPatchSelection_of_externalInputs
    D hparity hexistence w η hη] with β hpatch
  intro hβ
  obtain ⟨N₀, hselect⟩ := hpatch hβ
  refine ⟨N₀, ?_⟩
  intro ξ hξ C T hT hN P hP
  obtain ⟨_, _, n, t, _, ST, hn, _, _, _, _, _, _, hgain⟩ :=
    hselect ξ hξ C T hT hN P hP
  refine ⟨n, t, ST, hn, ?_⟩
  intro y hy0 hy1 hy2 A ρ hA det
  have hy : ∀ j, ‖y j‖ = 1 := by
    intro j
    fin_cases j
    · simpa [hy0]
    · exact hy1
    · exact hy2
  have hdet : Real.exp ((freeDimerPressure w - η) * P.1.card) ≤ ‖det‖ :=
    (hgain y hy0 hy1 hy2).1
  have hcoef : ‖rgTorusLabelledFatCoefficient D β hβ ξ hξ hT C w y P‖ ≤
      Real.exp (D.epsilon β * P.1.card) := by
    rw [rgTorusLabelledFatCoefficient, norm_mul]
    have hpart : ‖((C.torusFatPart T hT P : ℝ) : ℂ)‖ ≤ D.torusFatEnvelope β ξ T hT P := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using C.torus_fat_bound T hT P
    calc
      _ ≤ D.torusFatEnvelope β ξ T hT P * 1 :=
        mul_le_mul hpart (rgBerezinPatternEdgeProduct_norm_le_one w y hy P)
          (norm_nonneg _) (norm_nonneg _ |>.trans hpart)
      _ ≤ _ := by simpa [rgTorusPatternSize] using D.torus_fat_envelope β hβ ξ hξ T hT P
  have hsource := rgTorusPatternSourceMultiplier_norm_le P A P.1 ρ
    (fun e _ => hA e) (fun _ he hne => (hne he).elim)
  rw [Finset.inter_self] at hsource
  refine ⟨hdet, ?_⟩
  rw [norm_div, norm_mul]
  calc
    _ ≤ (Real.exp (D.epsilon β * P.1.card) * Real.exp (ρ * P.1.card)) /
          Real.exp ((freeDimerPressure w - η) * P.1.card) :=
      div_le_div₀ (by positivity)
        (mul_le_mul hcoef hsource (norm_nonneg _) (Real.exp_pos _).le) (Real.exp_pos _) hdet
    _ = _ := by rw [← Real.exp_add, ← Real.exp_sub]; congr 1; ring

end TiltedIsing.Impl.RG

end
