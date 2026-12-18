-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneChildQueryMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneTupleWindowMass
import TiltedIsing.Impl.RG.JetKernelOneStepWeightGluing
import Mathlib.Tactic

/-! # Pinned child queries of the original bare-fast production rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

private theorem windowOutput_colour {d : ℕ} (sites : ℕ ≃ HexCoord)
    (j : Fin (2*d)) :
    (firstTreeWindowOutput sites d j).1 = if d ≤ j.val then 1 else 0 := by
  by_cases hj : j.val < d
  · simp only [firstTreeWindowOutput, hj, dite_true, Nat.not_le.mpr hj, ite_false]
  · simp only [firstTreeWindowOutput, hj, dite_false, Nat.le_of_not_gt hj, ite_true]

/-- A nonzero original production row uses exactly the output support of
its ordered basis word, with the colour of each original emitted slot. -/
theorem uvPlaneTuple_windowRow_output_of_ne_zero
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weights : LiquidHoneycombWeights) {r n d : ℕ} (fast emit : Pt → ℂ)
    (site : Fin n → Pt) (loc : HexVertex → Fin n) (sites : ℕ ≃ HexCoord) (u : ℂ)
    (inputs : Finset TorusFirstTreesPlanarInput) (I : Finset (Fin (2*d)))
    (P : Fin (r+1) → ↥inputs) (z : PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) d) :
    let R := physicalT3PlaneOuterOrderRows D β ξ weights (fun a b => fast (site a - site b))
      loc (uvUnaryPlaneWindowEmit site sites u emit) inputs r [] I
    let H := UVPlaneFastTupleHistory.ofProduction z
    R.amplitude ⟨P, Fin.elim0, z⟩ ≠ 0 →
      (I = Finset.univ.image z.2.2.2 ∧ I.card = H.degree) ∧
        ∀ i : Fin H.degree, (firstTreeWindowOutput sites d (z.2.2.2 i)).1 =
          if (H.emitter i).2.2 then 1 else 0 := by
  intro R H h
  let wave (i : Fin H.degree) :=
    let x := (H.emitter i).2
    uvUnaryPlaneWindowEmit site sites u emit
      (if x.2 then whiteVector (loc x) else blackVector (loc x)) (z.2.2.2 i)
  let V := (monomialBasis d).coord I
    (ExteriorAlgebra.ιMulti ℂ H.degree (fun i => Pi.single (z.2.2.2 i) 1))
  have hfactor : ∃ a : ℂ, R.amplitude ⟨P, Fin.elim0, z⟩ = a * ((∏ i, wave i) * V) := by
    unfold R physicalT3PlaneOuterOrderRows PhysicalT3PlaneRows.bind
    dsimp only
    unfold torusFirstStepBBFCoordinateEntry torusFirstStepBBFCoordinateSummand
    dsimp only
    have factor (a b L V₀ : ℂ) : ∃ k : ℂ, a * ((b * L) * V₀) = k * (L * V₀) :=
      ⟨a * b, by ring⟩
    exact factor _ _ (∏ i, wave i) V
  obtain ⟨a, ha⟩ := hfactor
  have hv : V ≠ 0 := by
    intro hz
    apply h
    rw [ha, hz, mul_zero, mul_zero]
  have hprod : (∏ i, wave i) ≠ 0 := by
    intro hz
    apply h
    rw [ha, hz, zero_mul, mul_zero]
  have hI : I = Finset.univ.image z.2.2.2 := by
    by_contra hne
    apply hv
    apply norm_le_zero_iff.mp
    have hf : (Pi.basisFun ℂ (Fin (2*d))) ∘ z.2.2.2 =
        (fun i : Fin H.degree => Pi.single (z.2.2.2 i) 1) := by
      funext i
      exact Pi.basisFun_apply ℂ (Fin (2*d)) (z.2.2.2 i)
    have hn := firstTreeExternalBasisWord_coord_norm z.2.2.2 I
    rw [hf, ite_eq_right hne] at hn
    exact hn
  have hinj : Function.Injective z.2.2.2 := by
    by_contra hno
    apply hv
    unfold V
    have hz : ExteriorAlgebra.ιMulti ℂ H.degree (fun i => Pi.single (z.2.2.2 i) 1) = 0 :=
      AlternatingMap.map_eq_zero_of_not_injective _ _ (fun hf =>
        hno (Function.Injective.of_comp (f := fun j => Pi.single j (1 : ℂ)) hf))
    rw [hz, map_zero]
  refine ⟨⟨hI, ?_⟩, fun i => ?_⟩
  · rw [hI, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    rfl
  · have hw := Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i)
    unfold wave at hw
    dsimp only at hw
    rw [uvUnaryPlaneWindowEmit_apply] at hw
    have hc : (H.emitter i).2.2 = decide (d ≤ (z.2.2.2 i).val) := by
      by_contra hc
      exact hw (ite_eq_right hc)
    simp only [windowOutput_colour, hc, decide_eq_true_eq]

/-- The diameter in an ordered query equals the diameter in its
original emitted word when both have the same set of spatial sites. -/
theorem uvPlaneChild_positionWeight_eq_of_support
    {n m d : ℕ} (sites : ℕ ≃ HexCoord) (I : Finset (Fin (2*d)))
    (output : Fin m → Fin (2*d)) (α : Fin n → Fin 4) (x : Fin n → Pt)
    (hI : I = Finset.univ.image output)
    (hq : Finset.univ.image (initialEndpoint_originalTuple α (fun i => -x i)) =
      I.image (firstTreeWindowOutput (uvPlaneSupportSites sites) d))
    (κ s : ℝ) :
    jetPositionWeight κ s x =
      jetPositionWeight κ s (fun i => torusFirstStepModeCoordinates
        (firstTreeWindowOutput sites d (output i)).2) := by
  let y (i : Fin m) := torusFirstStepModeCoordinates
    (firstTreeWindowOutput sites d (output i)).2
  have hrange : Set.range x = Set.range y := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      have hi : initialEndpoint_originalTuple α (fun i => -x i) i ∈
          I.image (firstTreeWindowOutput (uvPlaneSupportSites sites) d) := by
        rw [← hq]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      rw [hI, Finset.image_image] at hi
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
      refine ⟨j, neg_inj.mp ?_⟩
      have he := congrArg Prod.snd hj
      rwa [Function.comp_apply, uvPlaneSupportSites_windowOutput] at he
    · rintro ⟨j, rfl⟩
      have hj : firstTreeWindowOutput (uvPlaneSupportSites sites) d (output j) ∈
          Finset.univ.image (initialEndpoint_originalTuple α (fun i => -x i)) := by
        rw [hq, hI]
        exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hj
      refine ⟨i, neg_inj.mp ?_⟩
      have he := congrArg Prod.snd hi
      rwa [uvPlaneSupportSites_windowOutput] at he
  have hscaled : Set.range (rgIntegerDisplacement ∘ x) =
      Set.range (rgIntegerDisplacement ∘ y) := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := hrange ▸ (Set.mem_range_self i : x i ∈ Set.range x)
      exact ⟨j, congrArg rgIntegerDisplacement hj⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨i, hi⟩ := hrange.symm ▸ (Set.mem_range_self j : y j ∈ Set.range y)
      exact ⟨i, congrArg rgIntegerDisplacement hi⟩
  unfold jetPositionWeight
  change Real.exp (κ * Real.sqrt (s * jetPositionDiameter x)) =
    Real.exp (κ * Real.sqrt (s * jetPositionDiameter y))
  rw [jetKernelOneStep_diameter_eq_range x, jetKernelOneStep_diameter_eq_range y]
  exact congrArg (fun S => Real.exp (κ * Real.sqrt (s * Metric.diam S))) hscaled

end TiltedIsing.Impl.RG.Packet3
