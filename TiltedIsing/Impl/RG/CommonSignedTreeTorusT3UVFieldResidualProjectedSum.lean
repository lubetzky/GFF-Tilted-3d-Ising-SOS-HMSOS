-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldResidualModalSum

/-! # Project the pinned modal sum after recovering the two half coefficients -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge
open scoped Classical

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]
local notation "M[" T "]" => Fin 4 × AddChar Q[T] ℂ

/-- The mode picked by a receiving slot is independent of its black or
white orientation. -/
@[expose] noncomputable def physicalT3UVResidualSlotMode {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (a : M[T]) : Fin G.modes :=
  G.grid.symm (infraredLabelFlavor a.1, a.2)

private theorem residual_projection_gridField {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (D : AdaptedInfraredCutoffData)
    (a : M[T]) :
    let I := coefficientRgRetainedCutoffModes D 0
      (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist D) ∘ G.grid)
    let v := finiteVolumeBBFGridField Γ[T] G.grid a.1 a.2
    G.projection D 0 v = if physicalT3UVResidualSlotMode G a ∈ I then v else 0 := by
  intro I v
  let i := physicalT3UVResidualSlotMode G a
  change finiteVolumeActiveModeProjection I v = if i ∈ I then v else 0
  by_cases hc : a.1.val % 2 = 0 <;> by_cases hi : i ∈ I <;>
    simp [v, finiteVolumeBBFGridField, hc, ← show i = G.grid.symm
      (infraredLabelFlavor a.1,a.2) from rfl, hi]

private theorem residual_projection_pair {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (D : AdaptedInfraredCutoffData)
    (i : Fin G.modes) :
    let I := coefficientRgRetainedCutoffModes D 0
      (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist D) ∘ G.grid)
    ExteriorAlgebra.map (G.projection D 0) (pair i i) =
      if i ∈ I then pair i i else 0 := by
  intro I
  have hB : G.projection D 0 (blackVector i) = if i ∈ I then blackVector i else 0 :=
    finiteVolumeActiveModeProjection_black I i
  have hW : G.projection D 0 (whiteVector i) = if i ∈ I then whiteVector i else 0 :=
    finiteVolumeActiveModeProjection_white I i
  change ExteriorAlgebra.map (G.projection D 0)
    (ExteriorAlgebra.ι ℂ (blackVector i) * ExteriorAlgebra.ι ℂ (whiteVector i)) = _
  rw [map_mul, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι, hB, hW]
  split_ifs <;> simp [pair, psiB, psiW, blackVector, whiteVector]

/-- A quadratic receiving row whose conserving symbols have only the
diagonal modal entries yields the projected deterministic bilinear. -/
theorem physicalT3_uvReceivingRowPolynomial_project_eq_of_modalSymbols
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData) (R : FiniteVolumeJetIndex Γ[T] → ℂ) (c : Fin G.modes → ℂ) :
    let I := coefficientRgRetainedCutoffModes D 0
      (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist D) ∘ G.grid)
    let q (b : M[T]) := finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist D)
      (infraredLabelFlavor b.1, b.2)
    let sym (n : ℕ) (a : Fin (n+2) → M[T]) :=
      finiteVolumeJetRowSymbol Γ[T] (fun n b x => R ⟨n,b,x⟩) n (Prod.fst ∘ a) (q ∘ a)
    let recp (n : ℕ) (a : Fin (n+2) → M[T]) :=
      InfraredReciprocalMomentum (∑ l, infraredPhysicalMomenta D.shell.p
        (Prod.fst ∘ a) (q ∘ a) l)
    (∀ n, 0 < n → ∀ a, sym n a = 0) →
    (∀ a, recp 0 a → (∀ l, physicalT3UVResidualSlotMode G (a l) ∈ I) →
      (¬ ∃ i b, a = physicalT3UVResidualModeWord G i b) → sym 0 a = 0) →
    (∀ i, i ∈ I → ∀ b, let a := physicalT3UVResidualModeWord G i b
      recp 0 a ∧ sym 0 a = if b then -c i else c i) →
    ExteriorAlgebra.map (G.projection D 0) (physicalT3NativeUVReceivingRowPolynomial G D R) =
      ExteriorAlgebra.map (G.projection D 0) (bilinearForm G.modes (Matrix.diagonal c)) := by
  intro I q sym recp hHigh hOff hDiag
  let ψ (a : M[T]) := finiteVolumeBBFGridField Γ[T] G.grid a.1 a.2
  let e := ExteriorAlgebra.map (G.projection D 0)
  let f (n : ℕ) (a : Fin (n+2) → M[T]) :=
    if recp n a then ((Fintype.card Q[T] : ℂ) / ((n+2).factorial : ℂ) * sym n a) •
      ExteriorAlgebra.ιMulti ℂ (n+2) (ψ ∘ a) else 0
  change e (∑ n ∈ Finset.range (2*G.modes), ∑ a, f n a) =
    e (bilinearForm G.modes (Matrix.diagonal c))
  have hPair (i : Fin G.modes) : e (pair i i) = if i ∈ I then pair i i else 0 :=
    residual_projection_pair G D i
  by_cases hG : G.modes = 0
  · have hEmpty : IsEmpty (Fin G.modes) := ⟨fun i => Nat.not_lt_zero i.val (hG ▸ i.isLt)⟩
    simp [hG, bilinearForm, Finset.range_zero]
  have hZero : 0 ∈ Finset.range (2*G.modes) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single 0]
  · rw [map_sum]
    let d (i : Fin G.modes) := if i ∈ I then c i else 0
    have hApply : e (bilinearForm G.modes (Matrix.diagonal c)) =
        bilinearForm G.modes (Matrix.diagonal d) := by
      simp only [bilinearForm, map_sum, map_smul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst j
        rw [hPair]
        by_cases hi : i ∈ I <;> simp [d, hi]
      · simp [Matrix.diagonal_apply_ne _ hij]
    rw [hApply]
    apply physicalT3_uvPlanarResidual_sum_modeWords G (fun a => e (f 0 a)) d
    · intro a ha
      by_cases hp : recp 0 a
      · simp only [f, ite_eq_left hp]
        by_cases ht : ∀ l, physicalT3UVResidualSlotMode G (a l) ∈ I
        · rw [hOff a hp ht ha, mul_zero, zero_smul, map_zero]
        · push Not at ht
          obtain ⟨l,hl⟩ := ht
          have hSlot : G.projection D 0 (ψ (a l)) = 0 := by
            rw [residual_projection_gridField, ite_eq_right hl]
          rw [map_smul, ExteriorAlgebra.map_apply_ιMulti, AlternatingMap.map_coord_zero _ l hSlot, smul_zero]
      · simp [f, hp]
    · intro i b
      have hMode (l : Fin 2) : physicalT3UVResidualSlotMode G (physicalT3UVResidualModeWord G i b l) = i := by
        have hfB : ∀ w : Fin 2, infraredLabelFlavor (jetBlackLabel w) = w := by
          intro w
          apply Fin.ext
          simp [infraredLabelFlavor, jetBlackLabel]
        have hfW : ∀ w : Fin 2, infraredLabelFlavor (jetWhiteLabel w) = w := by
          intro w
          apply Fin.ext
          change (2*w.val+1)/2 = w.val
          omega
        cases b <;> fin_cases l <;>
          simp [physicalT3UVResidualSlotMode, physicalT3UVResidualModeWord, hfB, hfW]
      by_cases hi : i ∈ I
      · obtain ⟨hp,hs⟩ := hDiag i hi b
        have hW : f 0 (physicalT3UVResidualModeWord G i b) = (c i / 2) • pair i i := by
          simp only [f, ite_eq_left hp, hs]
          let B := finiteVolumeBBFGridField Γ[T] G.grid (jetBlackLabel (G.grid i).1) (G.grid i).2
          let W := finiteVolumeBBFGridField Γ[T] G.grid (jetWhiteLabel (G.grid i).1) (G.grid i).2
          cases b
          · have hOrder : ψ ∘ physicalT3UVResidualModeWord G i false = ![B,W] := by
              funext l
              fin_cases l <;> rfl
            rw [hOrder]
            exact physicalT3_uvPlanarResidual_blackFirst_weightedWedge G i (c i)
          · have hOrder : ψ ∘ physicalT3UVResidualModeWord G i true = ![W,B] := by
              funext l
              fin_cases l <;> rfl
            rw [hOrder]
            exact physicalT3_uvPlanarResidual_whiteFirst_weightedWedge G i (c i)
        simp only [hW, map_smul, hPair, ite_eq_left hi, d]
      · by_cases hp : recp 0 (physicalT3UVResidualModeWord G i b)
        · have hSlot :
              G.projection D 0 (ψ (physicalT3UVResidualModeWord G i b 0)) = 0 := by
            rw [residual_projection_gridField, hMode, ite_eq_right hi]
          simp only [f, ite_eq_left hp, d, ite_eq_right hi, zero_div, zero_smul, e, map_smul,
            ExteriorAlgebra.map_apply_ιMulti]
          rw [AlternatingMap.map_coord_zero _ 0 hSlot, smul_zero]
        · simp [f, hp, d, hi]
  · intro n _ hn
    apply Finset.sum_eq_zero
    intro a _
    by_cases hp : recp n a <;> simp [f, hp, hHigh n (Nat.pos_of_ne_zero hn)]
  · exact fun h => (h hZero).elim

end TiltedIsing.Impl.RG.Packet3
