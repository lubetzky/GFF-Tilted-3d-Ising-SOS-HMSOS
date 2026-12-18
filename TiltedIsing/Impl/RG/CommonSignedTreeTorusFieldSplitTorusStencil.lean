-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitTorusPatch
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangePatchSlots
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeLongRows
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangePhysicalCofactor
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangePatchWinding
import Mathlib.Tactic

/-! # The native torus patch with an emitted minor -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Matrix Transfer
open scoped Classical InnerProductSpace

/-- The torus covariance alone supplies the full patch determinant bound.
Each complete stencil gives its unit delta. Only incomplete stencils and
the selected and emitted slots incur their respective additional factors. -/
theorem physicalField_torusPatchResidual_of_stencilMass
    {T : RGTorusShape} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (O : AdaptedInfraredCutoffData) (j₀ : Fin 2)
    (w : LiquidHoneycombWeights) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    {p q : ℕ} {n t : V → ℕ} (P : ∀ v, RGTorusPatchSupport T (n v) (t v))
    (e : Fin p ≃ Σ v, Fin (n v))
    (tree : Finset (ForestPair V)) (b z : Fin p → V)
    (slotsB slotsW : Fin q ↪ Fin p) (he : ∀ a, (e a).1 = b a)
    (h : ContractionHistory q tree.toList.length)
    (xB xW : ∀ v, Fin (n v) → HexCoord) (zB : Fin p → HexCoord)
    (hx : ∀ v a, (xB v a : HexCoord ⧸ rgPeriodLattice T.basis) = ((P v).black a).val.1)
    (hz : ∀ v a, (xW v a : HexCoord ⧸ rgPeriodLattice T.basis) = ((P v).white a).val.1)
    (bad : Finset (Fin p))
    (hcomplete : ∀ a ∉ bad, let v := (e a).1; let l := (e a).2
      (P v).patch l ≠ none ∧ ∀ d, ∃ l', (P v).patch l' = (P v).patch l ∧
        xW v l' = xB v l + honeycombOffset d)
    {η M A₀ : ℝ} (hη : 0 < η) (hM : 0 ≤ M) (hA₀ : 0 ≤ A₀)
    (hA₀η : Real.sqrt A₀ ≤ η/4)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Matrix (Fin p) (Fin p) ℂ) (U W : Fin p → H)
    (hC : ∀ i j, C i j = ⟪U i,W j⟫_ℂ)
    (hU : ∀ i, ‖U i‖ ≤ M) (hW : ∀ j, ‖W j‖ ≤ M) :
    let Q := HexCoord ⧸ torusFirstStepModePeriodLattice T
    let π := torusFirstStepModeQuotientEquiv T ∘
      (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
    let m := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O j₀
    (∀ a k, C a k = torusFirstStepModeGauge y *
      torusFirstStepMovingPeriodicRow T y m (π (xW (e a).1 (e a).2) - π (zB k))) →
    ((Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      ∑ χ : AddChar Q ℂ, ‖(fun k => kasteleynSymbol w k * m k - 1)
        (torusFirstStepActualModeMomentum y χ)‖) ≤ A₀ →
    ‖outerResidualIntegral tree (b ∘ slotsB) (z ∘ slotsW) h (C.submatrix slotsB slotsW)‖ *
      (∏ v, ‖(rgTorusPatchMatrix (P v)
        (torusEntropyPatches_actualBerezinPatchKernel T w y)).det‖) ≤
      (Real.exp (η*p) * (1+(4*(1+M)/η)*(3*M))^bad.card) *
        Real.exp (4 * (p-q+tree.toList.length : ℕ)) * (4 : ℝ)^(p-q+tree.toList.length) := by
  classical
  letI patchDecidableEq : DecidableEq V := fun a b => Classical.propDecidable (a = b)
  intro Q π m hFourier hmass
  let A := vacuumFirstChangeLeftPatch P e w y
  let x (a : Fin p) := xB (e a).1 (e a).2
  have hy (d : Fin 3) : ‖y d‖ = 1 := by
    fin_cases d
    · simp [hy₀]
    · exact hy₁
    · exact hy₂
  have hA : ∀ a k, A a k ≠ 0 → b a = b k := by
    intro a k hne
    rw [← he a,← he k]
    by_contra hdiff
    apply hne
    cases ha : e a with
    | mk v i =>
      cases hk : e k with
      | mk u l =>
        simp only [ha,hk] at hdiff
        simp only [A,vacuumFirstChangeLeftPatch,Matrix.submatrix_apply,ha,hk]
        let K v := rgTorusPatchMatrix (P v) (torusEntropyPatches_actualBerezinPatchKernel T w y)
        exact Matrix.blockDiagonal'_apply_ne K i l (show v ≠ u from hdiff)
  have hbounds := vacuumFirstChangeLeftPatch_bounds P e w y hy
  obtain ⟨D,F,hDF,hD,hF⟩ := vacuumFirstChange_periodicRow_gram_of_mass T y
    (fun k => kasteleynSymbol w k * m k - 1) hA₀ hmass
  let complete (p : Σ v, Fin (n v)) :=
    (P p.1).patch p.2 ≠ none ∧ ∀ d, ∃ l', (P p.1).patch l' = (P p.1).patch p.2 ∧
      xW p.1 l' = xB p.1 p.2 + honeycombOffset d
  have hAt (v : V) (l : Fin (n v)) (ha : e.symm ⟨v,l⟩ ∉ bad) : complete ⟨v,l⟩ := by
    have h := hcomplete _ ha
    change complete (e (e.symm ⟨v,l⟩)) at h
    rwa [Equiv.apply_symm_apply] at h
  have hX (v : V) (l : Fin (n v)) : x (e.symm ⟨v,l⟩) = xB v l :=
    congrArg (fun p : Σ v, Fin (n v) => xB p.1 p.2) (e.apply_symm_apply ⟨v,l⟩)
  have hY (v : V) (l : Fin (n v)) :
      xW (e (e.symm ⟨v,l⟩)).1 (e (e.symm ⟨v,l⟩)).2 = xW v l :=
    congrArg (fun p : Σ v, Fin (n v) => xW p.1 p.2) (e.apply_symm_apply ⟨v,l⟩)
  have hgoodC : ∀ a ∉ bad, ∀ k, (A*C) a k =
      (if π (x a) = π (zB k) then 1 else 0) + ⟪D (π (x a)),F (π (zB k))⟫_ℂ := by
    intro a ha k
    obtain ⟨v,l,hl⟩ : ∃ v l, a = e.symm ⟨v,l⟩ := by
      cases h : e a with
      | mk v l => exact ⟨v,l,(e.symm_apply_eq.mpr h.symm).symm⟩
    subst a
    have hComplete := hAt v l ha
    have hi : ∀ d, ∃ l', (P v).patch l' = (P v).patch l ∧
        ((P v).white l').val = quotientNeighbor (rgPeriodLattice T.basis) ((P v).black l).val d := by
      intro d
      obtain ⟨l',hl',he'⟩ := hComplete.2 d
      refine ⟨l',hl',Prod.ext ?_ ?_⟩
      · simp only [quotientNeighbor,((P v).black l).property,ite_true]
        rw [← hz,he',← hx]
        rfl
      · simp [quotientNeighbor,((P v).black l).property,((P v).white l').property]
    change (A*C) (e.symm ⟨v,l⟩) k = _
    rw [vacuumFirstChangeLeftPatch_mul_apply P e w y C v l k,hX]
    simp_rw [hFourier,hY]
    have hpc := physicalVacuumFirstChange_quotientLeftStencil_eq (P v) w y hy₀ hy₁ hy₂ l
      hComplete.1 hi m (π (zB k))
    have hbasis : (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T))
        (torusFirstStepModeCoordinates (honeycombOffset 2)) = 0 := by
      rw [show honeycombOffset (2 : Fin 3) = (0 : HexCoord) from rfl,map_zero,map_zero]
    simp only [hbasis,add_zero,← hx,← hz] at hpc
    have heq : torusFirstStepMovingPeriodicRow T y (fun k => kasteleynSymbol w k * m k)
        (π (xB v l) - π (zB k)) =
        (if π (xB v l) = π (zB k) then 1 else 0) +
          torusFirstStepMovingPeriodicRow T y (fun k => kasteleynSymbol w k * m k - 1)
            (π (xB v l) - π (zB k)) := by
      rw [← physicalVacuumFirstChange_periodicStencil_sub_delta]
      by_cases hz' : π (xB v l) = π (zB k) <;> simp [hz',sub_eq_zero]
    change _ = (if π (xB v l) = π (zB k) then 1 else 0) +
      ⟪D (π (xB v l)),F (π (zB k))⟫_ℂ
    rw [← hDF]
    exact hpc.trans heq
  have hbound := physicalField_outerResidual_mul_leftPatchDet_le_of_completeStencil
    tree b z slotsB slotsW h C A hA (π ∘ x) (π ∘ zB) bad hη hM (by norm_num : (0 : ℝ) ≤ 3)
    hbounds.1 hbounds.2 (D ∘ π ∘ x) (F ∘ π ∘ zB)
    U W hC hU hW (fun a => (hD _).trans (hA₀η.trans (by linarith)))
    (fun k => (hF _).trans hA₀η) hgoodC
  simpa only [A,vacuumFirstChangeLeftPatch_det,norm_prod,show (3 : ℝ)+1 = 4 by norm_num] using hbound

end TiltedIsing.Impl.RG.Packet3

