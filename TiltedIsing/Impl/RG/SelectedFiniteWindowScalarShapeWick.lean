-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOccurrence
public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledHistories
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusIdentity
import TiltedIsing.Impl.Reference.PlaneOrientation

/-! # The Wick density in the order carried by the selected scalar shape -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

private theorem scalarShape_insertion_fastWedge
    (c L T : ℝ) (a : ℂ) (d : SelectedP180ScalarShape)
    (y : ∀ i, Pos (d.fields i) (d.sources i)) (E : Fin 2 → ℝ × ℝ) :
    let A := selectedPlaneOccurrenceFamily d
    let dir (i : Fin (d.r+1)) (l : Fin (d.fields i)) := selectedPlaneDirections (d.legs i l)
    let pos (z : JetKernelOneStepInputSlots d.fields) := y z.1 (.inl z.2)
    let b (k : Fin d.q) := d.pick (.inl k)
    let e (k : Fin d.q) := d.pick (.inr (.inl k))
    let X := GeneratorSpace (irDim c L)
    let B (h : Fin d.q) (l : Fin (irDim c L)) :=
      nativeOrdinaryOccurrenceJet c L T a (selectedPlaneBlackColour d h,true)
        ((dir (b h).1 (b h).2).map E) (pos (b h)) (phiIdx l false)
    let V (k : Fin d.q) (l : Fin (irDim c L)) :=
      nativeOrdinaryOccurrenceJet c L T a (selectedPlaneWhiteColour d k,false)
        ((dir (e k).1 (e k).2).map E) (pos (e k)) (phiIdx l true)
    let F := (firstStepGaussianLinearGeneratorMap B V).prodMap (LinearMap.id : X →ₗ[ℂ] X)
    let v := gaussianPhysicalSourceVectors (m := d.q) (q := d.q) id id (Fin.elim0 : Fin 0 → X)
    ∀ i, A.insertion (F ∘ v) i =
      ExteriorAlgebra.ιMulti ℂ (d.fields i) (fun l =>
        (nativeOrdinaryFastJet c L T a (d.legs i l).1 ((dir i l).map E) (y i (.inl l)), (0 : X))) := by
  classical
  intro A dir pos b e X B V F v i
  let enum := slotEnum d.q 0
  let index := jetKernelOneStepInputEnum d.fields
  let σ := (enum.symm.trans d.pick).trans index
  have hA : A = firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily d.fields) σ := rfl
  let W (p : JetKernelOneStepInputSlots d.fields) : X × X :=
    (nativeOrdinaryFastJet c L T a (d.legs p.1 p.2).1 ((dir p.1 p.2).map E) (pos p), 0)
  have hvec (p : Fin (d.q+d.q+0)) : F (v p) = W (d.pick (enum.symm p)) := by
    obtain ⟨k,rfl⟩ := enum.surjective p
    rw [enum.symm_apply_apply]
    rcases k with k | k | k
    · have hk := slotEnum_inl d.q 0 k
      change enum (.inl k) = _ at hk
      rw [hk]
      simp only [v, gaussianPhysicalSourceVectors, Fin.append_left, id]
      have hc : (d.legs (b k).1 (b k).2).1 = (selectedPlaneBlackColour d k, true) :=
        Prod.ext rfl (d.black k)
      change F (blackVector k, 0) = W (b k)
      simp [F, W, B, hc, nativeOrdinaryFastJet]
    · have hk := slotEnum_inr_inl d.q 0 k
      change enum (.inr (.inl k)) = _ at hk
      rw [hk]
      simp only [v, gaussianPhysicalSourceVectors, Fin.append_left, Fin.append_right, id]
      have hc : (d.legs (e k).1 (e k).2).1 = (selectedPlaneWhiteColour d k, false) :=
        Prod.ext rfl (d.white k)
      change F (whiteVector k, 0) = W (e k)
      simp [F, W, V, hc, nativeOrdinaryFastJet]
    · exact k.elim0
  change A.insertion (F ∘ v) i = ExteriorAlgebra.ιMulti ℂ (d.fields i) (fun l => W ⟨i,l⟩)
  rw [hA, show F ∘ v = ((W ∘ index.symm) ∘ σ) from funext fun p => by
      rw [Function.comp_apply, hvec]
      simp [σ]]
  rw [firstTreeOccurrenceRelabel_insertion]
  simp only [GaussianOccurrenceFamily.insertion, jetKernelOneStepInputFamily,
      jetKernelOneStepInputWords, ExteriorAlgebra.ιMulti_apply, List.map_ofFn, Function.comp_def, index,
      Equiv.symm_apply_apply]

/-- The scalar cumulant may use the black and white indices of the
selected occurrence shape directly. Its Wick sign is the one of
that very enumeration, before any change to a canonical role order. -/
theorem packet8_finiteWindowScalarShape_eq_wickDensities
    (w : Window) (g : ℝ) (j : ℕ) [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    (d : SelectedP180ScalarShape) (y : ∀ i, Pos (d.fields i) (d.sources i)) :
    let A := selectedPlaneOccurrenceFamily d
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
    let C := (packet7C3Parameters w.D).shellCovariance c w.L j (zAt w g j)
    let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
    let dir (i : Fin (d.r+1)) (l : Fin (d.fields i)) := selectedPlaneDirections (d.legs i l)
    let pos (z : JetKernelOneStepInputSlots d.fields) := y z.1 (.inl z.2)
    let b (k : Fin d.q) := d.pick (.inl k)
    let e (k : Fin d.q) := d.pick (.inr (.inl k))
    let M := (selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L).covariance
      (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d) (pos ∘ b) (pos ∘ e)
      (fun k => dir (b k).1 (b k).2) (fun k => dir (e k).1 (e k).2)
    scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (fun i => ExteriorAlgebra.ιMulti ℂ (d.fields i) (fun l =>
        (nativeOrdinaryFastJet c w.L T a (d.legs i l).1 ((dir i l).map E) (y i (.inl l)),
          (0 : GeneratorSpace (irDim c w.L))))))) =
      ∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
        nativePositionHistoryDensity A M H.1.val H.2.val := by
  classical
  intro A c T a C E dir pos b e M
  let X := GeneratorSpace (irDim c w.L)
  let σ := ((slotEnum d.q 0).symm.trans d.pick).trans (jetKernelOneStepInputEnum d.fields)
  have hA : A = firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily d.fields) σ := rfl
  have heven : ∀ i, Even (A.words i).length := by
    rw [hA]
    exact firstTreeOccurrenceRelabel_even _ _ (fun i => by
      simpa [jetKernelOneStepInputFamily, jetKernelOneStepInputWords] using d.fields_even i)
  have H := nativeOrdinaryLabelledCumulant_eq_signedHistories c w.L T a C A heven
    (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d) (pos ∘ b) (pos ∘ e)
    (fun k => (dir (b k).1 (b k).2).map E) (fun k => (dir (e k).1 (e k).2).map E)
    (Fin.elim0 : Fin 0 → X)
  let wFast (i : Fin (d.r+1)) := ExteriorAlgebra.ιMulti ℂ (d.fields i) (fun l =>
    (nativeOrdinaryFastJet c w.L T a (d.legs i l).1 ((dir i l).map E) (y i (.inl l)), (0 : X)))
  have hW := funext (scalarShape_insertion_fastWedge c w.L T a d y E)
  change A.insertion _ = wFast at hW
  have hCombined := H.trans (signedHistories_eq_unitDensities A M (Fin.elim0 : Fin 0 → X))
  have hPlaced := (congrArg (gaussianCovarianceJointCumulant (Matrix.diagonal C)) hW).symm.trans
    hCombined
  change scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C) wFast)) = _
  rw [hPlaced, ExteriorAlgebra.ιMulti_zero_apply, map_smul, map_one, map_smul, scalarPart_one,
    smul_eq_mul, mul_one]
  simp only [referenceUV_markedDensity_eq_nativePositionHistoryDensity, retainedGenerator_coord_eq_one, mul_one]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
