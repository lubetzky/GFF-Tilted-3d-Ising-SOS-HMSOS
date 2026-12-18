-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryChartFamilyShift
public import TiltedIsing.Impl.Transfer.SosPhysicalHistoryAtomShift

/-! # The exact chart action on the finite diagonal Gibbs atoms -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private theorem completeObservation_shift_of_rebase
    {n a b : ℕ+} {β r : ℝ} {o : DiagonalPoint}
    {φ ψ : PeriodicTorusSurface n a b}
    (hφ : IsMonotoneSurface φ.1) (hψ : IsMonotoneSurface ψ.1)
    (v : Cube) (B : SosEnlargedCoefficientScales n a b β)
    (h : twoStepHistory n a b φ hφ) (h' : twoStepHistory n a b ψ hψ)
    (e : sosLocalitySurfaceShift v φ = ψ)
    (he : sosLocalityHistoryRebase e (sosLocalityHistoryShift v h) = h')
    (C : SosPhysicalRadiusHistoryChart φ β r o)
    (D : SosPhysicalRadiusHistoryChart ψ β r (o + realHex (-diagProj v)))
    (A : Finset HexVertex) :
    D.completeObservation hψ B (A.image (translateHex (-diagProj v))) h' =
      Option.map (fun F => F.image (SosPlanarHistoryCode.spatialShift v))
        (C.completeObservation hφ B A h) := by
  subst ψ
  cases he
  exact sosPhysicalRadiusHistoryChart_completeObservation_shift hφ v B h A C D

private theorem completeObservation_codeAction_eq_of_diagProj
    {n a b : ℕ+} {β r : ℝ} {o : DiagonalPoint}
    {φ : PeriodicTorusSurface n a b} (hφ : IsMonotoneSurface φ.1)
    (B : SosEnlargedCoefficientScales n a b β)
    (C : SosPhysicalRadiusHistoryChart φ β r o)
    (h : twoStepHistory n a b φ hφ) (A : Finset HexVertex)
    (v w : Cube) (he : diagProj v = diagProj w) :
    Option.map (fun F => F.image (SosPlanarHistoryCode.spatialShift v))
        (C.completeObservation hφ B A h) =
      Option.map (fun F => F.image (SosPlanarHistoryCode.spatialShift w))
        (C.completeObservation hφ B A h) := by
  cases hF : C.completeObservation hφ B A h with
  | none => rfl
  | some F =>
    obtain ⟨V, _, hVF⟩ := C.exists_liftedFamily_of_completeObservation hφ B h A F hF
    change some (F.image (SosPlanarHistoryCode.spatialShift v)) = some _
    apply congrArg (fun S : Finset SosPlanarHistoryCode => some S)
    change F.image (SosPlanarHistoryCode.spatialShift v) =
      F.image (SosPlanarHistoryCode.spatialShift w)
    rw [hVF, Finset.image_image, Finset.image_image]
    apply Finset.image_congr
    intro P _
    have hp := (sosPlanarWindowCollection_member C.tiles V.1 P).1
    exact sosPlanarNormalizedHistoryCode_spatialShift_eq_of_diagProj
      (φ := planarHistory_reference φ hφ) P.1
      (fun _ hx => C.inReference (hp hx))
      (sosPlanarWindowCollection_member C.tiles V.1 P).2 _ v w he

/-- On actual diagonal atoms the normalized complete window observation
intertwines the Gibbs atom translation, including the common vertical
shift introduced by selecting the representative at the new reference. -/
theorem sosPhysicalDiagonalHistory_completeObservation_shift
    {n a b : ℕ+} {β r : ℝ} {o : DiagonalPoint}
    (v : Cube) (B : SosEnlargedCoefficientScales n a b β)
    (p : SosPhysicalDiagonalHistory n a b) (A : Finset HexVertex) :
    let e := sosPhysicalDiagonalHistoryEquiv n a b
    let p' := e.symm (physicalSosDiagonalTranslate (-v) (e p))
    ∀ (C : SosPhysicalRadiusHistoryChart (sosPhysicalImageReference p.1) β r o)
      (D : SosPhysicalRadiusHistoryChart (sosPhysicalImageReference p'.1) β r
        (o + realHex (-diagProj v))),
    D.completeObservation (sosPhysicalImageReference_monotone p'.1) B
        (A.image (translateHex (-diagProj v))) p'.2 =
      Option.map (fun F => F.image (SosPlanarHistoryCode.spatialShift v))
        (C.completeObservation (sosPhysicalImageReference_monotone p.1) B A p.2) := by
  intro e p' C D
  obtain ⟨k, hφ, hh⟩ := sosPhysicalDiagonalHistory_spatialShift v p
  let w : Cube := v - (k,k,k)
  have hw : diagProj w = diagProj v := by
    apply Prod.ext <;> simp only [w, diagProj, Prod.sub_def] <;> omega
  have he := completeObservation_shift_of_rebase
    (sosPhysicalImageReference_monotone p.1)
    (sosPhysicalImageReference_monotone p'.1) w B p.2 p'.2 hφ hh C
    (show SosPhysicalRadiusHistoryChart (sosPhysicalImageReference p'.1) β r
      (o + realHex (-diagProj w)) from hw.symm ▸ D) A
  rw [completeObservation_codeAction_eq_of_diagProj
    (sosPhysicalImageReference_monotone p.1) B C p.2 A w v hw] at he
  generalize diagProj w = t at hw he
  subst t
  exact he

end
end TiltedIsing.Impl.Transfer
end
