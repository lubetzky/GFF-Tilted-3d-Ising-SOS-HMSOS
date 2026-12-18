-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarDensity
import TiltedIsing.Impl.RG.MovingFirstIntegrationTranslation
import TiltedIsing.Impl.RG.FirstStepFamilySourceBridge

/-! # Independence of the planar vacuum from the selected chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical

/-- Changing the selected patch block size and matching leaves every
rooted planar vacuum term unchanged. The planar convergence and tail
estimate therefore use the same signed density as the regular torus
fibre even if their entropy patch choices were made independently
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingPlanarVacuumRootTerm_eq_of_patchChoice
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L L' : ℕ+) (M M' : Dimers.PlaneHoneycombMatching)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (member : ι)
    (x : HexCoord) (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :
    lastMode_movingPlanarVacuumRootTerm Q L M D member x i =
      lastMode_movingPlanarVacuumRootTerm Q L' M' D member x i := by
  have he : firstStepFamilyCanonicalSourceSeriesTerm Q L M D member (fun _ => 1) 0
      (Fin.elim0 : Fin 0 → HexCoord) i =
      firstStepFamilyCanonicalSourceSeriesTerm Q L' M' D member (fun _ => 1) 0
        (Fin.elim0 : Fin 0 → HexCoord) i := by
    have hzero : rgTranslatePlanarEdge (0 : HexCoord) = id := by
      funext e
      simp [rgTranslatePlanarEdge, translateHex]
    have h := firstStepFamilyCanonicalSourceCumulant_translate Q L' L M' M D member
      (fun _ => 1) 0 (Fin.elim0 : Fin 0 → HexCoord) 0 i.2 i.2
      (fun _ => by rw [hzero, Set.image_id]) (fun _ => rfl)
    rw [show (fun j : Fin 0 => Fin.elim0 j + firstBulkFourierShift 0) = Fin.elim0 from
      funext fun j => j.elim0] at h
    simp only [firstStepFamilyCanonicalSourceSeriesTerm, h]
  simp only [lastMode_movingPlanarVacuumRootTerm, he]

/-- At zero exterior degree, the signed planar vacuum term depends on the
first-step data only through the weights and the actual fast kernel
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingPlanarVacuumRootTerm_eq_of_fastKernel
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {ι ι' : Type*} {C C' : FirstStepFamilyConstants}
    (D : FirstStepFamilyData ι C) (member : ι)
    (D' : FirstStepFamilyData ι' C') (member' : ι')
    (hweights : D.weights = D'.weights)
    (hkernel : ∀ x, D.covariance.kernel member x = D'.covariance.kernel member' x)
    (x : HexCoord) (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :
    lastMode_movingPlanarVacuumRootTerm Q L M D member x i =
      lastMode_movingPlanarVacuumRootTerm Q L M D' member' x i := by
  let S v := (firstTreeCanonicalInputData L M (i.2 v)).2.2
  have hcov : firstStepFamilyPatchOriginalCovariance S D member =
      firstStepFamilyPatchOriginalCovariance S D' member' := by
    ext row col
    exact hkernel _
  have hexterior : firstStepFamilyPatchOriginalExternal S D member 0 (Fin.elim0 : Fin 0 → HexCoord) =
      firstStepFamilyPatchOriginalExternal S D' member' 0 (Fin.elim0 : Fin 0 → HexCoord) := by
    funext leg site
    exact site.elim0
  unfold lastMode_movingPlanarVacuumRootTerm
  simp only [firstStepFamilyCanonicalSourceSeriesTerm, firstStepFamilyCanonicalSourceCumulant,
    show (fun v => (firstTreeCanonicalInputData L M (i.2 v)).2.2) = S from rfl,
    hcov, hexterior, hweights]

end TiltedIsing.Impl.Transfer
