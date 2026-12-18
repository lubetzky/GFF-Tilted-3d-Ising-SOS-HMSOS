-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardMixedRootOrder
public import TiltedIsing.Impl.RG.WardMixedMaskedRows
import all TiltedIsing.Impl.RG.WardRootedDecomposition
import all TiltedIsing.Impl.Reference.PositionMaskedReads
import Mathlib.Tactic

/-! # The fresh mixed insertion from independent masked rows -/

public section

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- The masked coordinate of the fresh mixed insertion is the sum of the
signed row expansions, grouped by ordinary order. The first two slots
carry the prescribed source words, including their incoming divisors. -/
theorem wardFreshCore_masked_hasSum_of_slotRows
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (V x y : Field D L) (I : (r : ℕ) → Fin (r+2) → Type)
    (Rows : ∀ r i, I r i → Field D L)
    (u : Finset (Fin (4*irDim (packet7InitialRadius D) L))) :
    let c := packet7InitialRadius D
    let Q := nativeReceivingLowModeProjection c L j
    let C := nativeReceivingCovariance D g L j
    let b := basis (irDim c L)
    let X (r : ℕ) : Fin (r+2) → Field D L :=
      Fin.cons (α := fun _ => Field D L) x (Fin.cons (α := fun _ => Field D L) y (fun _ : Fin r => V))
    scalarPart (substitute V) = 0 →
    parityMap _ (splitAlg (substitute V)) = splitAlg (substitute V) →
    parityMap _ (splitAlg (substitute x)) = splitAlg (substitute x) →
    parityMap _ (splitAlg (substitute y)) = splitAlg (substitute y) →
    scalarPart (partialWick C (expTrunc (substitute V))) ≠ 0 →
    Summable (fun k => ‖firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick C) (substitute V)) k‖) →
    (∀ r i v, Summable (fun k => ‖b.coord v (Q (Rows r i k))‖)) →
    (∀ r i v, HasSum (fun k => b.coord v (Q (Rows r i k))) (b.coord v (Q (X r i)))) →
    HasSum (fun r => (r.factorial : ℂ)⁻¹ *
      ∑' p : ∀ i, I r i, b.coord u (Q (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (fun i => splitAlg (substitute (Rows r i (p i))))))))
      (b.coord u (Q (freshCore C V x y))) := by
  intro c Q C b X hV hEV hx hy hW hLog hs hRows
  obtain ⟨z, _, hz⟩ := coord_receivingProjection c L j u
  let read := (b.coord u).comp Q.toLinearMap
  have hRead (t : Field D L) : read (Q t) = read t :=
    congrArg (b.coord u) (receivingMask_idempotent c L j t)
  have hCore := (wardFreshCore_coord_hasSum_of_vacuumLog C V x y hV hEV hx hy hW hLog u).mul_left z
  rw [← hz] at hCore
  refine hCore.congr_fun fun r => ?_
  have h := wardMaskedCumulant_hasSum_of_slotRows D g L j
    (Rows r) (X r) read hRead (hs r) (hRows r)
  change (r.factorial : ℂ)⁻¹ * (∑' p : ∀ i, I r i,
    read (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (fun i => splitAlg (substitute (Rows r i (p i))))))) = _
  rw [h.tsum_eq]
  let ψ (a : Field D L) := splitAlg (substitute a)
  let Z : Fin (r+2) → GaussianExternalAlgebra (irDim c L) (irDim c L) :=
    Fin.cons (α := fun _ => GaussianExternalAlgebra (irDim c L) (irDim c L))
      (ψ x) (Fin.cons (α := fun _ => GaussianExternalAlgebra (irDim c L) (irDim c L))
        (ψ y) (fun _ : Fin r => ψ V))
  have hMap : (fun i => ψ (X r i)) = Z := by
    funext i
    refine Fin.cases (motive := fun i => ψ (X r i) = Z i) rfl (fun k => ?_) i
    exact Fin.cases (motive := fun k => ψ (X r k.succ) = Z k.succ) rfl (fun _ => rfl) k
  have hRot : gaussianCovarianceJointCumulant (Matrix.diagonal C)
    (Fin.lastCases (ψ y) (Fin.lastCases (ψ x) (fun _ : Fin r => ψ V))) =
      gaussianCovarianceJointCumulant (Matrix.diagonal C) Z :=
    wardGaussianCumulant_twoRoots_rotate (r := r) (Matrix.diagonal C) (ψ V) (ψ x) (ψ y) hEV hx hy
  dsimp only [ψ] at hMap hRot
  simp only [hMap, hRot, map_smul, smul_eq_mul, read, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  let value := phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C) Z)
  change (r.factorial : ℂ)⁻¹ * b.coord u (Q value) = z * ((r.factorial : ℂ)⁻¹ * b.coord u value)
  have hValue : b.coord u (Q value) = z * b.coord u value := hz value
  rw [hValue]
  ring

end TiltedIsing.Impl.RG.Weak51.WardMerger
