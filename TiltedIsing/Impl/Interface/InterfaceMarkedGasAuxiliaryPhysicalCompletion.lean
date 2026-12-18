-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliarySectorGas
public import TiltedIsing.Impl.Interface.InterfacePerturbedConditionalLocalityStatement
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryPrescribedSector
import TiltedIsing.Impl.Interface.InterfaceInputPrimitiveFiber
import TiltedIsing.Impl.Interface.InterfaceMarkedGasDiagonalHistory
import TiltedIsing.Impl.Sos.SmallLocalityHistoryUniqueness

/-! # Reanchoring the signed auxiliary completion on the prescribed sector -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
  TiltedIsing.Impl.Transfer
open scoped ENNReal
noncomputable section

private theorem completeHistory_eq_of_interface {n a b : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (X Y : CompleteInterfaceHistory n a b φ hφ) (hi : X.interface = Y.interface) :
    X = Y := by
  have hf := X.verticalTetris.symm.trans ((congrArg (tetris 2) hi).trans Y.verticalTetris)
  have hm := X.lower.innerTetris.symm.trans ((congrArg (tetris 1) hf).trans Y.lower.innerTetris)
  exact interfaceBudgetCompleteHistory_ext X Y
    (sosSmallLocality_history_eq_of_surfaces_eq X.lower Y.lower hm hf)
    (sosSmallLocality_axisFamily_heq_of_patch_eq hf 2 X.verticalDefects Y.verticalDefects
      X.verticalSeparated Y.verticalSeparated X.verticalNonempty Y.verticalNonempty
      (X.interfaceIsPatch.symm.trans (hi.trans Y.interfaceIsPatch))) hi

private theorem diagonalTranslate_cancel (k : ℤ) (σ : Cube → Bool) :
    sosMixedLiftTranslateConfiguration k (sosMixedLiftTranslateConfiguration (-k) σ) = σ := by
  funext x
  simp only [sosMixedLiftTranslateConfiguration_apply, sosMixedLiftTranslation]
  congr 1
  ext <;> simp [Prod.sub_def]

private def transportHistory {n a b : ℕ+}
    {φ ψ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    {hψ : IsMonotoneSurface ψ.1} (h : φ = ψ)
    (X : CompleteInterfaceHistory n a b φ hφ) : CompleteInterfaceHistory n a b ψ hψ := by
  subst ψ
  exact X

private theorem transportHistory_interface {n a b : ℕ+}
    {φ ψ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    {hψ : IsMonotoneSurface ψ.1} (h : φ = ψ)
    (X : CompleteInterfaceHistory n a b φ hφ) :
    (transportHistory (hψ := hψ) h X).interface = X.interface := by
  subst ψ
  rfl

/-- The positive primitive on the matching cylinder equals the rooted image mass
on the prescribed sector (Proposition 4.15 [`prop:interface-perturbed-positive-completion`]). Reanchoring uses the actual volume-root
shift, with both weights compared on their common matching fiber. -/
theorem interfaceAuxiliaryPrimitive_eq_imageMass {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (t : ℝ) {n a b : ℕ+} (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n a b) :
    interfacePerturbedPositivePrimitiveCompletion U
        (U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M.1)) t =
      interfaceImageMass U t hn M := by
  rw [interfacePerturbedPositivePrimitiveCompletion_eq_input U hn M.1 M.2 t]
  let φ := physicalSectorReference hn M.1 M.2
  let ψ := interfaceReferenceSurface M
  let k := diagonalTilingRootShift n a b M.1 M.2
  have hk : sosMixedLiftTranslateReference k φ = ψ := by
    apply Subtype.ext
    change sosMixedLiftTranslateConfiguration k φ.1 = ψ.1
    have hroot := (diagonalTilingVolumeLift_rootingT1 n a b M.1 M.2).2
    change ψ.1 = physicalHmsosCubeTranslate (k, k, k) φ.1 at hroot
    rw [hroot]
    funext x
    exact sosMixedLiftTranslateConfiguration_apply k φ.1 x
  have hk' : sosMixedLiftTranslateReference (-k) ψ = φ := by
    apply Subtype.ext
    have h := congrArg (fun r : PeriodicTorusSurface n a b => r.1) hk
    change sosMixedLiftTranslateConfiguration k φ.1 = ψ.1 at h
    change sosMixedLiftTranslateConfiguration (-k) ψ.1 = φ.1
    rw [← h]
    simpa only [neg_neg] using diagonalTranslate_cancel (-k) φ.1
  let f : PhysicalSectorHistory hn M.1 M.2 → CompleteInterfaceHistory n a b ψ
      (sosPhysicalImageReference_monotone M) :=
    fun X => transportHistory hk (interfaceMarkedGasDiagonalHistory k X)
  let g : CompleteInterfaceHistory n a b ψ (sosPhysicalImageReference_monotone M) →
      PhysicalSectorHistory hn M.1 M.2 :=
    fun Y => transportHistory hk' (interfaceMarkedGasDiagonalHistory (-k) Y)
  have hf (X) : (f X).interface = sosMixedLiftTranslateConfiguration k X.interface :=
    transportHistory_interface hk _
  have hg (Y) : (g Y).interface = sosMixedLiftTranslateConfiguration (-k) Y.interface :=
    transportHistory_interface hk' _
  let e : PhysicalSectorHistory hn M.1 M.2 ≃
      CompleteInterfaceHistory n a b ψ (sosPhysicalImageReference_monotone M) :=
    { toFun := f
      invFun := g
      left_inv := fun X => completeHistory_eq_of_interface _ _ (by
        rw [hg, hf]
        simpa only [neg_neg] using diagonalTranslate_cancel (-k) X.interface)
      right_inv := fun Y => completeHistory_eq_of_interface _ _ (by
        rw [hf, hg, diagonalTranslate_cancel]) }
  change interfaceInputPositivePrimitiveCompletion (φ := φ) U t hn M.1 M.2 _ =
    interfaceImageWeight U t hn M.1 M.2
  rw [← interfaceInputPositivePrimitiveCompletion_eq_imageWeight U t hn M]
  unfold interfaceInputPositivePrimitiveCompletion
  let w₁ (X : PhysicalSectorHistory hn M.1 M.2) :=
    interfaceInputPerturbedHistoryWeight U t hn M.1 M.2 X
  let w₂ (Y : CompleteInterfaceHistory n a b ψ (sosPhysicalImageReference_monotone M)) :=
    interfaceInputPerturbedHistoryWeight U t hn M.1 M.2 Y
  calc
    _ = ∑' X, w₁ X :=
      (Equiv.subtypeUnivEquiv (fun X => completeInterfaceHistory_footprintsIn_referencePatch X)).tsum_eq w₁
    _ = ∑' Y, w₂ Y := by
      rw [← e.tsum_eq w₂]
      apply tsum_congr
      intro X
      change interfaceInputPerturbedHistoryWeight U t hn M.1 M.2 X =
        interfaceInputPerturbedHistoryWeight U t hn M.1 M.2 (e X)
      rw [interfaceInputPerturbedHistoryWeight_eq_imageFiberWeight U t hn M.1 M.2
        ⟨X, completeInterfaceHistory_footprintsIn_referencePatch X⟩,
        interfaceInputPerturbedHistoryWeight_eq_imageFiberWeight U t hn M.1 M.2
        ⟨e X, completeInterfaceHistory_footprintsIn_referencePatch (e X)⟩]
      have h :
          (⟨(e X).interface, (e X).interfaceAdmissible⟩ : UnboundedBubbleFreeInterface n a b) =
          physicalInterfaceCubeTranslateAction (k, k, k)
            ⟨X.interface, X.interfaceAdmissible⟩ := by
        apply Subtype.ext
        change (f X).interface = _
        rw [hf, physicalInterfaceCubeTranslateAction_val]
        funext x
        exact sosMixedLiftTranslateConfiguration_apply k X.interface x
      rw [h, physicalInterfacePerturbedWeight_cubeTranslate]
    _ = _ :=
      ((Equiv.subtypeUnivEquiv (fun X => completeInterfaceHistory_footprintsIn_referencePatch X)).tsum_eq w₂).symm

/-- The signed hard-core gas on the actual matching cylinder computes the
physical image mass, with a common temperature threshold for the sector
(Proposition 4.15 [`prop:interface-perturbed-positive-completion`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]; §6.5.1 [`sec:interface-rooting`]). -/
theorem interfaceAuxiliarySectorGas_eq_imageMass {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ {n a b : ℕ+} (hn : 3 ≤ (n : ℕ))
      (M : RootingVolumeTorusTiling n a b),
      let G := auxiliarySectorGasPresentation U
        (U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M.1)) t
      Summable (fun F => ‖G.weight F‖) ∧
        ENNReal.ofReal (∑' F, G.weight F) = interfaceImageMass U t hn M := by
  obtain ⟨t₀, ht₀⟩ := interfaceAuxiliaryPrimitive_eq_sectorGas U
  refine ⟨t₀, fun t ht _ _ _ hn M => ?_⟩
  obtain ⟨hs, hw⟩ := ht₀ t ht (U.sectorEquiv.symm (interfaceMatchingSectorOf _ _ _ hn M.1))
  exact ⟨hs, hw.symm.trans (interfaceAuxiliaryPrimitive_eq_imageMass U t hn M)⟩

end
end TiltedIsing.Impl.Interface
