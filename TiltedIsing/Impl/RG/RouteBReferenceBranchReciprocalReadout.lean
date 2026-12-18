-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceBranchReciprocal
import TiltedIsing.Impl.RG.RouteBReferenceAllocatedFieldFourier
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusRepeatedRoots

/-! # Vanishing of the tested branching part at nonzero reciprocal transfer -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- Every branching root of the ordered field has a zero Fourier readout
at nonzero reciprocal total transfer. The joint mass gives the actual
sum over the input histories at the matching degree. -/
theorem packet9RouteB_branchingFieldFourier_hasSum_zero_of_nonzeroReciprocal
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j M : ℕ) (band : ℝ) (hz : ‖z j‖ < 1)
    {U : SourceWord → Raw} (B : SelectedPlaneWords) (hU : PhysicalT2SourceCovariant D.shell.p U)
    {r f m : ℕ} (hf : 2 ≤ f) (d : JetKernelOneStepColorDatum (r+2))
    (α : Fin f → Fin 4) (u : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ) (col : Fin m → Fin 3)
    (hm : m ≤ M) (hu : ∀ l, momentumNorm (D.A (u l)) < 2 * infraredScale D.shell (j+1))
    (hη : ∀ l, ‖η l‖ ≤ band)
    (hRaw : ∀ e n (a : Fin n → JetLeg) x, (∑ l, referenceFlavorCharge (a l).1) ≠ 0 → U e n a x = 0)
    (hIncoming : Packet9RouteBPreparedIncomingOnBand D j band M U B)
    {κ ρ Ci Cg Cp x K : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hCi : 0 ≤ Ci) (hCg : 0 < Cg) (hGram : 4*(Real.sqrt Cg / ρ) ≤ 1/4)
    (hSmall : 2*(Ci/Cg)*x < 1) (hK : 1 ≤ K)
    (hSectors : ∀ {n : ℕ} (c : Fin n → Fin 3),
      Summable (correctionSectorRow U c κ ρ (infraredScale D.shell j)))
    (hOrd : (∑' v, correctionSectorRow U (Fin.elim0 : Fin 0 → Fin 3) κ ρ
      (infraredScale D.shell j) v) < x)
    (hBox : ∀ i l, |jetMomentumCoordinate (u i) l| ≤ K * infraredScale D.shell j) :
    let G := sourceRGShellPairing D (criticalComplexShells D z true j)
    let I := (Fin f → JetMultiIndex) × RGAnchoredPositionTuple (f+m-1)
    let Y (v : I) := v.2.val ∘ (nativeUVC3LatticeSlots f m hf).symm
    let e (v : I) := List.ofFn (fun l => (selectedPatchFourierCoord (Y v (.inr l)),col l))
    let a (v : I) (i : Fin f) := (α i,v.1 i)
    let test (v : I) := (jetSymbolPhase α u (Y v ∘ Sum.inl) * jetWordMultiplier α v.1 u) *
      ∏ l, o4WardSamplingPhase (η l) (rgIntegerDisplacement (Y v (.inr l)))
    let total := (∑ l, infraredPhysicalMomenta D.shell.p α u l) + ∑ l, η l
    SourceMergerRowBounds (sourceRGRescaledPairing G (infraredScale D.shell j)) κ
      (infraredScale D.shell j) Ci Cg Cp →
    (∀ a b : JetLeg, Summable (fun x : Pt => ‖G.value (a,x) (b,0)‖)) →
    InfraredReciprocalMomentum total → total ≠ 0 →
    HasSum (fun v => orderedFieldRoot G U (e v) (.inr (.inr ⟨r,d⟩)) f (a v) (Y v ∘ Sum.inl) * test v)
      0 := by
  by_cases hd : f = d.external
  · subst f
    intro G I Y e a test total hBounds hLine hRec hNonzero
    have hSeries := packet9RouteB_allocatedFieldFourier_of_finiteSectors hBounds hκ hCi hCg hρ
      hGram hSmall hK U hU.norm_translate hSectors hOrd d col α u η hBox
    let raw (v : Σ i : I, RouteBAllocatedFieldHistory d (e i)) :=
      routeBAllocatedFieldHistoryRow G d U (e v.1) (a v.1) (Y v.1 ∘ Sum.inl) v.2 * test v.1
    have hZero : (∑' v, raw v) = 0 :=
      packet9RouteB_allocatedFieldFourier_eq_zero_of_nonzeroReciprocal D z j M band hz
        B hU d α u η col hm hu hη hRaw hIncoming hκ hρ hSectors hLine hSeries.1 hRec hNonzero
    have hSum : HasSum (fun v => orderedFieldRoot G U (e v) (.inr (.inr ⟨r,d⟩))
        d.external (a v) (Y v ∘ Sum.inl) * test v) (∑' v, raw v) := hSeries.2
    exact hZero ▸ hSum
  · intro G I Y e a test total hBounds hLine hRec hNonzero
    refine (hasSum_zero : HasSum (fun _ : I => (0 : ℂ)) 0).congr_fun fun v => ?_
    have hZero (F : Fin (r+2) → Raw) :
        sourceRGRawColorContraction G (r+2) d F f (a v) (Y v ∘ Sum.inl) = 0 := by
      unfold sourceRGRawColorContraction sourceRGRawSector
      split
      · rename_i h
        exact (hd h).elim
      · rfl
    simp [orderedFieldRoot, allocate, hZero]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
