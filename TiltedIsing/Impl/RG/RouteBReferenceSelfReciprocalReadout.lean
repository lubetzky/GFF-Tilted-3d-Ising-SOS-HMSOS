-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceBranchReciprocal
import TiltedIsing.Impl.RG.RouteBReferenceAllocatedFieldFourier
import TiltedIsing.Impl.RG.RouteBReferenceAllocatedFieldFourier

/-! # Vanishing of the tested self-contraction at nonzero reciprocal transfer -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- Every canonical self root of the ordered field has a zero Fourier readout
at nonzero reciprocal total transfer. The joint mass gives the actual
sum over the input histories at the matching degree. -/
theorem packet9RouteB_selfFieldFourier_hasSum_zero_of_nonzeroReciprocal
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j M : ℕ) (band : ℝ) (hz : ‖z j‖ < 1)
    {U : SourceWord → Raw} (B : SelectedPlaneWords) (hU : PhysicalT2SourceCovariant D.shell.p U)
    {f m : ℕ} (hf : 2 ≤ f) (d : JetKernelOneStepCanonicalSelfIndex)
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
    HasSum (fun v => orderedFieldRoot G U (e v) (.inr (.inl d)) f (a v) (Y v ∘ Sum.inl) * test v)
      0 := by
  by_cases hd : f = d.datum.external
  · subst f
    intro G I Y e a test total hBounds hLine hRec hNonzero
    let root : OrderedFieldRoot := .inr (.inl d)
    let raw (v : Σ i : I, RouteBAllocatedFieldHistory d.datum (e i)) :=
      routeBAllocatedFieldHistoryRow G d.datum U (e v.1) (a v.1) (Y v.1 ∘ Sum.inl) v.2 * test v.1
    have hMass := (packet9RouteB_fourierEnvelopeMass_of_finiteSectors
      hBounds hκ hCi hCg hρ hGram hSmall hK U hU.norm_translate hSectors hOrd hf col α u η
      hBox).prod_symm.prod_factor root
    have hEach (v : I) := packet9RouteB_allocatedFieldHistories_of_relativeSectors
      hBounds hρ U hU.norm_translate hSectors d.datum (e v) (a v) (Y v ∘ Sum.inl)
    have hAbs : Summable (fun v => ‖raw v‖) := by
      apply (summable_sigma_of_nonneg (fun v => norm_nonneg (raw v))).2
      refine ⟨fun i => ?_, ?_⟩
      · simpa only [raw, norm_mul] using (hEach i).1.mul_right ‖test i‖
      · refine hMass.congr fun i => ?_
        change vacuumPlanarAllocatedCorrectionEnvelope G d.datum U (e i) d.datum.external (a i)
          (Y i ∘ Sum.inl) * ‖test i‖ = ∑' t, ‖raw ⟨i,t⟩‖
        simp only [raw, norm_mul, tsum_mul_right, (hEach i).2.2]
    have hZero := packet9RouteB_allocatedFieldFourier_eq_zero_of_nonzeroReciprocal D z j M band hz
      B hU d.datum α u η col hm hu hη hRaw hIncoming hκ hρ hSectors hLine hAbs hRec hNonzero
    have hSum := hAbs.of_norm.hasSum.sigma fun i =>
      (hEach i).2.1.mul_right (test i)
    rw [hZero] at hSum
    refine hSum.congr_fun fun v => ?_
    rw [vacuumPlanar_orderedFieldRoot_unary_eq_allocated]
  · intro G I Y e a test total hBounds hLine hRec hNonzero
    refine (hasSum_zero : HasSum (fun _ : I => (0 : ℂ)) 0).congr_fun fun v => ?_
    rw [vacuumPlanar_orderedFieldRoot_unary_eq_allocated]
    have hZero (F : Fin 1 → Raw) :
        sourceRGRawColorContraction G 1 d.datum F f (a v) (Y v ∘ Sum.inl) = 0 := by
      unfold sourceRGRawColorContraction sourceRGRawSector
      split
      · rename_i h
        exact (hd h).elim
      · rfl
    simp [allocate, hZero]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
