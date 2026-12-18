-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceBranchReciprocalReadout
import TiltedIsing.Impl.RG.RouteBReferenceSelfReciprocalReadout
import TiltedIsing.Impl.RG.RouteBReferenceCarryReciprocal
import all TiltedIsing.Impl.RG.RouteBReferenceFourierRootReserve

/-! # Nonzero reciprocal transfers of the untrimmed ordered field -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- The untrimmed ordered lattice field has zero Fourier readout at a
nonzero reciprocal total transfer on the outgoing band. The absolute
root series sums the carry, canonical self and branching contributions. -/
theorem packet9RouteB_orderedFieldFourier_hasSum_zero_of_nonzeroReciprocal
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j M : ℕ) (band : ℝ) (hz : ‖z j‖ < 1)
    {U : SourceWord → Raw} (B : SelectedPlaneWords) (hU : PhysicalT2SourceCovariant D.shell.p U)
    {f m : ℕ} (hf : 2 ≤ f) (he : Even f)
    (α : Fin f → Fin 4) (u : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ) (col : Fin m → Fin 3)
    (hNeutral : (∑ l, referenceFlavorCharge (α l)) = 0)
    (hm : m ≤ M) (hu : ∀ l, momentumNorm (D.A (u l)) < 2 * infraredScale D.shell (j+1))
    (hη : ∀ l, ‖η l‖ ≤ band)
    (hRaw : ∀ e n (a : Fin n → JetLeg) x, (∑ l, referenceFlavorCharge (a l).1) ≠ 0 → U e n a x = 0)
    (hIncoming : Packet9RouteBPreparedIncomingOnBand D j band M U B)
    {κ ρ Ci Cg Cp x : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hCi : 0 ≤ Ci) (hCg : 0 < Cg) (hGram : 4*(Real.sqrt Cg / ρ) ≤ 1/4)
    (hSmall : 2*(Ci/Cg)*x < 1)
    (hSectors : ∀ {n : ℕ} (c : Fin n → Fin 3),
      Summable (correctionSectorRow U c κ ρ (infraredScale D.shell j)))
    (hOrd : (∑' v, correctionSectorRow U (Fin.elim0 : Fin 0 → Fin 3) κ ρ
      (infraredScale D.shell j) v) < x) :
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
    HasSum (fun v => orderedField G U (e v) f (a v) (Y v ∘ Sum.inl) * test v)
      0 := by
  intro G I Y e a test total hBounds hLine hRec hNonzero
  have hScale : infraredScale D.shell (j+1) ≤ infraredScale D.shell j := by
    rw [infraredScale_succ]
    exact div_le_self (div_pos D.shell.dStar.property (by positivity)).le (by norm_num)
  have hu' (l) := (hu l).trans_le (mul_le_mul_of_nonneg_left hScale (by norm_num : 0 ≤ (2 : ℝ)))
  have hBox := routeB_fourierCoordinate_le_of_adaptedBand D j u hu'
  have hSum := packet9RouteB_orderedField_fourier_hasSum_of_finiteSectors D j hBounds hκ hCi hCg hρ
    hGram hSmall U U hU.norm_translate hSectors hOrd (fun _ _ _ _ => le_rfl) hf col α u η hu'
  have hRoot (r : OrderedFieldRoot) :
      HasSum (fun v : I => orderedFieldRoot G U (e v) r f (a v) (Y v ∘ Sum.inl) * test v) 0 := by
    match r with
    | .inl () =>
      exact packet9RouteB_carryFieldFourier_hasSum_zero_of_nonzeroReciprocal D j M band G U B
        hIncoming hf he hm α u η col hNeutral hu hη hRec hNonzero
    | .inr (.inl d) =>
      exact packet9RouteB_selfFieldFourier_hasSum_zero_of_nonzeroReciprocal D z j M band hz B hU hf d
        α u η col hm hu hη hRaw hIncoming hκ hρ hCi hCg hGram hSmall (le_max_left ..) hSectors
        hOrd hBox hBounds hLine hRec hNonzero
    | .inr (.inr ⟨r,d⟩) =>
      exact packet9RouteB_branchingFieldFourier_hasSum_zero_of_nonzeroReciprocal D z j M band hz B hU
        hf d α u η col hm hu hη hRaw hIncoming hκ hρ hCi hCg hGram hSmall (le_max_left ..) hSectors
        hOrd hBox hBounds hLine hRec hNonzero
  have hZero : (∑' r : OrderedFieldRoot, ∑' v : I,
      orderedFieldRoot G U (e v) r f (a v) (Y v ∘ Sum.inl) * test v) = 0 := by
    exact (tsum_congr fun r => (hRoot r).tsum_eq).trans tsum_zero
  have hSeries : HasSum (fun v : I => orderedField G U (e v) f (a v) (Y v ∘ Sum.inl) * test v)
      (∑' r : OrderedFieldRoot, ∑' v : I,
        orderedFieldRoot G U (e v) r f (a v) (Y v ∘ Sum.inl) * test v) := hSum
  exact hZero ▸ hSeries

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
