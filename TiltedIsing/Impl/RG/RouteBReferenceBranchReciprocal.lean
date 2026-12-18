-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceFieldRootMatchingSeries
public import TiltedIsing.Impl.RG.RouteBReferenceFieldMatchingPreparedLoop
import TiltedIsing.Impl.RG.RouteBReferenceOrderedMatchingFlavours
import TiltedIsing.Impl.RG.RouteBReferenceFieldMatchingChildSectors

/-! # The nonzero reciprocal branch of each tested lattice datum -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- At a nonzero reciprocal total transfer the actual signed branching
series of the datum vanishes, with all retained permutations, jets and
ordered source allocations included. -/
theorem packet9RouteB_allocatedFieldFourier_eq_zero_of_nonzeroReciprocal
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j M : ℕ) (band : ℝ) (hz : ‖z j‖ < 1)
    {U : SourceWord → Raw} (B : SelectedPlaneWords) (hU : PhysicalT2SourceCovariant D.shell.p U)
    {r m : ℕ} (d : JetKernelOneStepColorDatum (r+1))
    (α : Fin d.external → Fin 4) (u : Fin d.external → ℝ × ℝ)
    (η : Fin m → ℝ × ℝ) (col : Fin m → Fin 3)
    (hm : m ≤ M) (hu : ∀ l, momentumNorm (D.A (u l)) < 2 * infraredScale D.shell (j+1))
    (hη : ∀ l, ‖η l‖ ≤ band)
    (hRaw : ∀ e f (a : Fin f → JetLeg) x, (∑ l, referenceFlavorCharge (a l).1) ≠ 0 → U e f a x = 0)
    (hIncoming : Packet9RouteBPreparedIncomingOnBand D j band M U B)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hSectors : ∀ {n : ℕ} (c : Fin n → Fin 3),
      Summable (correctionSectorRow U c κ ρ (infraredScale D.shell j))) :
    let G := sourceRGShellPairing D (criticalComplexShells D z true j)
    let I := (Fin d.external → JetMultiIndex) × RGAnchoredPositionTuple (d.external+m-1)
    let Y (v : I) := v.2.val ∘ (nativeUVC3LatticeSlots d.external m d.nonconstant).symm
    let e (v : I) := List.ofFn (fun l => (selectedPatchFourierCoord (Y v (.inr l)),col l))
    let a (v : I) (i : Fin d.external) := (α i,v.1 i)
    let test (v : I) := (jetSymbolPhase α u (Y v ∘ Sum.inl) * jetWordMultiplier α v.1 u) *
      ∏ l, o4WardSamplingPhase (η l) (rgIntegerDisplacement (Y v (.inr l)))
    let raw (v : Σ i : I, RouteBAllocatedFieldHistory d (e i)) :=
      routeBAllocatedFieldHistoryRow G d U (e v.1) (a v.1) (Y v.1 ∘ Sum.inl) v.2 * test v.1
    let total := (∑ l, infraredPhysicalMomenta D.shell.p α u l) + ∑ l, η l
    (∀ a b : JetLeg, Summable (fun x : Pt => ‖G.value (a,x) (b,0)‖)) →
    Summable (fun v => ‖raw v‖) →
    InfraredReciprocalMomentum total → total ≠ 0 → (∑' v, raw v) = 0 := by
  classical
  intro G I Y e a test raw total hLine hAbs hRec hNonzero
  have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
  have hFields (v : Fin (r+1)) : 2 ≤ (d.family.words v).length := by
    rw [d.length]
    omega
  rw [packet9RouteB_allocatedFieldFourier_eq_matchingSeries G hU d α u η col hLine
    hκ hρ hs hSectors hAbs]
  apply Finset.sum_eq_zero
  intro owner _
  apply Finset.sum_eq_zero
  intro π _
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro σ _
  split
  · rename_i hc
    have hTotal : (∑ l, infraredPhysicalMomenta D.shell.p (α ∘ π) (u ∘ π) l) + ∑ l, η l = total :=
      congrArg (· + ∑ l, η l) (Equiv.sum_comp π (infraredPhysicalMomenta D.shell.p α u))
    have hRec' : InfraredReciprocalMomentum
        ((∑ l, infraredPhysicalMomenta D.shell.p (α ∘ π) (u ∘ π) l) + ∑ l, η l) := by
      rw [hTotal]
      exact hRec
    have hNonzero' : (∑ l, infraredPhysicalMomenta D.shell.p (α ∘ π) (u ∘ π) l) + ∑ l, η l ≠ 0 := by
      rw [hTotal]
      exact hNonzero
    let pivot (v : Fin (r+1)) : Fin (d.family.words v).length :=
      ⟨0, lt_of_lt_of_le (by decide : 0 < 2) (hFields v)⟩
    have hMass := routeB_orderedFieldMatching_summable_of_childMass G hU d owner σ hc hLine
      α u η col π (fun v k => routeB_fieldChildMass_of_finiteSectors U hκ hρ hs hU.norm_translate
        hSectors d.family owner v (hFields v) k)
    refine (routeB_orderedMatching_tsum_eq_rootedFlavours D (criticalComplexShells D z true j)
      (q := d.pairs) (f := d.external) hU d.nonconstant d.family 0 pivot d.mask
      owner σ α u η col π hRec' hMass).trans ?_
    apply Finset.sum_eq_zero
    intro w _
    have hLoop := routeB_fieldMatchingPreparedLoop_of_incoming D z j M band hz B hU d 0 owner σ w hc
      (α ∘ π) (u ∘ π) η col hm (fun l => hu (π l)) hη hRaw hIncoming hκ hρ hSectors hRec'
    simp only [hNonzero', ite_false, MeasureTheory.integral_zero, mul_zero] at hLoop
    exact hLoop
  · rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
