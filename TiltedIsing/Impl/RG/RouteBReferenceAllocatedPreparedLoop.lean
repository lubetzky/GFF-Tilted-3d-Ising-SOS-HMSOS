-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceBranchReciprocal
import TiltedIsing.Impl.RG.RouteBReferenceOrderedMatchingFlavours
import TiltedIsing.Impl.RG.RouteBReferenceFieldMatchingChildSectors

/-! # The conserved allocated lattice datum as a finite sum of prepared loop integrals -/

public section

open scoped BigOperators
open Classical MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- The conserved Fourier term on one connected matching and one choice of line flavours.
Every leaf carries the incoming receiver on its ordered child slots, with the prescribed
field-to-plane factor and the original source factorial. -/
@[expose] noncomputable def routeBAllocatedPreparedLoop
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) (B : SelectedPlaneWords)
    {r m : ℕ} (d : JetKernelOneStepColorDatum (r+1)) (owner : Fin m → Fin (r+1))
    (σ : Equiv.Perm (Fin d.pairs)) (ω : Fin d.pairs → Fin 2)
    (hc : (diracWickContractionGraph d.family.blackVertex d.family.whiteVertex σ).reachableSetoid = ⊤)
    (α : Fin d.external → Fin 4) (u : Fin d.external → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (col : Fin m → Fin 3) : ℂ :=
  let A : GaussianOccurrenceFamily (Fin (r+1)) (d.pairs+d.pairs+d.external) := d.family
  let G := diracWickConnectedIncidence 0 A.blackVertex A.whiteVertex σ hc
  let a v := A.wickCenterCharges σ D.shell.p ω α u v +
    referenceWickCenterMomentum (∑ l, if owner l = v then η l else 0)
  (σ.sign : ℂ) * ∫ k : {e : Fin d.pairs // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
    let t := referenceWickAngularMomentum ∘ G.routeMomenta a k
    (∏ e, criticalComplexShells D z true j (ω e) (t e)) * ∏ v,
      let f := (A.words v).length
      let labels := routedSlotLabels σ ω α ∘ (A.words v).get
      let p := routedSlotMomenta σ t u ∘ (A.words v).get
      let n := (item5AllocationSlots owner v).length
      let slots := item5AllocationSlotsEquiv owner v
      if d.mask v (fun l => (labels l, JetMultiIndex.zero)) ∧
        (∑ l, referenceFlavorCharge (labels l)) = 0 then
        ((f.factorial : ℂ) / (n.factorial : ℂ)) * (packet7C3SeedPhysicalFactor D f : ℂ) *
          ∑ δ : Fin f → JetMultiIndex,
            let β l := routeBVacuumJetLegEquiv D (labels l, δ l)
            receiverLeaf D (B f n β (fun k => col (slots k).val)) (selectedPlaneDirections ∘ β)
              (Sum.elim (fun l => referenceWickCenterMomentum (jetLabelSign (labels l) • p l))
                (fun k => referenceWickCenterMomentum (η (slots k).val)))
      else 0

/-- At conserved transfer, one actual allocated lattice datum has a finite owner, retained
permutation, matching and flavour sum of its prepared loop integrals. -/
theorem packet9RouteB_allocatedFieldFourier_eq_preparedLoops_of_conserved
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
    let A : GaussianOccurrenceFamily (Fin (r+1)) (d.pairs+d.pairs+d.external) := d.family
    let G := sourceRGShellPairing D (criticalComplexShells D z true j)
    let I := (Fin d.external → JetMultiIndex) × RGAnchoredPositionTuple (d.external+m-1)
    let Y (v : I) := v.2.val ∘ (nativeUVC3LatticeSlots d.external m d.nonconstant).symm
    let e (v : I) := List.ofFn (fun l => (selectedPatchFourierCoord (Y v (.inr l)),col l))
    let a (v : I) (i : Fin d.external) := (α i,v.1 i)
    let test (v : I) := (jetSymbolPhase α u (Y v ∘ Sum.inl) * jetWordMultiplier α v.1 u) *
      ∏ l, o4WardSamplingPhase (η l) (rgIntegerDisplacement (Y v (.inr l)))
    let raw (v : Σ i : I, RouteBAllocatedFieldHistory d (e i)) :=
      routeBAllocatedFieldHistoryRow G d U (e v.1) (a v.1) (Y v.1 ∘ Sum.inl) v.2 * test v.1
    (∀ a b : JetLeg, Summable (fun x : Pt => ‖G.value (a,x) (b,0)‖)) →
    Summable (fun v => ‖raw v‖) →
    ((∑ l, infraredPhysicalMomenta D.shell.p α u l) + ∑ l, η l) = 0 →
    (∑' v, raw v) = ∑ owner : Fin m → Fin (r+1), ∑ π : Equiv.Perm (Fin d.external),
      let C := (((r+1).factorial : ℂ)⁻¹ * (m.factorial : ℂ)⁻¹) *
        (∏ v, (((item5AllocationSlots owner v).length).factorial : ℂ)) *
        (((d.external.factorial : ℂ)⁻¹ * (π.sign : ℂ)) *
          (jetKernelOneStepDatumNormalization A * A.wickSign))
      C * ∑ σ : Equiv.Perm (Fin d.pairs),
        if hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤ then
          ∑ ω : Fin d.pairs → Fin 2,
            routeBAllocatedPreparedLoop D z j B d owner σ ω hc (α ∘ π) (u ∘ π) η col
        else 0 := by
  classical
  intro A G I Y e a test raw hLine hAbs hTotal
  have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
  have hFields (v : Fin (r+1)) : 2 ≤ (d.family.words v).length := by
    rw [d.length]
    omega
  rw [packet9RouteB_allocatedFieldFourier_eq_matchingSeries G hU d α u η col hLine
    hκ hρ hs hSectors hAbs]
  refine Finset.sum_congr rfl fun owner _ => Finset.sum_congr rfl fun π _ => ?_
  let C := (((r+1).factorial : ℂ)⁻¹ * (m.factorial : ℂ)⁻¹) *
    (∏ v, (((item5AllocationSlots owner v).length).factorial : ℂ)) *
    (((d.external.factorial : ℂ)⁻¹ * (π.sign : ℂ)) *
      (jetKernelOneStepDatumNormalization A * A.wickSign))
  refine congrArg (C * ·) ?_
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
  · rw [ite_eq_left hc, dite_eq_left hc]
    have hz₀ : (∑ l, infraredPhysicalMomenta D.shell.p (α ∘ π) (u ∘ π) l) + ∑ l, η l = 0 :=
      (congrArg (· + ∑ l, η l) (Equiv.sum_comp π (infraredPhysicalMomenta D.shell.p α u))).trans hTotal
    have hRec : InfraredReciprocalMomentum
        ((∑ l, infraredPhysicalMomenta D.shell.p (α ∘ π) (u ∘ π) l) + ∑ l, η l) := by
      rw [hz₀]
      exact ⟨0,0, by ext <;> simp⟩
    let pivot (v : Fin (r+1)) : Fin (d.family.words v).length :=
      ⟨0, lt_of_lt_of_le (by decide : 0 < 2) (hFields v)⟩
    have hMass := routeB_orderedFieldMatching_summable_of_childMass G hU d owner σ hc hLine
      α u η col π (fun v k => routeB_fieldChildMass_of_finiteSectors U hκ hρ hs hU.norm_translate
        hSectors d.family owner v (hFields v) k)
    refine (routeB_orderedMatching_tsum_eq_rootedFlavours D (criticalComplexShells D z true j)
      (q := d.pairs) (f := d.external) hU d.nonconstant d.family 0 pivot d.mask
      owner σ α u η col π hRec hMass).trans ?_
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hLoop := routeB_fieldMatchingPreparedLoop_of_incoming D z j M band hz B hU d 0 owner σ ω hc
      (α ∘ π) (u ∘ π) η col hm (fun l => hu (π l)) hη hRaw hIncoming hκ hρ hSectors hRec
    simp only [hz₀, ite_true] at hLoop
    unfold routeBAllocatedPreparedLoop
    exact hLoop
  · rw [ite_eq_right hc, dite_eq_right hc]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
