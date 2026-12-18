-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceFieldMatchingChildReadout
public import TiltedIsing.Impl.RG.RouteBReferenceFieldMatchingIntegral
import TiltedIsing.Impl.RG.RouteBReferenceFieldMatchingChildSectors
import TiltedIsing.Impl.RG.RouteBReferenceRoutedCharge

/-! # Prepared plane leaf symbols in the rooted retained-field loop -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Classical Packet3 PlaneContract

/-- The fixed-colour, fixed-flavour lattice matching has a routed loop
integral of the incoming plane leaves. A nonzero reciprocal transfer
has value zero. At zero transfer, the original child mask and neutral
field labels determine the surviving factors. -/
theorem routeB_fieldMatchingPreparedLoop_of_incoming
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j M : ℕ) (band : ℝ) (hz : ‖z j‖ < 1)
    {U : SourceWord → Raw} (B : SelectedPlaneWords) (hU : PhysicalT2SourceCovariant D.shell.p U)
    {r m : ℕ} (d : JetKernelOneStepColorDatum r) (root : Fin r)
    (owner : Fin m → Fin r) (σ : Equiv.Perm (Fin d.pairs)) (w : Fin d.pairs → Fin 2)
    (hc : (diracWickContractionGraph d.family.blackVertex d.family.whiteVertex σ).reachableSetoid = ⊤)
    (α : Fin d.external → Fin 4) (u : Fin d.external → ℝ × ℝ)
    (η : Fin m → ℝ × ℝ) (col : Fin m → Fin 3)
    (hm : m ≤ M) (hu : ∀ l, momentumNorm (D.A (u l)) < 2 * infraredScale D.shell (j+1))
    (hη : ∀ l, ‖η l‖ ≤ band)
    (hRaw : ∀ e f (a : Fin f → JetLeg) x, (∑ l, referenceFlavorCharge (a l).1) ≠ 0 → U e f a x = 0)
    (hIncoming : Packet9RouteBPreparedIncomingOnBand D j band M U B)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hSectors : ∀ {n : ℕ} (c : Fin n → Fin 3),
      Summable (correctionSectorRow U c κ ρ (infraredScale D.shell j))) :
    let A : GaussianOccurrenceFamily (Fin r) (d.pairs+d.pairs+d.external) := d.family
    let G := sourceRGShellPairing D (criticalComplexShells D z true j)
    let I := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
    let f v := (A.words v).length
    let pivot (v : Fin r) : Fin (f v) := ⟨0, by change 0 < (d.family.words v).length; rw [d.length]; omega⟩
    let labels (v : Fin r) := routedSlotLabels σ w α ∘ (A.words v).get
    let X (v : Fin r) := {y : RouteBFieldChildAllocation A pivot owner v //
      (∀ l, (y.1.val l).1.1 = labels v l) ∧ (∀ l, (y.2 l).2 = col l.val)}
    let a (v : Fin r) := A.wickCenterCharges σ D.shell.p w α u v +
      referenceWickCenterMomentum (∑ l, if owner l = v then η l else 0)
    let total := (∑ l, infraredPhysicalMomenta D.shell.p α u l) + ∑ l, η l
    let leaf (t : Fin d.pairs → ℝ × ℝ) (v : Fin r) :=
      let p := routedSlotMomenta σ t u ∘ (A.words v).get
      let n := (item5AllocationSlots owner v).length
      let slots := item5AllocationSlotsEquiv owner v
      if d.mask v (fun l => (labels v l, JetMultiIndex.zero)) ∧
        (∑ l, referenceFlavorCharge (labels v l)) = 0 then
        ((f v).factorial : ℂ) / (n.factorial : ℂ) * (packet7C3SeedPhysicalFactor D (f v) : ℂ) *
          ∑ δ : Fin (f v) → JetMultiIndex,
            let β l := routeBVacuumJetLegEquiv D (labels v l, δ l)
            receiverLeaf D (B (f v) n β (fun k => col (slots k).val)) (selectedPlaneDirections ∘ β)
              (Sum.elim (fun l => referenceWickCenterMomentum (jetLabelSign (labels v l) • p l))
                (fun k => referenceWickCenterMomentum (η (slots k).val)))
      else 0
    InfraredReciprocalMomentum total →
    (∑' y : (v : Fin r) → X v, ∑' x : {x : Fin r → Pt // x root = 0},
      let W := (routeBFieldPinnedPlacementEquiv A root pivot owner).symm (fun v => (y v).val,x)
      routeBFieldMatchingTestedRow G U A d.mask owner σ α u η W.1.val W.2) =
    ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∫ k : {e : Fin d.pairs // e ∉ Set.range I.parentLine} → ReferenceSamplingPlane,
        if total = 0 then
          let t := referenceWickAngularMomentum ∘ I.routeMomenta a k
          (∏ e, criticalComplexShells D z true j (w e) (t e)) * ∏ v, leaf t v
        else 0 := by
  classical
  intro A G I f pivot labels X a total leaf hTotal
  let K (v : Fin r) (y : X v) := sourceRGRawMaskedInput A d.mask
    (fun _ => U ((item5AllocationSlots owner v).map y.val.2)) v
      (Prod.fst ∘ y.val.1.val) (Prod.snd ∘ y.val.1.val)
  let value := routeBMatchingIncomingSymbol A σ w α u X K
    (fun _ y k => (y.val.1.val k).2) (fun _ y k => (y.val.1.val k).1.2)
    owner η (fun k y => (finTwoArrowEquiv ℤ).symm (anchor (y.val.2 ⟨k,rfl⟩)))
  let charge (t : Fin d.pairs → ℝ × ℝ) (v : Fin r) :=
    (∑ l, infraredPhysicalMomenta D.shell.p (labels v) ((routedSlotMomenta σ t u) ∘ (A.words v).get) l) +
      ∑ l, if owner l = v then η l else 0
  have hf (v : Fin r) : 2 ≤ (A.words v).length := by
    change 2 ≤ (d.family.words v).length
    rw [d.length]
    omega
  have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
  have hK (v : Fin r) : Summable (fun y : X v => ‖K v y‖) := by
    have hMass := routeB_fieldChildMass_of_finiteSectors U hκ hρ hs hU.norm_translate hSectors A
      owner v (hf v) (pivot v)
    exact (hMass.comp_injective Subtype.val_injective).of_nonneg_of_le (fun _ => norm_nonneg _) (fun y => by
      unfold K sourceRGRawMaskedInput
      split
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _)
  have hRead (t v) (hLine : ∀ e, criticalComplexShells D z true j (w e) (t e) ≠ 0)
      (hRec : InfraredReciprocalMomentum (charge t v)) :
      value t v = if charge t v = 0 then leaf t v else 0 := by
    have h := routeB_fieldMatchingChildReadout_of_preparedIncoming D z j M band d owner σ w α u η col
      U B hm hu hη hRaw hIncoming t v hLine hRec
    by_cases hZero : charge t v = 0
    · rw [ite_eq_left hZero]
      dsimp only [charge, labels, A] at hZero
      simpa only [hZero, and_true] using h
    · rw [ite_eq_right hZero]
      dsimp only [charge, labels, A] at hZero
      simpa only [hZero, and_false, ite_false] using h
  have hSupport (t v) (hLine : ∀ e, criticalComplexShells D z true j (w e) (t e) ≠ 0)
      (hRec : InfraredReciprocalMomentum (charge t v)) (hValue : value t v ≠ 0) :
      charge t v = 0 := by
    by_contra h
    exact hValue ((hRead t v hLine hRec).trans (ite_eq_right h))
  refine (routeB_fieldMatchingIntegral_of_incomingSupport D z j hz hU A root σ w hc pivot owner
    α u η col d.degree d.length d.mask hK hTotal hSupport).trans ?_
  congr 1
  apply integral_congr_ae
  filter_upwards with k
  by_cases hZero : total = 0
  · rw [ite_eq_left hZero, ite_eq_left hZero]
    let t := referenceWickAngularMomentum ∘ I.routeMomenta a k
    change (∏ l, criticalComplexShells D z true j (w l) (t l)) * ∏ v, value t v =
      (∏ l, criticalComplexShells D z true j (w l) (t l)) * ∏ v, leaf t v
    by_cases hLine : (∏ l, criticalComplexShells D z true j (w l) (t l)) = 0
    · rw [hLine, zero_mul, zero_mul]
    · congr 1
      apply Finset.prod_congr rfl
      intro v _
      have hCharge : charge t v = 0 :=
        A.routeB_source_word_conserves root σ hc D.shell.p w α u owner η hZero k v
      have hRec : InfraredReciprocalMomentum (charge t v) := by
        rw [hCharge]
        exact ⟨0, 0, by ext <;> simp⟩
      rw [hRead t v (fun e => Finset.prod_ne_zero_iff.mp hLine e (Finset.mem_univ e)) hRec, ite_eq_left hCharge]
  · rw [ite_eq_right hZero, ite_eq_right hZero]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
