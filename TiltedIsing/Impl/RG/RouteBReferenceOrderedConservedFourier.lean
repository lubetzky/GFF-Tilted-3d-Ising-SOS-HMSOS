-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceContractedRootConserved
public import TiltedIsing.Impl.RG.RouteBReferenceCarryFourier
public import TiltedIsing.Impl.RG.RouteBReferenceOrderedFieldFourierRoots

/-! # The conserved ordered-field Fourier sum with the carry retained -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Classical Packet3 PlaneContract

/-- The full conserved lattice read consists of the incoming carry and
the actual degree-grouped noncarry datum series. -/
theorem packet9RouteB_orderedFieldFourier_hasSum_conserved_degreeSum
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j M : ℕ) (band : ℝ) (hz : ‖z j‖ < 1)
    {U : SourceWord → Raw} (B : SelectedPlaneWords) (hU : PhysicalT2SourceCovariant D.shell.p U)
    {f m : ℕ} (hf : 2 ≤ f) (he : Even f)
    (α : Fin f → Fin 4) (u : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ) (col : Fin m → Fin 3)
    (hm : m ≤ M) (hu : ∀ l, momentumNorm (D.A (u l)) < 2 * infraredScale D.shell (j+1))
    (hNeutral : (∑ l, referenceFlavorCharge (α l)) = 0)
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
    total = 0 →
    HasSum (fun v : I => orderedField G U (e v) f (a v) (Y v ∘ Sum.inl) * test v)
      (((f.factorial : ℂ) / (m.factorial : ℂ)) * (packet7C3SeedPhysicalFactor D f : ℂ) *
        (∑ δ : Fin f → JetMultiIndex,
          let β l := routeBVacuumJetLegEquiv D (α l, δ l)
          receiverLeaf D (B f m β col) (selectedPlaneDirections ∘ β)
            (Sum.elim (fun l => referenceWickCenterMomentum (jetLabelSign (α l) • u l))
              (fun l => referenceWickCenterMomentum (η l)))) +
        ∑' k : RouteBContractedDegreeKey, ∑' b : RouteBFixedDegreeDatum k.2.val f,
          routeBConservedAllocatedRead D z j B b.val
            (α ∘ finCongr b.property.2.1) (u ∘ finCongr b.property.2.1) η col) := by
  intro G I Y e a test total hBounds hLine hTotal
  have hRec : InfraredReciprocalMomentum total := by
    rw [hTotal]
    exact ⟨0,0,by ext <;> simp⟩
  have hCarry := packet9RouteB_carryFieldFourier_hasSum D j M band G U B hIncoming
    hf he hm α u η col hNeutral hu hη hRec
  have hTotal' : (∑ l, infraredPhysicalMomenta D.shell.p α u l) + ∑ l, η l = 0 := hTotal
  rw [ite_eq_left hTotal'] at hCarry
  obtain ⟨hMass,hNoncarry⟩ := packet9RouteB_contractedRootFourier_eq_degreeSum D z j M band hz B hU
    hf α u η col hm hu hη hRaw hIncoming hκ hρ hCi hCg hGram hSmall hK hSectors hOrd hBox hBounds hLine hTotal
  let R (v : I × OrderedFieldRoot) :=
    orderedFieldRoot G U (e v.1) v.2 f (a v.1) (Y v.1 ∘ Sum.inl) * test v.1
  have hMass' : Summable (fun v => ‖R v‖) := hMass
  have hs : Summable (fun r : OrderedFieldRoot => ∑' v : I, R (v,r)) :=
    hMass'.of_norm.prod_symm.prod
  have hSum := packet9RouteB_orderedField_fourier_hasSum_of_rootMass G U hf col α u η hMass
  have hSplit : (∑' r : OrderedFieldRoot, ∑' v : I, R (v,r)) =
      (∑' v : I, R (v,.inl ())) + ∑' r : RouteBContractedRoot, ∑' v : I, R (v,.inr r) := by
    rw [Summable.tsum_sum (f := fun r : OrderedFieldRoot => ∑' v : I, R (v,r))
      Summable.of_finite (hs.comp_injective Sum.inr_injective)]
    rw [tsum_fintype, Fintype.sum_unique]
  change HasSum _ (∑' r : OrderedFieldRoot, ∑' v : I, R (v,r)) at hSum
  rw [hSplit] at hSum
  exact ((congrArg₂ (· + ·) hCarry.tsum_eq hNoncarry) ▸ hSum)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
