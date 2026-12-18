-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSeedOrdinary
public import TiltedIsing.Impl.RG.RouteBReferenceSeedPositive
import TiltedIsing.Impl.Reference.W4UniformChartBounds
public import TiltedIsing.Impl.RG.RouteBReferenceSeedProjection
import TiltedIsing.Impl.Reference.W4B1KineticIdentity
import TiltedIsing.Impl.Reference.W4B1SelectedMassZero
import TiltedIsing.Impl.Reference.W4B1SlopeLocal
import Mathlib.Tactic

/-! # Quadratic ordinary degree of the selected seed -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1 PlaneContract

/-- The quadratic shell-zero comparison on small selected charts.
The projected kinetic Dirac contact supplies the local correction in
the conserving sector. -/
theorem packet9RouteBReferenceSeed_hasSum_quadraticOrdinary_on_selected
    (support ρ : ℝ) (hSupport : 0 < support) (hρ : 0 < ρ) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ R > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), ‖g‖ ≤ R →
        ∀ (bandwidth : ℝ) (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders),
        let A := movingNativeChart (P.O i.1 i.2)
        let D := packet7C3SelectedChart P i
        (hfin : ∀ f n hf θ a, (∑' r, (((g : ℂ) / (packet7C3Parameters D).discriminant)^r •
            V f n hf θ a r).variation Set.univ) ≠ ⊤) →
        V.PinnedViaUV D →
        ∀ (χ τ : Fin 2 → Bool) (p : Fin 2 → ℝ × ℝ),
        let α l := ((routeBVacuumJetLegEquiv D).symm ((χ l, τ l), JetMultiIndex.zero)).1
        let z := ∑ l, infraredPhysicalMomenta D.shell.p α p l
        let Z := packet9RouteBReferenceAllOrderTaylorRun A bandwidth g c V hfin
        let Q := (routeBRestoreInitialOrdinaryQuartic A g { Z with source := -Z.source }).toPrimitive
        let B := prepared D g 0 (packet9RouteBReferencePlaneSeed D g c V hfin)
        let U : SelectedPlaneWords := fun f n β col =>
          ∑ π : Equiv.Perm (Fin f), ((π.sign : ℂ) / (f.factorial : ℂ)) •
            (B f n (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2)) col).map
              (fun x => x ∘ Sum.map π.symm id)
        let μ := Sum.elim (fun l => referenceWickCenterMomentum (jetLabelSign (α l) • p l))
          (referenceWickCenterMomentum ∘ (Fin.elim0 : Fin 0 → ℝ × ℝ))
        let slots := nativeUVC3LatticeSlots 2 0 (by omega)
        (∑ l, referenceFlavorCharge (α l)) = 0 →
        (∀ l, momentumNorm (D.A (p l)) < 2 * infraredScale D.shell 0) →
        InfraredReciprocalMomentum z →
        HasSum (fun y : (Fin 2 → JetMultiIndex) × RGAnchoredPositionTuple 1 =>
          let x := y.2.val ∘ slots.symm ∘ Sum.inl
          Q.sourcePrepared 0 [] 2 (fun l => (α l, y.1 l)) x *
            (jetSymbolPhase α p x * jetWordMultiplier α y.1 p))
          (if z = 0 then ((Nat.factorial 2) : ℂ) * (packet7C3SeedPhysicalFactor D 2 : ℂ) *
              (∑ δ : Fin 2 → JetMultiIndex,
                let β := fun l => ((χ l, τ l), δ l)
                receiverLeaf D (U 2 0 β Fin.elim0) (selectedPlaneDirections ∘ β) μ)
            else 0) := by
  classical
  obtain ⟨S₁, hS₁, H₁⟩ := selectedOrdinaryUVSeed_exactMomentumSupport support ρ hSupport hρ
  obtain ⟨S₂, hS₂, H₂⟩ := selectedLocalKineticIdentity_small support ρ hSupport hρ
  obtain ⟨S₃, hS₃, H₃⟩ := selectedOrdinaryUVSeed_localReadout_nu_eq_zero support ρ hSupport hρ
  refine ⟨min S₁ (min S₂ S₃), lt_min hS₁ (lt_min hS₂ hS₃), ?_⟩
  intro W b s P hs
  have hSmall := le_min_iff.mp hs
  have hSmall' := le_min_iff.mp hSmall.2
  obtain ⟨κ, R₁, _, hκ, hR₁, _, hFinite⟩ := H₁ W s b P hSmall.1
  obtain ⟨R₂, hR₂, hLocal⟩ := H₂ W s b P hSmall'.1
  obtain ⟨R₃, hR₃, hMass⟩ := H₃ W s b P hSmall'.2
  refine ⟨min R₁ (min R₂ R₃), lt_min hR₁ (lt_min hR₂ hR₃), ?_⟩
  intro i g hg bandwidth c V A D hfin hPin χ τ p α z Z Q B U μ slots hCharge hBand hRec
  have hg' : ‖(g : ℂ)‖ ≤ min R₁ (min R₂ R₃) := by simpa only [Complex.norm_real] using hg
  have hgR := le_min_iff.mp hg'
  have hgR' := le_min_iff.mp hgR.2
  let ν (f : ℕ) (a : Fin f → Bool × Bool) :=
    if hf : 2 ≤ f then (packet7C3SeedPhysicalFactor D f : ℂ) •
      routeBReferenceUVMeasure D g V f 0 hf Fin.elim0 a (hfin f 0 hf Fin.elim0 a)
    else 0
  have hν : ν = selectedOrdinaryUVEndpoint P i g :=
    packet9RouteBReferenceSeed_ordinaryEndpoint_eq_selected_of_pinnedViaUV P i g V _ hPin
  let σ := infraredScale D.shell 0
  let ζ := 1 + nativeStepRatio D g 0
  let K := (o4PretrimEndpoint D (packet7C3OrdinaryPhysicalCoefficients D ν)).normalize ζ
  let X := routeBOrientedTaylorRun A bandwidth g c V hfin
  have hG := hFinite i g hgR.1
  simp only [packet7C3SelectedNativeRatios_zero] at hG
  have hK : K.FiniteAt κ ρ σ := by
    dsimp only [K, ζ, σ]
    rw [hν]
    exact hG.1
  have hX : X.ordinary.FiniteAt κ ρ σ := by
    change (packet7C3SampledOrdinarySeed D ν ζ).normAt κ ρ σ < ⊤
    rw [hν, show σ = s.val / 2 from packet7W4_selectedChart_infraredScale_zero P i]
    exact hG.2.2.2.2.trans_lt ENNReal.ofReal_lt_top
  have h := packet9RouteBReferenceSeed_hasSum_ordinarySampled A bandwidth g c V hfin
    hκ hρ 0 α p hPin hK hX (by decide) hCharge hBand hRec
  change HasSum _ (if z = 0 then _ else 0) at h
  by_cases hz : z = 0
  · rw [ite_eq_left hz] at h ⊢
    let N : SelectedPlaneWords := fun f n β col =>
      (1 + nativeStepRatio D g 0)⁻¹ ^ (f / 2) •
        packet9RouteBReferencePlaneSeed D g c V hfin f n β col
    let Kc := selectedP180KineticSubtraction D g 0
    let γ (l : Fin 2) := (χ l, !τ l)
    have hN (β : ReceiverLegs 2) : IsFiniteMeasure (N 2 0 β Fin.elim0).variation := by
      let := packet9RouteBReferencePlaneSeed_finite D g c V hfin 2 0 β Fin.elim0
      simp only [N, VectorMeasure.variation_smul]
      infer_instance
    have hB (β : ReceiverLegs 2) : IsFiniteMeasure (B 2 0 β Fin.elim0).variation := by
      have hKc : IsFiniteMeasure (Kc 2 0 β Fin.elim0).variation := by
        simp only [Kc, selectedP180KineticSubtraction, prepared, smul_zero, zero_sub,
          VectorMeasure.variation_neg]
        infer_instance
      have hEq : B 2 0 β Fin.elim0 = N 2 0 β Fin.elim0 + Kc 2 0 β Fin.elim0 := by
        simp [B, N, Kc, selectedP180KineticSubtraction, prepared, sub_eq_add_neg]
      let := hN β
      let := hKc
      rw [hEq]
      exact isFiniteMeasure_of_le _ VectorMeasure.variation_add_le
    have hμ : μ = planeRetainedMomenta α p := by
      funext l
      cases l with
      | inl l => rfl
      | inr l => exact l.elim0
    have hγ : γ = planeColourOfLabel D ∘ α := by
      funext l
      let a k := (routeBVacuumJetLegEquiv D).symm ((χ k, τ k), JetMultiIndex.zero)
      have hlabel := routeBVacuumJetLabel_seedColour D a l
      rw [show (fun k => referenceTorus_jetToLabel (a k).1) =
          referenceTorus_jetToLabel ∘ (fun k => (a k).1) from rfl,
        seedLabelEquiv_jetToLabel_eq_planeColour] at hlabel
      change (χ l, !τ l) = planeColourOfLabel D (α l)
      simpa only [a, Equiv.apply_symm_apply] using hlabel.symm
    have hKinetic := selectedDegreeTwoKineticIdentity_of_localReadout P i g
      (hMass i g hgR'.2) (hLocal i g hgR'.1) α p hBand hz
      ⟨by decide, infraredBalanced_of_flavorCharge_zero α hCharge, hCharge⟩
    simp only [packet7C3SelectedNativeRatios_zero, packet7C3ComplexQuartic_real] at hKinetic
    have hP7 := selectedP180OrdinaryKineticContact_eq_P7 D g
      (selectedOrdinaryUVOrders P i) α p hBand hz
    have hKineticValue :
        (packet7C3SeedPhysicalFactor D 2 : ℂ) * receiverLocalAction D Kc Fin.elim0 γ μ =
          (JetKernel.localize D.shell.p σ ⟨0, 0, packet7C3Quartic D g 0⟩).symbol 1 α p -
            (JetKernel.localize D.shell.p σ (K.localReadout σ)).symbol 1 α p := by
      rw [hγ, hμ]
      dsimp only [K, σ, ζ]
      rw [hν]
      exact hP7.trans hKinetic
    have hPrep := packet9RouteBReference_projectedSeedLeaf_eq_receiverAction D B
      (Fin.elim0 : Fin 0 → Fin 3) χ τ μ hB
    have hNorm := packet9RouteBReference_projectedSeedLeaf_eq_receiverAction D N
      (Fin.elim0 : Fin 0 → Fin 3) χ τ μ hN
    change (∑ δ : Fin 2 → JetMultiIndex,
      let β := fun l => ((χ l, τ l), δ l)
      receiverLeaf D (U 2 0 β Fin.elim0) (selectedPlaneDirections ∘ β) μ) = _ at hPrep
    let F (p' : Slots 2 0 → Plane) :=
      (Nat.factorial 2 : ℂ) * (packet7C3SeedPhysicalFactor D 2 : ℂ) *
      (∑ δ : Fin 2 → JetMultiIndex,
        let β := fun l => ((χ l, τ l), δ l)
        receiverLeaf D
          (∑ π : Equiv.Perm (Fin 2), ((π.sign : ℂ) / (Nat.factorial 2 : ℂ)) •
            (N 2 0 (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2)) Fin.elim0).map
              (fun x => x ∘ Sum.map π.symm id)) (selectedPlaneDirections ∘ β) p')
    have hμ' : μ =
        referenceWickCenterMomentum ∘ Sum.elim (fun l => jetLabelSign (α l) • p l) Fin.elim0 := by
      funext l
      cases l with
      | inl l => rfl
      | inr l => exact l.elim0
    have hUV := packet9RouteBReferenceSeed_normalizedLeaf_ordinary D g c V hfin 0 (by decide) χ τ p
    change F (referenceWickCenterMomentum ∘
      Sum.elim (fun l => jetLabelSign (α l) • p l) Fin.elim0) =
      ζ⁻¹ ^ (2/2 : ℕ) * o4ContinuumEndpointSymbol (packet7C3OrdinaryPhysicalCoefficients D ν) 1 α p at hUV
    rw [← hμ'] at hUV
    rw [hPrep, packet9RouteBReference_seedPrepared_receiverAction D g c V hfin γ μ, mul_add, mul_add,
      ← hNorm]
    change HasSum _ (F μ + ((Nat.factorial 2 : ℂ) * (packet7C3SeedPhysicalFactor D 2 : ℂ)) *
      ((Nat.factorial 2 : ℂ)⁻¹ * receiverLocalAction D Kc Fin.elim0 γ μ))
    rw [hUV]
    have hf (x y : ℂ) :
        ((Nat.factorial 2 : ℂ) * x) * ((Nat.factorial 2 : ℂ)⁻¹ * y) = x * y := by
      norm_num [Nat.factorial_succ]
      <;> ring
    rw [hf, hKineticValue]
    change HasSum _
      ((JetKernel.localize D.shell.p σ ⟨0, 0, packet7C3Quartic D g 0⟩).symbol 1 α p +
        ζ⁻¹ ^ (2/2 : ℕ) * o4ContinuumEndpointSymbol (packet7C3OrdinaryPhysicalCoefficients D ν) 1 α p -
        (JetKernel.localize D.shell.p σ (K.localReadout σ)).symbol 1 α p) at h
    convert h using 1
    ring
  · rw [ite_eq_right hz] at h ⊢
    exact h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
