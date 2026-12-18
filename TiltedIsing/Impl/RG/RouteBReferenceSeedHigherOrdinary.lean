-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSeedOrdinary
public import TiltedIsing.Impl.RG.RouteBReferenceSeedPositive
import TiltedIsing.Impl.Reference.W4UniformChartBounds
import all TiltedIsing.Impl.Reference.C3SeedRoutedHigherDegree
import Mathlib.Tactic

/-! # Higher ordinary degrees of the selected seed -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1 PlaneContract

/-- The ordinary shell-zero comparison at degrees above two on
small selected charts. The prescribed quartic equals the one removed
in the sampled seed, and the prepared kinetic contact has degree two. -/
theorem packet9RouteBReferenceSeed_hasSum_higherOrdinary_on_selected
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
        ∀ (n : ℕ), n ≠ 0 → Even (n+2) → ∀ (χ τ : Fin (n+2) → Bool) (p : Fin (n+2) → ℝ × ℝ),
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
        let slots := nativeUVC3LatticeSlots (n+2) 0 (by omega)
        (∑ l, referenceFlavorCharge (α l)) = 0 →
        (∀ l, momentumNorm (D.A (p l)) < 2 * infraredScale D.shell 0) →
        InfraredReciprocalMomentum z →
        HasSum (fun y : (Fin (n+2) → JetMultiIndex) × RGAnchoredPositionTuple (n+1) =>
          let x := y.2.val ∘ slots.symm ∘ Sum.inl
          Q.sourcePrepared 0 [] (n+2) (fun l => (α l, y.1 l)) x *
            (jetSymbolPhase α p x * jetWordMultiplier α y.1 p))
          (if z = 0 then ((n+2).factorial : ℂ) * (packet7C3SeedPhysicalFactor D (n+2) : ℂ) *
              (∑ δ : Fin (n+2) → JetMultiIndex,
                let β := fun l => ((χ l, τ l), δ l)
                receiverLeaf D (U (n+2) 0 β Fin.elim0) (selectedPlaneDirections ∘ β) μ)
            else 0) := by
  classical
  obtain ⟨S₁, hS₁, H₁⟩ := selectedOrdinaryUVSeed_exactMomentumSupport support ρ hSupport hρ
  obtain ⟨S₂, hS₂, H₂⟩ := selectedOrdinaryUVSeed_withKineticAndQuartic support ρ hSupport hρ
  refine ⟨min S₁ S₂, lt_min hS₁ hS₂, ?_⟩
  intro W b s P hs
  obtain ⟨κ, R₁, C, hκ, hR₁, _, hFinite⟩ := H₁ W s b P (hs.trans (min_le_left _ _))
  obtain ⟨_, R₂, _, _, hR₂, _, hQuartic⟩ := H₂ W s b P (hs.trans (min_le_right _ _))
  refine ⟨min R₁ R₂, lt_min hR₁ hR₂, ?_⟩
  intro i g hg bandwidth c V A D hfin hPin n hn he χ τ p α z Z Q B U μ slots hCharge hBand hRec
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
  have hG₁ := hFinite i g (by simpa only [Complex.norm_real] using hg.trans (min_le_left _ _))
  have hG₂ := hQuartic i g (by simpa only [Complex.norm_real] using hg.trans (min_le_right _ _))
  simp only [packet7C3SelectedNativeRatios_zero] at hG₁ hG₂
  have hK : K.FiniteAt κ ρ σ := by
    dsimp only [K, ζ, σ]
    rw [hν]
    exact hG₁.1
  have hX : X.ordinary.FiniteAt κ ρ σ := by
    change (packet7C3SampledOrdinarySeed D ν ζ).normAt κ ρ σ < ⊤
    rw [hν, show σ = s.val / 2 from packet7W4_selectedChart_infraredScale_zero P i]
    exact hG₁.2.2.2.2.trans_lt ENNReal.ofReal_lt_top
  let L : JetLocalCoefficients := ⟨0, 0, packet7C3Quartic D g 0⟩
  have hLocal : L.quartic = (K.localReadout σ).quartic := by
    dsimp only [L, K, ζ, σ]
    rw [hν]
    exact hG₂.2.2.1.symm
  have h := packet9RouteBReferenceSeed_hasSum_ordinarySampled A bandwidth g c V hfin
    hκ hρ n α p hPin hK hX he hCharge hBand hRec
  change HasSum _ (if z = 0 then _ else 0) at h
  by_cases hz : z = 0
  · rw [ite_eq_left hz] at h ⊢
    change HasSum _
      ((JetKernel.localize D.shell.p σ L).symbol (n+1) α p +
        ζ⁻¹ ^ ((n+2)/2) * o4ContinuumEndpointSymbol
          (packet7C3OrdinaryPhysicalCoefficients D ν) (n+1) α p -
        (JetKernel.localize D.shell.p σ (K.localReadout σ)).symbol (n+1) α p) at h
    rw [localSymbols_eq_of_quartic_eq (s := σ) hLocal n hn α p] at h
    have hCancel (x y : ℂ) : x + y - x = y := by ring
    simp only [hCancel] at h
    have hB (β : Fin (n+2) → SelectedPlaneLeg) :
        B (n+2) 0 β Fin.elim0 = ζ⁻¹ ^ ((n+2)/2) •
          packet9RouteBReferencePlaneSeed D g c V hfin (n+2) 0 β Fin.elim0 := by
      cases n with
      | zero => exact (hn rfl).elim
      | succ n => simp [B, prepared, ζ]
    have hU (β : Fin (n+2) → SelectedPlaneLeg) : U (n+2) 0 β Fin.elim0 =
        ∑ π : Equiv.Perm (Fin (n+2)), ((π.sign : ℂ) / ((n+2).factorial : ℂ)) •
          ((ζ⁻¹ ^ ((n+2)/2) : ℂ) • packet9RouteBReferencePlaneSeed D g c V hfin
            (n+2) 0 (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2)) Fin.elim0).map
              (fun x => x ∘ Sum.map π.symm id) := by
      simp only [U, hB]
    have hμ : μ =
        referenceWickCenterMomentum ∘ Sum.elim (fun l => jetLabelSign (α l) • p l) Fin.elim0 := by
      funext l
      cases l with
      | inl l => rfl
      | inr l => exact l.elim0
    simp_rw [hU, hμ]
    rw [packet9RouteBReferenceSeed_normalizedLeaf_ordinary D g c V hfin n he χ τ p]
    exact h
  · rw [ite_eq_right hz] at h ⊢
    exact h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
