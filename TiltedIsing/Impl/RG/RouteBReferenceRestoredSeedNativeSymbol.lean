-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSummedSeedFourier
public import TiltedIsing.Impl.RG.RouteBReferenceRestoredZeroTransferSeed
import TiltedIsing.Impl.RG.RouteBReferenceSelectedSeedSupport
import TiltedIsing.Impl.RG.RouteBReferenceSeedPlanePhase
import TiltedIsing.Impl.Reference.W4MarkedReadSymbol
import TiltedIsing.Impl.Reference.W4B1KineticGeometry
import TiltedIsing.Impl.Reference.JointStepGuards
import TiltedIsing.Impl.RG.JetKernelClassOperations
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsFitting

/-! # Matching the restored zero-transfer seed to the native marked symbols -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51.FiniteWindow.TwoRun

/-- The initial marked marginal of the restored compact run agrees on
conserving tests with the chirality-weighted native marked symbols. The edge
amplitude and the incoming field divisor are those of the restored run. -/
theorem routeBRestoredInitialOrdinaryQuartic_zeroTransferSeed_symbol_of_viaUV
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (e : Fin 3)
    (n : ℕ) (a : Fin (n+2) → Fin 4) (q : Fin (n+2) → ℝ × ℝ)
    (hf : 2 ≤ n+2 ∧ Even (n+2) ∧ InfraredBalancedLabels a)
    (hb : 0 < b) (hbπ : 2*b < Real.pi)
    {κ ρ σ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hσ : 0 < σ) :
    let D := physicalNativeShellChart A
    let X := (routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A b g c V hfin)).toPrimitive
    let width := packet7InitialRadius D / 2
    let w (χ : Fin 1 → Bool) : ℤˣ := if χ 0 then 1 else -1
    (∀ i, ‖q i‖ ≤ jetEnlargedSamplingRadius D 0) → jetQuasiMomentum a q = 0 →
    jetWordMomentum D.shell.p (fun i => (a i, JetMultiIndex.zero)) = 0 →
    (∀ χ β r, ∀ᵐ x ∂(V (n+2) 1 hf.1 χ β r).variation, x (.inl 0) = 0) →
    (∀ χ β r E, MeasurableSet E → Weak51.FiniteWindow.ViaUV D 0 (fun L hL M =>
      let hT := mul_pos (packet7C3PositionScale_pos D) hL
      letI : Fact (0 < width * L) := ⟨hT⟩
      nativeUVC3TopCoefficient (width * L) width hT (packet7C3PositionScale_pos D)
        ⟨1, by norm_num⟩ 0 M r χ β (.inl 0) E) (V (n+2) 1 hf.1 χ β r E)) →
    (∀ χ, (markedUVRead D (markedUVBare D (w χ))).normAt 0 1 (infraredScale D.shell 0) < ⊤) →
    (∀ χ, (∑' r : ℕ, (markedUVRead D (markedUVOrderMeasures D (w χ)
      ((g : ℂ) / (packet7C3Parameters D).discriminant) r)).normAt 0 1 (infraredScale D.shell 0)) < ⊤) →
    ∀ (J : JetKernel (physicalKernelChart A false).p), J.FiniteAt κ ρ σ →
    (∀ m a x, HasSum (fun t : Pt => X.sourcePrepared 0 [(selectedPatchFourierCoord t,e)] m a x)
      (J.value m a x)) →
    J.symbol (n+1) a q =
      ∑ χ : Fin 1 → Bool, (-c e (referenceLatticeOrientedFlavor D (if χ 0 then 0 else 1)) /
        Weak51.packet9InitialDensity D g (w χ)) *
          ((markedUVRaw D g (w χ)).normalize (nativeDivisor D g 0)).symbol (n+1) a q := by
  classical
  intro D X width w hq hZero hCharge hPin hVia hBare hOrd J hJFin hJ
  let weight (χ : Fin 1 → Bool) :=
    ∏ i, (-c ((fun _ : Fin 1 => e) i) (referenceLatticeOrientedFlavor D (if χ i then 0 else 1))) /
      ((infraredScale D.shell 0 : ℂ) * Weak51.packet9InitialDensity D g (if χ i then 1 else -1))
  let E := nativeUVC3LatticeSlots (n+2) 1 hf.1
  let Q (i : Fin (n+2+1-1+1)) := (E i).elim (fun l => jetLabelSign (a l) • q l) (fun _ => 0)
  let a₀ : Fin (n+2) → JetLeg := fun i => (a i, JetMultiIndex.zero)
  have hSum : ∑ i, Q i = 0 := by
    rw [Fintype.sum_equiv E Q (Sum.elim (fun l => jetLabelSign (a l) • q l) (fun _ => 0))
      (fun _ => rfl), Fintype.sum_sum_type]
    simpa [jetQuasiMomentum] using hZero
  have hSlot (i : Fin (n+2+1-1+1)) : ‖Q i‖ ≤ routeBReferenceSlotRadius D (n+2) 1 hf.1 b i := by
    unfold Q routeBReferenceSlotRadius
    cases E i with
    | inl l =>
        have hn : ‖jetLabelSign (a l) • q l‖ = ‖q l‖ := by
          unfold jetLabelSign
          split <;> simp
        simpa only [Sum.elim_inl, hn] using hq l
    | inr l => simpa using hb.le
  have hLattice := routeBRestoredInitialOrdinaryQuartic_zeroTransferSeed_hasSum_of_marginal
    A b g c V hfin e n a₀ hf.2 (fun _ => rfl) hb hbπ Q hSum J hSlot (by simp [Q,E])
    (fun _ _ _ => hPin _ _ _) (fun y => hJ _ _ y.val)
  have hSym := hasSum_anchored_symbol_of_finiteAt hJFin hκ hρ hσ (n+1) a q
  have hTerm (y : RGAnchoredPositionTuple (n+1)) :
      J.value (n+2) a₀ y.val *
        (∏ i, o4WardSamplingPhase (Q (E.symm (.inl i))) (rgIntegerDisplacement (y.val i))) =
      ∑ m : Fin (n+2) → JetMultiIndex, J.value (n+2) (fun i => (a i,m i)) y.val *
        jetSymbolPhase a q y.val * jetWordMultiplier a m q := by
    simp only [Q, E.apply_symm_apply, Sum.elim_inl, ← markedSignedPhase_product]
    rw [Finset.sum_eq_single (fun _ => JetMultiIndex.zero)]
    · simp [a₀, jetWordMultiplier]
    · intro m _ hm
      have hz (t : Pt) : X.sourcePrepared 0 [(selectedPatchFourierCoord t,e)] (n+2)
          (fun i => (a i,m i)) y.val = 0 :=
        restoredSeed_singleton_eq_zero_of_jet A b g c V hfin _ _ _ _
          (fun hm' => hm (funext hm'))
      rw [(hJ _ _ y.val).unique (hasSum_zero.congr_fun hz), zero_mul, zero_mul]
    · simp
  have hValue := hSym.unique (hLattice.congr_fun fun y => (hTerm y).symm)
  let β (π : Equiv.Perm (Fin (n+2))) :=
    packet7C3SeedLabelEquiv D (n+2) (fun i => referenceTorus_jetToLabel (a (π i)))
  let F (π : Equiv.Perm (Fin (n+2))) (χ : Fin 1 → Bool) :=
    ∫ᵛ x, planeOrdinaryPhase D (a ∘ π) (q ∘ π) (fermionRestrict (n+2) 1 x)
      ∂[ContinuousLinearMap.mul ℝ ℂ; routeBReferenceUVMeasure D g V (n+2) 1 hf.1 χ (β π) (hfin _ _ _ _ _)]
  let d := (packet7C3SeedPhysicalFactor D (n+2) : ℂ)
  let γ := markedUVSeedSourceFactor D
  let z := (1 + nativeStepRatio D g 0)⁻¹ ^ ((n+2) / 2)
  have hTest (χ : Fin 1 → Bool) :
      (markedUVRaw D g (w χ)).symbol (n+1) a q =
        d * ∑ π : Equiv.Perm (Fin (n+2)), (π.sign : ℂ) * (γ * F π χ) := by
    have hc : (fun _ : Fin 1 => decide (w χ = 1)) = χ := by
      funext j
      rw [Fin.eq_zero j]
      cases h : χ 0
      · simpa only [w, h, ite_false, Bool.false_eq_true] using
          (show decide ((-1 : ℤˣ) = 1) = false by decide)
      · simp [w,h]
    have h := routeB_summedSeedFourier_eq_markedUVRaw_of_viaUV D V (w χ) g n a q hf hCharge hq hZero
    dsimp only at h
    rw [hc] at h
    exact h (hVia χ) (hBare χ) (hOrd χ) (hfin _ _ _ χ)
  have hPhase (π : Equiv.Perm (Fin (n+2))) (x : (Fin (n+2) ⊕ Fin 1) → ℝ × ℝ) :
      (∏ i, o4WardSamplingPhase
        ((packet7InitialRadius D / 2)⁻¹ • (packet7C3Parameters D).chartInv
          (Q (routeBReferenceFieldPerm (m := 1) hf.1 π i))) (x (E i))) =
      planeOrdinaryPhase D (a ∘ π) (q ∘ π) (fermionRestrict (n+2) 1 x) :=
    routeBReferenceSeed_zeroTransferPhase_eq_planeOrdinaryPhase D hf.1 a q π x
  have hValue' : J.symbol (n+1) a q =
      (z * (((n+2).factorial : ℂ) * d)) *
      (((n+2).factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin (n+2)), (π.sign : ℂ) *
        ∑ χ, weight χ * F π χ) := by
    refine hValue.trans (congrArg ((z * (((n+2).factorial : ℂ) * d)) * ·)
      (congrArg (((n+2).factorial : ℂ)⁻¹ * ·) ?_))
    refine Finset.sum_congr rfl fun π _ => congrArg ((π.sign : ℂ) * ·) ?_
    refine Finset.sum_congr rfl fun χ _ => congrArg (weight χ * ·) ?_
    have hLeft : packet7C3SeedLabelEquiv D (n+2) (fun i => referenceTorus_jetToLabel (a₀ i).1) =
        fun i => planeColourOfLabel D (a i) :=
      seedLabelEquiv_jetToLabel_eq_planeColour D a
    have hRight : β π = fun i => planeColourOfLabel D (a (π i)) :=
      seedLabelEquiv_jetToLabel_eq_planeColour D (a ∘ π)
    have hLabels : (packet7C3SeedLabelEquiv D (n+2)
        (fun i => referenceTorus_jetToLabel (a₀ i).1)) ∘ π = β π := by
      rw [hLeft, hRight]
      exact funext fun _ => rfl
    have hMeasure := congrArg (fun label =>
      routeBReferenceUVMeasure D g V (n+2) 1 hf.1 χ label (hfin _ _ _ _ _)) hLabels
    refine (congrArg (fun μ => ∫ᵛ x, (∏ i, o4WardSamplingPhase
      ((packet7InitialRadius D / 2)⁻¹ • (packet7C3Parameters D).chartInv
        (Q (routeBReferenceFieldPerm (m := 1) hf.1 π i))) (x (E i)))
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) hMeasure).trans ?_
    exact congrArg (fun H => ∫ᵛ x, H x ∂[ContinuousLinearMap.mul ℝ ℂ;
      routeBReferenceUVMeasure D g V (n+2) 1 hf.1 χ (β π) (hfin _ _ _ _ _)]) (funext (hPhase π))
  have hfac : ((n+2).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n+2)
  have hN (s : ℂ) :
      (z * (((n+2).factorial : ℂ) * d)) * (((n+2).factorial : ℂ)⁻¹ * s) = z * d * s := by
    field_simp <;> ring
  have hWeighted : γ * J.symbol (n+1) a q =
      z * ∑ χ, weight χ * (markedUVRaw D g (w χ)).symbol (n+1) a q := by
    rw [hValue', hN]
    simp_rw [hTest, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun χ _ => Finset.sum_congr rfl fun π _ => ?_
    ring
  have hγ : γ = (infraredScale D.shell 0 : ℂ)⁻¹ := by
    unfold γ markedUVSeedSourceFactor
    rw [radius_mul_sqrtDisc_eq]
  have hs : 0 < infraredScale D.shell 0 := div_pos D.shell.dStar.property (by positivity)
  apply mul_left_cancel₀ (show γ ≠ 0 by rw [hγ]; exact inv_ne_zero (by exact_mod_cast hs.ne'))
  rw [hWeighted]
  simp only [Finset.mul_sum, JetKernel.symbol_normalize]
  refine Finset.sum_congr rfl fun χ _ => ?_
  simp only [weight, Fin.prod_univ_one, hγ, div_eq_mul_inv, mul_inv_rev, z, w,
    nativeDivisor_eq_one_add_stepRatio]
  ring

end TiltedIsing.Impl.RG.Packet3
