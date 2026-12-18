-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedOrdinaryRestoredSeed
public import TiltedIsing.Impl.RG.SelectedOrdinaryKineticContact
import all TiltedIsing.Impl.RG.RouteBSelectedRestoredSeedReads
import TiltedIsing.Impl.RG.RouteBSelectedOneMarkReceiver
import all TiltedIsing.Impl.RG.SelectedReceiverAction
import TiltedIsing.Impl.RG.RouteBReferenceSeedProjection
import TiltedIsing.Impl.Reference.PlaneDatumTransfer

/-! # Alternating the physical seed on the restored state -/

public section

open MeasureTheory Set
open scoped BigOperators
open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

private theorem compensatedQuadraticGrouped
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Bool → ℂ)
    (V : SelectedPlaneWords) (hV : RestoredSeed D g c V)
    (Y : ∀ q : SectorWord 0, VM q.1 0) (hY : finiteWindowCompensatedPlaneSeedRead D g Y)
    (β : ReceiverLegs 2) :
    let N := (1 + nativeStepRatio D g 0)⁻¹ • V 2 0 β Fin.elim0
    let label (w : ℤˣ) : ReceiverLegs 2 :=
      fun i => (nativeCenteredZeroColors (.inr w) i, JetMultiIndex.zero)
    let K (w : ℤˣ) := (-(1+nativeStepRatio D g 0)⁻¹) • kineticSeedMeasure D (nativeStepRatio D g 0) w
    Y ⟨2,β,Fin.elim0⟩ = (∑ w : {w // label w = β}, K w.val) + N := by
  classical
  intro N label K
  let Q (β : ReceiverLegs 2) : SectorWord 0 := ⟨2,β,Fin.elim0⟩
  have hTag (w : ℤˣ) : auxiliaryCompensatedSectorWord (.inr w) = Q (label w) := rfl
  have hInj : Function.Injective Q := fun β β' h =>
    congrArg Prod.fst (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  by_cases hb : ∀ i, (β i).2 = JetMultiIndex.zero
  · let α (i : Fin 2) := (β i).1
    have hβ : (fun i => (α i, JetMultiIndex.zero)) = β := funext fun i => Prod.ext rfl (hb i).symm
    let e : {w : ℤˣ // auxiliaryCompensatedSectorWord (.inr w) = Q β} ≃ {w : ℤˣ // label w = β} :=
      Equiv.subtypeEquivRight fun w => ⟨fun h => hInj ((hTag w).symm.trans h),
        fun h => (hTag w).trans (congrArg Q h)⟩
    letI : Fintype {w : ℤˣ // auxiliaryCompensatedSectorWord (.inr w) = Q β} := Fintype.ofFinite _
    ext E hE : 1
    have h := routeB_compensatedPlaneSeed_add_kinetic_of_restoredSeed D g c V hV Y hY 0 α E hE
    dsimp only at h
    rw [hβ] at h
    have hN : prepared D g 0 V 2 0 β Fin.elim0 = N := by
      simp [prepared, N, selectedPlaneDirections, hb, JetMultiIndex.zero]
    rw [hN] at h
    rw [h, tsum_fintype]
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_sum, Finset.sum_apply]
    rw [add_comm]
    congr 1
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  · obtain ⟨_, _, _, hSeed⟩ := hY
    letI : IsEmpty (auxiliaryCompensatedSectorWord ⁻¹' {Q β}) := ⟨fun x => by
      have hx : auxiliaryCompensatedSectorWord x.val = Q β := x.property
      have hBare (q : SectorWord 0) (H : auxiliaryCompensatedSectorWord x.val = q) :
          ∀ i, (q.2.1 i).2 = JetMultiIndex.zero := by
        subst q
        intro i
        rfl
      exact hb (hBare (Q β) hx)⟩
    letI : IsEmpty {w : ℤˣ // label w = β} := ⟨fun w =>
      hb fun i => congrArg (fun γ : ReceiverLegs 2 => (γ i).2) w.property.symm⟩
    have hV0 := routeB_restoredSeed_word_eq_zero_of_jet D g c V hV even_two (by decide)
      (by decide) β Fin.elim0 hb
    simp only [N, hV0, smul_zero, Fintype.sum_empty, add_zero]
    ext E hE : 1
    exact (hSeed (Q β) E hE).unique (hasSum_empty (β := auxiliaryCompensatedSectorWord ⁻¹' {Q β}))

/-- At conserved momenta of the retained band, alternating the physical
quadratic seed replaces its two signed interpolations by the restored kinetic
Dirac contacts. The ordinary UV measure is that of the same restored seed. -/
theorem routeB_compensatedQuadraticAction_eq_prepared_of_restoredSeed
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Bool → ℂ)
    (V : SelectedPlaneWords) (hV : RestoredSeed D g c V)
    (Y : ∀ q : SectorWord 0, VM q.1 0) (hY : finiteWindowCompensatedPlaneSeedRead D g Y)
    (hFinite : ∀ β : ReceiverLegs 2, IsFiniteMeasure (prepared D g 0 V 2 0 β Fin.elim0).variation)
    (β : Fin 2 → Fin 4) (q : Fin 2 → ℝ × ℝ)
    (hq : ∀ i, momentumNorm (D.A (q i)) < 2 * infraredScale D.shell 0)
    (hCons : (∑ i, infraredPhysicalMomenta D.shell.p β q i) = 0) :
    let α := planeColourOfLabel D ∘ β
    let p := planeRetainedMomenta β q
    receiverAction D (finiteWindowOrdinaryAsPlaneWords Y) Fin.elim0 α p =
      receiverAction D (prepared D g 0 V) Fin.elim0 α p := by
  classical
  intro α p
  let z := nativeStepRatio D g 0
  let N : SelectedPlaneWords := fun f m β col => (1+z)⁻¹^(f/2) • V f m β col
  let K (w : ℤˣ) := (-(1+z)⁻¹) • kineticSeedMeasure D z w
  let label (w : ℤˣ) : ReceiverLegs 2 :=
    fun i => (nativeCenteredZeroColors (.inr w) i, JetMultiIndex.zero)
  let γ (π : Equiv.Perm (Fin 2)) (b : ReceiverLegs 2) :=
    if (fun i => (b i).1) = α ∘ π then (1 : ℂ) else 0
  let pπ (π : Equiv.Perm (Fin 2)) := p ∘ Equiv.sumCongr π (Equiv.refl (Fin 0))
  have hK (w : ℤˣ) : IsFiniteMeasure (K w).variation := by
    haveI : IsFiniteMeasure (kineticSeedMeasure D z w).variation :=
      kineticMeasure_isFiniteMeasure D (kineticMultiplierConst D) z w
    simp only [K, VectorMeasure.variation_smul]
    infer_instance
  have hN (b : ReceiverLegs 2) : IsFiniteMeasure (N 2 0 b Fin.elim0).variation := by
    letI := hFinite b
    let K₀ := selectedP180KineticSubtraction D g 0 2 0 b Fin.elim0
    haveI : IsFiniteMeasure K₀.variation := by
      simp only [K₀, selectedP180KineticSubtraction, prepared, smul_zero, zero_sub,
        VectorMeasure.variation_neg]
      infer_instance
    have hB : prepared D g 0 V 2 0 b Fin.elim0 = N 2 0 b Fin.elim0 + K₀ := by
      simp [N, z, K₀, selectedP180KineticSubtraction, prepared, sub_eq_add_neg]
    rw [eq_sub_of_add_eq hB.symm]
    exact isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hGroup (π : Equiv.Perm (Fin 2)) :
      (∑ b : ReceiverLegs 2, γ π b * receiverLeaf D (Y ⟨2,b,Fin.elim0⟩)
        (selectedPlaneDirections ∘ b) (pπ π)) =
      (∑ w : ℤˣ, γ π (label w) * receiverLeaf D (K w) (selectedPlaneDirections ∘ label w) (pπ π)) +
        ∑ b, γ π b * receiverLeaf D (N 2 0 b Fin.elim0) (selectedPlaneDirections ∘ b) (pπ π) := by
    have hb (b : ReceiverLegs 2) : Y ⟨2,b,Fin.elim0⟩ =
        (∑ w : {w // label w = b}, K w.val) + N 2 0 b Fin.elim0 := by
      simpa only [N, Nat.reduceDiv, pow_one] using compensatedQuadraticGrouped D g c V hV Y hY b
    simp only [hb]
    exact receiverLeaf_group D label K (fun b => N 2 0 b Fin.elim0) hK hN (γ π) (pπ π)
  let T (w : ℤˣ) := planeLabelTerm D nativeCenteredZeroDegree nativeCenteredZeroColors (fun _ _ => [])
    (nativeCenteredZeroMeasure z ((g : ℂ) / (packet7C3Parameters D).discriminant)
      (fun f _ _ _ => (0 : VM f 0)) (kineticSeedMeasure D z)) 2 (.inr w) β q
  have hT (w : ℤˣ) : T w = ∑ π : Equiv.Perm (Fin 2), (π.sign : ℂ) *
      (γ π (label w) * receiverLeaf D (K w) (selectedPlaneDirections ∘ label w) (pπ π)) := by
    unfold T planeLabelTerm
    rw [dif_pos (show nativeCenteredZeroDegree (.inr w) = 2 from rfl)]
    refine Finset.sum_congr rfl fun π _ => congrArg ((π.sign : ℂ) * ·) ?_
    have hColor : (∀ i, planeColourOfLabel D (β (π i)) = nativeCenteredZeroColors (.inr w) i) ↔
        (fun i => (label w i).1) = α ∘ π :=
      ⟨fun h => funext fun i => (h i).symm, fun h i => (congrFun h i).symm⟩
    have hP : pπ π = planeRetainedMomenta (β ∘ π) (q ∘ π) := by
      exact (planeRetainedMomenta_comp π β q).symm
    unfold planeColourLeaf
    split
    · rename_i h
      have hc : (fun i => (label w i).1) = α ∘ π := hColor.mp (fun i => h i)
      rw [show γ π (label w) = 1 from if_pos hc, one_mul, hP]
      have hdirs : selectedPlaneDirections ∘ label w = fun _ => [] := by
        funext i
        simp [label, selectedPlaneDirections, JetMultiIndex.zero]
      rw [hdirs]
      rfl
    · rename_i h
      have hc : ¬ (fun i => (label w i).1) = α ∘ π :=
        fun he => h (fun i => hColor.mpr he i)
      rw [show γ π (label w) = 0 from if_neg hc, zero_mul]
  have hPhysical : receiverAction D (finiteWindowOrdinaryAsPlaneWords Y) Fin.elim0 α p =
      receiverAction D N Fin.elim0 α p + ∑ w, T w := by
    unfold receiverAction receiverAlt
    change (∑ π : Equiv.Perm (Fin 2), (π.sign : ℂ) *
      ∑ b, γ π b * receiverLeaf D (Y ⟨2,b,Fin.elim0⟩) (selectedPlaneDirections ∘ b) (pπ π)) = _
    simp only [hGroup, mul_add, Finset.sum_add_distrib, hT]
    rw [add_comm]
    congr 1
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  have hKin := selectedP180OrdinaryKineticContact_eq_P7 D g
    (fun f _ _ _ => (0 : VM f 0)) β q hq hCons
  let a := (packet7C3SeedPhysicalFactor D 2 : ℂ)
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (by
    have := packet7InitialRadius_half_pos D
    unfold packet7C3SeedPhysicalFactor
    rw [packet9_infraredScale_zero]
    positivity [D.shell.dStar.property])
  have hReplace : (∑ w, T w) =
      receiverLocalAction D (selectedP180KineticSubtraction D g 0) Fin.elim0 α p := by
    apply mul_left_cancel₀ ha
    rw [Finset.mul_sum]
    exact hKin.symm
  have hPrepared := restoredQuadraticPreparedAction_add_kinetic D g V hFinite α p
  rw [hPhysical, hReplace, hPrepared]

/-- All positive even field degrees of the ordinary and marked seed
have the receiving actions of the same restored state. The ordinary
quadratic action uses the strict shell-zero band and conserved momenta. -/
theorem routeB_compensatedSeedReceiverReads_of_incomingMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {x : ℝ // 0 < x}} (P : VacuumPacketOneMember W support s b) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), ‖(g : ℂ)‖ < δ →
      ∀ (c : Fin 3 → Bool → ℂ) (κ L₀ : ℝ) (V : State),
        let D := packet7C3SelectedChart P i
        0 < κ → vacuumRatio D g L₀ → RestoredSeed D g c (V 0) → incomingMass D g κ V →
        ∀ (Y : ∀ q : SectorWord 0, VM q.1 0), finiteWindowCompensatedPlaneSeedRead D g Y →
        (∀ f, Even f → 0 < f → ∀ (β : Fin f → Fin 4) (q : Fin f → ℝ × ℝ),
          (∀ i, momentumNorm (D.A (q i)) < 2 * infraredScale D.shell 0) →
          (∑ i, infraredPhysicalMomenta D.shell.p β q i) = 0 →
          let α := planeColourOfLabel D ∘ β
          let p := planeRetainedMomenta β q
          receiverAction D (finiteWindowOrdinaryAsPlaneWords Y) Fin.elim0 α p =
            receiverAction D (prepared D g 0 (V 0)) Fin.elim0 α p) ∧
        (∀ f, Even f → 0 < f → ∀ (col : Fin 1 → Fin 3) (α : Fin f → Bool × Bool)
          (p : Slots f 1 → ReferenceSamplingPlane), (∑ l, p l) = 0 →
          receiverAction D (prepared D g 0 (V 0)) col α p =
            receiverAction D (receiverWords D g c 0 (V 0)) col α p) ∧
        (∀ f, Even f → 0 < f → ∀ (col : Colour) (α : Fin f → Bool × Bool)
          (p : Slots f 2 → ReferenceSamplingPlane), (∑ l, p l) = 0 →
          receiverAction D (prepared D g 0 (V 0)) col α p =
            receiverAction D (receiverWords D g c 0 (V 0)) col α p) := by
  obtain ⟨δ, hδ, H⟩ := routeB_restoredSeedReads_of_incomingMass P
  refine ⟨δ, hδ, ?_⟩
  intro i g hg c κ L₀ V D hκ hRatio hV hMass Y hY
  obtain ⟨_, hOne, hTwo⟩ := H i g hg c κ L₀ V hκ hRatio hV hMass
  refine ⟨?_, fun f he hf col α p hp => (hOne f he hf col α p hp).symm,
    fun f he hf col α p hp => (hTwo f he hf col α p hp).symm⟩
  intro f he hf β q hq hCons
  by_cases h : f = 2
  · subst f
    exact routeB_compensatedQuadraticAction_eq_prepared_of_restoredSeed D g c (V 0) hV Y hY
      (fun γ => (hMass 0 2 0 even_two (by decide) (by decide) γ Fin.elim0).1)
      β q hq hCons
  have hLarge : 2 < f := by obtain ⟨k, hk⟩ := he; omega
  unfold receiverAction receiverAlt
  refine Finset.sum_congr rfl fun π _ => congrArg ((π.sign : ℂ) * ·) ?_
  refine Finset.sum_congr rfl fun γ _ => ?_
  dsimp only
  rw [show finiteWindowOrdinaryAsPlaneWords Y f 0 γ Fin.elim0 = Y ⟨f,γ,Fin.elim0⟩ from rfl,
    routeB_compensatedPlaneSeed_eq_prepared_of_high_degree D g c (V 0) hV Y hY he hLarge γ]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
