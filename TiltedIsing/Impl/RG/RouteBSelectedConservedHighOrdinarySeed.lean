-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedMatchingRead
public import TiltedIsing.Impl.RG.RouteBSelectedScalarProfileMatching
public import TiltedIsing.Impl.RG.RouteBSelectedOrdinaryRestoredSeed
import TiltedIsing.Impl.RG.RouteBReferencePlaneSeedRestored
import all TiltedIsing.Impl.RG.RouteBReferenceSeedProjection
public import TiltedIsing.Impl.RG.RouteBReferencePlaneSeed
public import TiltedIsing.Impl.RG.RouteBReferencePinnedUVLimits
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead
import TiltedIsing.Impl.RG.RouteBSelectedPinnedSeedCharge
import TiltedIsing.Impl.RG.RouteBSelectedPinnedFieldPermutation
import TiltedIsing.Impl.RG.RouteBReferencePinnedUVOrdinaryBudget
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusMarkKernelSymmetry
import all TiltedIsing.Impl.RG.RouteBSelectedMarkedCutPermutation

/-! # Higher-degree ordinary leaves of the L4 seeds -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal
open TiltedIsing.Impl.Reference Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet3

private theorem higherOrdinaryPreparedLeaf_symmetries
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hV : V.PinnedViaUV D)
    (hfin : ∀ f m hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters D).discriminant)^r • V f m hf χ α r).variation univ) ≠ ⊤)
    (k : ℕ) (he : Even (k+3))
    (α : Fin (k+3) → Bool × Bool) (p : Slots (k+3) 0 → ReferenceSamplingPlane)
    (hp : ∑ a, p a = 0) (π : Equiv.Perm (Fin (k+3))) :
    let B := prepared D g 0 (packet9RouteBReferencePlaneSeed D g c V hfin)
    let L (γ : Fin (k+3) → Bool × Bool) (q : Slots (k+3) 0 → ReferenceSamplingPlane) :=
      ∑ δ : Fin (k+3) → JetMultiIndex,
        let β : ReceiverLegs (k+3) := fun i => (γ i, δ i)
        receiverLeaf D (B (k+3) 0 β Fin.elim0) (selectedPlaneDirections ∘ β) q
    L (fun i => ((α i).1, !(α i).2)) p = L α p ∧
      L (α ∘ π) (p ∘ π.sumCongr (Equiv.refl (Fin 0))) = (π.sign : ℂ) * L α p := by
  classical
  intro B L
  let W (γ : Fin (k+3) → Bool × Bool) :=
    routeBReferenceUVMeasure D g V (k+3) 0 (by omega) Fin.elim0 γ (hfin (k+3) 0 (by omega) _ γ)
  let a := (1 + nativeStepRatio D g 0)⁻¹ ^ ((k+3) / 2)
  let j (γ : Fin (k+3) → Bool × Bool) (δ : Fin (k+3) → JetMultiIndex) : ReceiverLegs (k+3) :=
    fun i => (γ i, δ i)
  let δ₀ : Fin (k+3) → JetMultiIndex := fun _ => JetMultiIndex.zero
  have hWord (γ : Fin (k+3) → Bool × Bool) (δ : Fin (k+3) → JetMultiIndex) :
      B (k+3) 0 (j γ δ) Fin.elim0 = if δ = δ₀ then a • W γ else 0 := by
    have hc : (∀ l, (j γ δ l).2 = JetMultiIndex.zero) ↔ δ = δ₀ := ⟨funext, congrFun⟩
    change a • packet9RouteBReferencePlaneSeed D g c V hfin (k+3) 0 (j γ δ) Fin.elim0 - 0 = _
    rw [sub_zero]
    rw [packet9RouteBReferencePlaneSeed_apply D g c V hfin (by omega) he]
    by_cases hδ : δ = δ₀
    · rw [ite_eq_left (hc.mpr hδ), ite_eq_left hδ, Finset.sum_eq_single Fin.elim0]
      · simp only [Nat.factorial_zero, Nat.cast_one,
          Finset.univ_eq_empty, Finset.prod_empty, mul_one, one_smul]
        rfl
      · intro χ _ hχ
        exact (hχ (Subsingleton.elim _ _)).elim
      · intro h
        exact (h (Finset.mem_univ _)).elim
    · rw [ite_eq_right (mt hc.mp hδ), ite_eq_right hδ, smul_zero]
  have hRead (γ : Fin (k+3) → Bool × Bool) (q : Slots (k+3) 0 → ReferenceSamplingPlane) :
      L γ q = receiverLeaf D (a • W γ) (fun _ => []) q := by
    unfold L
    change (∑ δ, receiverLeaf D (B (k+3) 0 (j γ δ) Fin.elim0)
      (selectedPlaneDirections ∘ j γ δ) q) = _
    rw [Finset.sum_eq_single δ₀]
    · rw [hWord, ite_eq_left rfl]
      have hd : selectedPlaneDirections ∘ j γ δ₀ = fun _ => [] := by
        funext l
        simp [j, δ₀, selectedPlaneDirections, JetMultiIndex.zero]
      rw [hd]
    · intro δ _ hδ
      rw [hWord, ite_eq_right hδ]
      simp [receiverLeaf, planeLeafSymbolTerm, planeLeafReadout,
        VectorMeasure.integral_zero_vectorMeasure]
    · simp
  let γ (i : Fin (k+3)) := ((α i).1, !(α i).2)
  let e := π.sumCongr (Equiv.refl (Fin 0))
  let pin : Slots (k+3) 0 := .inl 0
  let R (x : Pos (k+3) 0) := referenceUV_reanchor pin (x ∘ e)
  have hR : Measurable R := (referenceUV_reanchor_measurable pin).comp
    (measurable_pi_iff.mpr fun l => measurable_pi_apply (e l))
  have hUVflip : W γ = W α := by
    unfold W routeBReferenceUVMeasure
    congr 1
    funext r
    congr 1
    cases r with
    | zero => rw [hV.ordinary_zero _ _ γ, hV.ordinary_zero _ _ α]
    | succ r =>
        simpa only [pow_zero, one_smul] using
          (hV.reverseCharge (m := 0) (by omega : 2 ≤ k+3) Fin.elim0 α (r+1) (by omega)).symm
  have hUVperm : W (α ∘ π) = (π.sign : ℂ) • (W α).map R := by
    unfold W routeBReferenceUVMeasure
    apply referenceUV_sumCoefficients_smul_map _ _ _ _ _ _ hR
    intro r
    cases r with
    | zero => simp [hV.ordinary_zero _ _ (α ∘ π), hV.ordinary_zero _ _ α]
    | succ r =>
        rw [hV.fieldPermute (m := 0) (by omega : 2 ≤ k+3) he Fin.elim0 α (r+1) (by omega) π]
        rw [VectorMeasure.map_smul, smul_comm]
        rfl
  constructor
  · rw [hRead, hRead, hUVflip]
  · rw [hRead, hRead, hUVperm, smul_comm, ← VectorMeasure.map_smul]
    have hp' : ∑ a, (p ∘ e) a = 0 := (Equiv.sum_comp e p).trans hp
    haveI : IsFiniteMeasure (a • W α).variation := complexMeasure_isFiniteMeasure_variation _
    have hCompose : (p ∘ e) ∘ e.symm = p := by
      funext l
      simp
    rcases Int.units_eq_one_or π.sign with h | h
    · have h' := receiverLeaf_markedCut_map D pin π (fun _ => []) (p ∘ e) hp' (a • W α) 1
      change receiverLeaf D ((1 : ℝ) • (a • W α).map R) (fun _ => []) (p ∘ e) =
        ((1 : ℝ) : ℂ) * receiverLeaf D (a • W α) (fun _ => []) ((p ∘ e) ∘ e.symm) at h'
      rw [hCompose] at h'
      change receiverLeaf D ((π.sign : ℂ) • (a • W α).map R) (fun _ => []) (p ∘ e) = _
      simpa only [h, Units.val_one, Int.cast_one, Complex.ofReal_one, one_smul, one_mul] using h'
    · have h' := receiverLeaf_markedCut_map D pin π (fun _ => []) (p ∘ e) hp' (a • W α) (-1)
      change receiverLeaf D ((-1 : ℝ) • (a • W α).map R) (fun _ => []) (p ∘ e) =
        ((-1 : ℝ) : ℂ) * receiverLeaf D (a • W α) (fun _ => []) ((p ∘ e) ∘ e.symm) at h'
      rw [hCompose] at h'
      change receiverLeaf D ((π.sign : ℂ) • (a • W α).map R) (fun _ => []) (p ∘ e) = _
      simpa only [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, Complex.ofReal_neg,
        Complex.ofReal_one, neg_smul, one_smul] using h'

/-- At depth zero, the raw compensated leaf of ordinary degree above
two agrees with the exterior-projected L4 leaf on conserving momenta. -/
theorem routeB_conservedHighOrdinarySeed_eq_of_pinnedUV
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hV : V.PinnedViaUV D)
    (hfin : ∀ f m hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters D).discriminant)^r • V f m hf χ α r).variation univ) ≠ ⊤)
    (Y : SelectedPlaneWords)
    (hOrd : finiteWindowCompensatedPlaneSeedRead D g (fun q => Y q.1 0 q.2.1 q.2.2))
    {f : ℕ} (he : Even f) (hf : 2 < f) (α : Fin f → Bool × Bool)
    (p : Slots f 0 → ReferenceSamplingPlane) (hp : ∑ a, p a = 0) :
    let B := prepared D g 0 (packet9RouteBReferencePlaneSeed D g c V hfin)
    let X := routeBScalarCoupledWords Y (packet9ChiralityTransport D c)
    let β (δ : Fin f → JetMultiIndex) : ReceiverLegs f := fun l => (α l, δ l)
    (∑ δ : Fin f → JetMultiIndex,
      receiverLeaf D (X f 0 (β δ) Fin.elim0) (selectedPlaneDirections ∘ β δ) p) =
    ∑ δ : Fin f → JetMultiIndex,
      receiverLeaf D (routeB_projectedReceivingWord B (β δ) Fin.elim0)
        (selectedPlaneDirections ∘ β δ) p := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, f = k+3 := ⟨f-3, by omega⟩
  intro B X β
  let L (γ : Fin (k+3) → Bool × Bool) (q : Slots (k+3) 0 → ReferenceSamplingPlane) :=
    ∑ δ : Fin (k+3) → JetMultiIndex,
      let b : ReceiverLegs (k+3) := fun i => (γ i, δ i)
      receiverLeaf D (B (k+3) 0 b Fin.elim0) (selectedPlaneDirections ∘ b) q
  have hRaw (b : ReceiverLegs (k+3)) : X (k+3) 0 b Fin.elim0 = B (k+3) 0 b Fin.elim0 := by
    unfold X routeBScalarCoupledWords
    rw [Finset.sum_eq_single (fun i : Fin 0 => Fin.elim0 i)]
    · simp only [Finset.univ_eq_empty, Finset.prod_empty, one_smul]
      have hcol : packet9MarkedChiralityColour ∘ (fun i : Fin 0 => Fin.elim0 i) = Fin.elim0 :=
        Subsingleton.elim _ _
      rw [hcol]
      exact routeB_compensatedPlaneSeed_eq_prepared_of_high_degree D g _
        _ (packet9RouteB_planeSeed_restoredSeed_of_pinnedViaUV D g c V hV hfin)
        _ hOrd he (by omega) b
    · intro ω _ hω
      exact (hω (Subsingleton.elim _ _)).elim
    · exact fun h => (h (Finset.mem_univ _)).elim
  simp_rw [hRaw]
  change L α p = _
  let γ (i : Fin (k+3)) := ((α i).1, !(α i).2)
  have hProj := packet9RouteBReference_projectedSeedLeaf_eq_receiverAction D B Fin.elim0
    (fun i => (α i).1) (fun i => (α i).2) p
    (fun b => complexMeasure_isFiniteMeasure_variation (B (k+3) 0 b Fin.elim0))
  rw [show (∑ δ : Fin (k+3) → JetMultiIndex,
      receiverLeaf D (routeB_projectedReceivingWord B (β δ) Fin.elim0)
        (selectedPlaneDirections ∘ β δ) p) =
      ((k+3).factorial : ℂ)⁻¹ * receiverAction D B Fin.elim0 γ p by
    simpa only [β, γ, routeB_projectedReceivingWord, Prod.eta] using hProj]
  have hΓ (π : Equiv.Perm (Fin (k+3))) :=
    higherOrdinaryPreparedLeaf_symmetries D g c V hV hfin k he α p hp π
  have hRead (π : Equiv.Perm (Fin (k+3))) :
      L (γ ∘ π) (p ∘ π.sumCongr (Equiv.refl (Fin 0))) = (π.sign : ℂ) * L α p := by
    have hperm : ∑ a, (p ∘ π.sumCongr (Equiv.refl (Fin 0))) a = 0 :=
      (Equiv.sum_comp _ p).trans hp
    have hflip := (higherOrdinaryPreparedLeaf_symmetries D g c V hV hfin k he
      (α ∘ π) _ hperm 1).1
    exact hflip.trans (hΓ π).2
  unfold receiverAction
  rw [receiverAlt_selectedJets]
  have hEach (π : Equiv.Perm (Fin (k+3))) :
      (π.sign : ℂ) * (∑ δ : Fin (k+3) → JetMultiIndex,
        let b : ReceiverLegs (k+3) := fun i => (γ (π i), δ (π i))
        receiverLeaf D (B (k+3) 0 b Fin.elim0) (selectedPlaneDirections ∘ b)
          (p ∘ π.sumCongr (Equiv.refl (Fin 0)))) = L α p := by
    let E : (Fin (k+3) → JetMultiIndex) ≃ (Fin (k+3) → JetMultiIndex) :=
      { toFun := fun δ => δ ∘ π
        invFun := fun δ => δ ∘ π.symm
        left_inv := by intro δ; funext i; simp [Function.comp_def]
        right_inv := by intro δ; funext i; simp [Function.comp_def] }
    have hreindex : (∑ δ : Fin (k+3) → JetMultiIndex,
        let b : ReceiverLegs (k+3) := fun i => (γ (π i), δ (π i))
        receiverLeaf D (B (k+3) 0 b Fin.elim0) (selectedPlaneDirections ∘ b)
          (p ∘ π.sumCongr (Equiv.refl (Fin 0)))) =
        L (γ ∘ π) (p ∘ π.sumCongr (Equiv.refl (Fin 0))) := by
      exact Equiv.sum_comp E (fun δ =>
        let b : ReceiverLegs (k+3) := fun i => (γ (π i), δ i)
        receiverLeaf D (B (k+3) 0 b Fin.elim0) (selectedPlaneDirections ∘ b)
          (p ∘ π.sumCongr (Equiv.refl (Fin 0))))
    rw [hreindex, hRead, ← mul_assoc]
    rcases Int.units_eq_one_or π.sign with h | h <;> simp [h]
  simp_rw [hEach]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀, one_mul]
  exact_mod_cast Nat.factorial_ne_zero (k+3)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
