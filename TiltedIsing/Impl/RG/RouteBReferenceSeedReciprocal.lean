-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePreparedEndpoint
public import TiltedIsing.Impl.RG.RouteBReferenceMixedCutoff
public import TiltedIsing.Impl.RG.ChiralityDictionary
public import TiltedIsing.Impl.RG.RouteBReferencePinnedUVLimits
public import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorSupport
public import TiltedIsing.Impl.RG.JetKernelLowSymbolInterior
import TiltedIsing.Impl.Reference.W4MarkedReadSymbol
import TiltedIsing.Impl.Reference.W4B1Neutrality
import Mathlib.Tactic

/-! # Fourier sectors of the positive-source Route B seed -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The positive all-order seed readout in both reciprocal sectors, with
the conserving value written as the UV sampling integral. -/
theorem packet9RouteBReferenceSeed_hasSum_sampled
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    {f n : ℕ} (hf : 2 ≤ f) (he : Even f) (hn : 1 ≤ n)
    (col : Fin n → Fin 3) (α : Fin f → Fin 4) (p : Fin f → ℝ × ℝ)
    (η : Fin n → ℝ × ℝ) (hb : 0 < b) (hbπ : 2 * b < Real.pi) :
    let D := physicalNativeShellChart A
    let Z := packet9RouteBReferenceAllOrderTaylorRun A b g c V hfin
    let Q := (routeBRestoreInitialOrdinaryQuartic A g { Z with source := -Z.source }).toPrimitive
    let s := nativeUVC3LatticeSlots f n hf
    let z := (∑ l, infraredPhysicalMomenta D.shell.p α p l) + ∑ i, η i
    V.PinnedViaUV D →
    (∑ l, referenceFlavorCharge (α l)) = 0 →
    (∀ l, momentumNorm (D.A (p l)) < 2 * infraredScale D.shell 0) →
    (∀ i, ‖η i‖ ≤ b) →
    InfraredReciprocalMomentum z →
    let q i := Sum.elim (fun l => jetLabelSign (α l) • p l) η (s i)
    let β := packet7C3SeedLabelEquiv D f (fun l => referenceTorus_jetToLabel (α l))
    let weight (χ : Fin n → Bool) :=
      ∏ i, packet9ChiralityTransport D c (col i) (χ i) /
        ((infraredScale D.shell 0 : ℂ) * packet9InitialDensity D g (if χ i then 1 else -1))
    HasSum (fun y : (Fin f → JetMultiIndex) × RGAnchoredPositionTuple (f+n-1) =>
      let x := y.2.val ∘ s.symm
      let e := fun i => (selectedPatchFourierCoord (x (.inr i)), col i)
      Q.sourcePrepared 0 (List.ofFn e) f (fun l => (α l,y.1 l)) (x ∘ Sum.inl) *
        (jetSymbolPhase α p (x ∘ Sum.inl) * jetWordMultiplier α y.1 p) *
        ∏ i, o4WardSamplingPhase (η i) (rgIntegerDisplacement (x (.inr i))))
      (if z = 0 then
        ((1 + nativeStepRatio D g 0)⁻¹ ^ (f / 2) *
          ((f.factorial : ℂ) * (packet7C3SeedPhysicalFactor D f : ℂ))) *
        ((f.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin f), (Equiv.Perm.sign π : ℂ) *
          ∑ χ, weight χ * ∫ᵛ x, (∏ i, o4WardSamplingPhase
            ((packet7InitialRadius D / 2)⁻¹ • (packet7C3Parameters D).chartInv
              (q (routeBReferenceFieldPerm hf π i))) (x (s i)))
            ∂[ContinuousLinearMap.mul ℝ ℂ;
              routeBReferenceUVMeasure D g V f n hf χ (β ∘ π) (hfin _ _ _ _ _)])
      else 0) := by
  classical
  intro D Z Q s z hPin hCharge hBand hη hRec q β weight
  let a : Fin f → JetLeg := fun i => (α i, JetMultiIndex.zero)
  have hqSum : ∑ i, q i = z := by
    rw [Fintype.sum_equiv s q (Sum.elim (fun l => jetLabelSign (α l) • p l) η)
      (fun _ => rfl), Fintype.sum_sum_type]
    dsimp only [z]
    rw [jetPhysicalMomentum_sum, referenceWordMomentum_eq_zero_of_flavorNeutral _ a hCharge,
      zero_add]
    rfl
  have hq (i) : ‖q i‖ ≤ routeBReferenceSlotRadius D f n hf b i := by
    change ‖Sum.elim (fun l => jetLabelSign (α l) • p l) η (s i)‖ ≤
      (s i).elim (fun _ => jetEnlargedSamplingRadius D 0) (fun _ => b)
    cases hs : s i with
    | inl l =>
      simp only [Sum.elim_inl]
      have hl := jetAdaptedLowRegion_subset_enlargedBall D 0
        (show (⟨(p l).1, (p l).2⟩ : ℂ) ∈ jetAdaptedLowRegion D 0 from (hBand l).le)
      rw [Metric.mem_closedBall, dist_zero_right] at hl
      have hnorm : ‖p l‖ ≤ ‖(⟨(p l).1, (p l).2⟩ : ℂ)‖ := by
        rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
        exact ⟨Complex.abs_re_le_norm ⟨(p l).1, (p l).2⟩,
          Complex.abs_im_le_norm ⟨(p l).1, (p l).2⟩⟩
      rw [norm_smul]
      simpa [jetLabelSign, apply_ite] using (hnorm.trans hl)
    | inr l => exact hη l
  let F (y : (Fin f → JetMultiIndex) × RGAnchoredPositionTuple (f+n-1)) :=
    let x := y.2.val ∘ s.symm
    let e := fun i => (selectedPatchFourierCoord (x (.inr i)), col i)
    Q.sourcePrepared 0 (List.ofFn e) f (fun l => (α l,y.1 l)) (x ∘ Sum.inl) *
      (jetSymbolPhase α p (x ∘ Sum.inl) * jetWordMultiplier α y.1 p) *
      ∏ i, o4WardSamplingPhase (η i) (rgIntegerDisplacement (x (.inr i)))
  change HasSum F _
  let E (y : RGAnchoredPositionTuple (f+n-1)) :
      (Fin f → JetMultiIndex) × RGAnchoredPositionTuple (f+n-1) :=
    (fun _ => JetMultiIndex.zero, y)
  have hE : Function.Injective E := fun _ _ h => congrArg Prod.snd h
  apply (hE.hasSum_iff (f := F) ?_).mp
  · refine HasSum.congr_fun (f := fun y : RGAnchoredPositionTuple (f+n-1) =>
      let x := y.val ∘ s.symm
      let e := fun i => (selectedPatchFourierCoord (x (.inr i)), col i)
      Q.sourcePrepared 0 (List.ofFn e) f a (x ∘ Sum.inl) *
        ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i))) ?_ ?_
    swap
    intro y
    have hPhase :
        (∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i))) =
          jetSymbolPhase α p (y.val ∘ s.symm ∘ Sum.inl) *
            ∏ i, o4WardSamplingPhase (η i) (rgIntegerDisplacement (y.val (s.symm (.inr i)))) := by
      rw [Fintype.prod_equiv s _ (fun i => o4WardSamplingPhase
        (Sum.elim (fun l => jetLabelSign (α l) • p l) η i)
        (rgIntegerDisplacement (y.val (s.symm i)))) (fun i => by simp [q]),
        Fintype.prod_sum_type, markedSignedPhase_product]
      rfl
    simp only [F, E, Function.comp_apply, jetWordMultiplier, jetLegMultiplier_zero,
      Finset.prod_const_one, mul_one]
    rw [hPhase]
    exact mul_assoc _ _ _
    by_cases hz : z = 0
    · rw [ite_eq_left hz]
      simp only [weight, packet9ChiralityTransport, packet9FlavorChiralityEquiv_symm]
      exact packet9RouteBReferencePrepared_zero_hasSum A b g c V hfin n f hn col a
        ⟨hf, he, infraredBalanced_of_flavorCharge_zero α hCharge⟩ (fun _ => rfl)
        hb hbπ q (hqSum.trans hz) hq (fun π χ k => (hPin f n hf χ _ k).1)
    · rw [ite_eq_right hz]
      exact packet9RouteBReferencePrepared_zero_hasSum_zero_of_reciprocal
        A b g c V hfin n f hn col a ⟨hf, he, infraredBalanced_of_flavorCharge_zero α hCharge⟩
        (fun _ => rfl) hb hbπ q (hqSum ▸ hRec) (hqSum ▸ hz) hq
        (fun π χ k => (hPin f n hf χ _ k).1)
  · intro y hy
    have hj : ¬ ∀ i, y.1 i = JetMultiIndex.zero := by
      intro hjet
      apply hy
      exact ⟨y.2, Prod.ext (funext hjet).symm rfl⟩
    let x := y.2.val ∘ s.symm
    let e := fun i => (selectedPatchFourierCoord (x (.inr i)), col i)
    have hne : List.ofFn e ≠ [] := by
      intro hw
      have hlen := congrArg List.length hw
      simp at hlen
      omega
    obtain ⟨d, ds, hw⟩ := List.exists_cons_of_ne_nil hne
    have hw0 := packet9RouteBReferencePrepared_zero_of_not_UVSupport A b g c V hfin
      (d, ds) f (fun l => (α l, y.1 l)) (x ∘ Sum.inl) (fun hh => hj hh.2)
    change F y = 0
    dsimp only [F]
    change Q.sourcePrepared 0 (List.ofFn e) f _ (x ∘ Sum.inl) * _ * _ = 0
    rw [hw, hw0, zero_mul, zero_mul]

/-- At shell zero the prepared symbol of any positive ordered source word
vanishes in the nonzero reciprocal sector. The derivative index is included
in the signed series, with only the zero derivative supported at the UV seed. -/
theorem packet9RouteBReferenceSeed_hasSum_zero_of_reciprocal
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    {f n : ℕ} (hf : 2 ≤ f) (he : Even f) (hn : 1 ≤ n)
    (col : Fin n → Fin 3) (α : Fin f → Fin 4) (p : Fin f → ℝ × ℝ)
    (η : Fin n → ℝ × ℝ) (hb : 0 < b) (hbπ : 2 * b < Real.pi) :
    let D := physicalNativeShellChart A
    let Z := packet9RouteBReferenceAllOrderTaylorRun A b g c V hfin
    let Q := (routeBRestoreInitialOrdinaryQuartic A g { Z with source := -Z.source }).toPrimitive
    let s := nativeUVC3LatticeSlots f n hf
    let z := (∑ l, infraredPhysicalMomenta D.shell.p α p l) + ∑ i, η i
    V.PinnedViaUV D →
    (∑ l, referenceFlavorCharge (α l)) = 0 →
    (∀ l, momentumNorm (D.A (p l)) < 2 * infraredScale D.shell 0) →
    (∀ i, ‖η i‖ ≤ b) →
    InfraredReciprocalMomentum z → z ≠ 0 →
    HasSum (fun y : (Fin f → JetMultiIndex) × RGAnchoredPositionTuple (f+n-1) =>
      let x := y.2.val ∘ s.symm
      let e := fun i => (selectedPatchFourierCoord (x (.inr i)), col i)
      Q.sourcePrepared 0 (List.ofFn e) f (fun l => (α l,y.1 l)) (x ∘ Sum.inl) *
        (jetSymbolPhase α p (x ∘ Sum.inl) * jetWordMultiplier α y.1 p) *
        ∏ i, o4WardSamplingPhase (η i) (rgIntegerDisplacement (x (.inr i)))) 0 := by
  intro D Z Q s z hPin hCharge hBand hη hRec hNe
  have h := packet9RouteBReferenceSeed_hasSum_sampled A b g c V hfin hf he hn col α p η
    hb hbπ hPin hCharge hBand hη hRec
  change HasSum _ (if z = 0 then _ else 0) at h
  rwa [ite_eq_right hNe] at h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
