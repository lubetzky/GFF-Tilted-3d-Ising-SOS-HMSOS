-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceAllOrderRun
public import TiltedIsing.Impl.RG.RouteBReferenceProjectedFourier
import TiltedIsing.Impl.RG.RouteBReferenceProjectedSupport
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialHistory
import all TiltedIsing.Impl.Reference.C3SeedFourierTransport
import Mathlib.Tactic

/-! # Shell-zero Fourier readout of the all-order reference seed -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

private theorem phaseZeroProjection
    (G : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (W : (f m : ℕ) → 2 ≤ f → (Fin m → Bool) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (e : PosWord)
    (f : ℕ) (a : Fin f → JetLeg) (x : Fin f → Pt)
    (hf : 2 ≤ f ∧ Even f ∧ InfraredBalancedLabels (fun i => (a i).1))
    (ha : ∀ i, (a i).2 = JetMultiIndex.zero) :
    let m := (e.1 :: e.2).length
    let edges := (e.1 :: e.2).get
    let s := nativeUVC3LatticeSlots f m hf.1
    let α := packet7C3SeedLabelEquiv G f (fun i => referenceTorus_jetToLabel (a i).1)
    let y : RGAnchoredPositionTuple (f+m-1) :=
      ⟨fun i => Sum.elim x (anchor ∘ edges) (s i) - x ⟨0, by omega⟩, by
        (simp [s, nativeUVC3LatticeSlots_zero]; rfl)⟩
    let weight (χ : Fin m → Bool) :=
      ∏ i, c (edges i).2 (referenceLatticeOrientedFlavor G (if χ i then 0 else 1)) /
        ((infraredScale G.shell 0 : ℂ) *
          Weak51.packet9InitialDensity G g (if χ i then 1 else -1))
    jetAntisymmetrize (routeBReferencePhaseZeroOrderedSource G b g c W e) f a x =
      ((f.factorial : ℂ) * (m.factorial : ℂ) * (packet7C3SeedPhysicalFactor G f : ℂ)) *
      ((f.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin f), (Equiv.Perm.sign π : ℂ) *
        ∑ χ, weight χ * routeBReferenceMixedSample G f m hf.1 b (W f m hf.1 χ (α ∘ π))
          (jetRelativePermute (routeBReferenceFieldPerm hf.1 π) y).val) := by
  classical
  intro m edges s α y weight
  let C : ℂ := (f.factorial : ℂ) * (m.factorial : ℂ) * (packet7C3SeedPhysicalFactor G f : ℂ)
  have hon (π : Equiv.Perm (Fin f)) :
      routeBReferencePhaseZeroOrderedSource G b g c W e f (a ∘ π) (x ∘ π) =
        C * (∑ χ, weight χ *
          routeBReferenceMixedSample G f m hf.1 b (W f m hf.1 χ (α ∘ π))
            (jetRelativePermute (routeBReferenceFieldPerm hf.1 π) y).val) := by
    have hfπ : 2 ≤ f ∧ Even f ∧ InfraredBalancedLabels (fun i => ((a ∘ π) i).1) :=
      ⟨hf.1, hf.2.1, (jetBalanced_comp a π).mpr hf.2.2⟩
    have haπ : ∀ i, ((a ∘ π) i).2 = JetMultiIndex.zero := fun i => ha (π i)
    have hy (i) :
        (jetRelativePermute (routeBReferenceFieldPerm hf.1 π) y).val i =
          Sum.elim (x ∘ π) (anchor ∘ edges) (s i) - x (π ⟨0, by omega⟩) := by
      let p := routeBReferenceFieldPerm (m := m) hf.1 π
      have hs (k : Fin (f+m-1+1)) :
          s (p k) = Equiv.sumCongr π (Equiv.refl (Fin m)) (s k) := by
        change s (s.symm (Equiv.sumCongr π (Equiv.refl (Fin m)) (s k))) = _
        exact s.apply_symm_apply _
      change (Sum.elim x (anchor ∘ edges) (s (p i)) - x ⟨0, by omega⟩) -
        (Sum.elim x (anchor ∘ edges) (s (p 0)) - x ⟨0, by omega⟩) = _
      rw [hs i, hs 0, show s 0 = .inl ⟨0, by omega⟩ from nativeUVC3LatticeSlots_zero f m hf.1]
      cases s i <;> simp
    unfold routeBReferencePhaseZeroOrderedSource
    simp only [dite_eq_left hfπ, ite_eq_left haπ]
    change C * (∑ χ, weight χ * routeBReferenceMixedSample G f m hf.1 b
      (W f m hf.1 χ (packet7C3SeedLabelEquiv G f
        ((fun i => referenceTorus_jetToLabel (a i).1) ∘ π)))
      (fun i => Sum.elim (x ∘ π) (anchor ∘ edges) (s i) - x (π ⟨0, by omega⟩))) = _
    rw [seedLabelEquiv_comp]
    rw [← funext hy]
  simp only [jetAntisymmetrize, hon]
  simp_rw [mul_left_comm _ C, ← Finset.mul_sum]
  change _ = C * _
  ring

private theorem phaseZeroPreparedPinned
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (m f : ℕ) (hm : 1 ≤ m) (r : Fin m → Fin 3)
    (a : Fin f → JetLeg)
    (hf : 2 ≤ f ∧ Even f ∧ InfraredBalancedLabels (fun i => (a i).1))
    (ha : ∀ i, (a i).2 = JetMultiIndex.zero)
    (y : RGAnchoredPositionTuple (f+m-1)) :
    let G := physicalNativeShellChart A
    let α := packet7C3SeedLabelEquiv G f (fun i => referenceTorus_jetToLabel (a i).1)
    let s := nativeUVC3LatticeSlots f m hf.1
    let p := routeBReferenceFieldPerm (m := m) hf.1
    let W π χ := routeBReferenceUVMeasure G g V f m hf.1 χ (α ∘ π) (hfin f m hf.1 χ (α ∘ π))
    let weight (χ : Fin m → Bool) :=
      ∏ i, c (r i) (referenceLatticeOrientedFlavor G (if χ i then 0 else 1)) /
        ((infraredScale G.shell 0 : ℂ) * Weak51.packet9InitialDensity G g (if χ i then 1 else -1))
    let N := (1 + nativeStepRatio G g 0)⁻¹ ^ (f / 2) *
      ((f.factorial : ℂ) * (packet7C3SeedPhysicalFactor G f : ℂ))
    let Z := packet9RouteBReferenceAllOrderTaylorRun A b g c V hfin
    let Q := routeBRestoreInitialOrdinaryQuartic A g { Z with source := -Z.source }
    let x i := y.val (s.symm (.inl i))
    let e (i : Fin m) : CoefficientRgEdge :=
      (selectedPatchFourierCoord (y.val (s.symm (.inr i))), r i)
    Q.toPrimitive.sourcePrepared 0 (List.ofFn e) f a x =
      N * ((f.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin f), (Equiv.Perm.sign π : ℂ) *
        ∑ χ, weight χ * routeBReferenceMixedSample G f m hf.1 b (W π χ)
          (jetRelativePermute (p π) y).val) := by
  classical
  intro G α s p W weight N Z Q x e
  let B := Q.toPrimitive
  have hz : (B.history 0).2 = 0 := rfl
  have hlen : (List.ofFn e).length = m := List.length_ofFn
  have hne : List.ofFn e ≠ [] := by
    intro he
    rw [he, List.length_nil] at hlen
    omega
  obtain ⟨d, ds, he⟩ := List.exists_cons_of_ne_nil hne
  have hmd : (d :: ds).length = m := he ▸ hlen
  have hget (l : List CoefficientRgEdge) (hl : l = List.ofFn e)
      (i : Fin l.length) : l.get i = e (Fin.cast (hl.symm ▸ hlen) i) := by
    subst l
    exact List.get_ofFn e i
  have hg (i : Fin (d :: ds).length) := hget (d :: ds) he.symm i
  have hpin : x ⟨0, by omega⟩ = 0 := by
    have hs : s 0 = .inl ⟨0, by omega⟩ := nativeUVC3LatticeSlots_zero f m hf.1
    simp only [x, ← hs, Equiv.symm_apply_apply]
    exact y.property
  have ha' (i : Fin m) : anchor (e i) = y.val (s.symm (.inr i)) := by
    simp [e, anchor, firstTreePlanarOccurrence, Lozenge.blackVertex, selectedPatchFourierCoord]
  symm
  change _ = B.sourcePrepared 0 (List.ofFn e) f a x
  rw [B.sourcePrepared_zero_eq_endpoint hz, he]
  change _ = ((d :: ds).length.factorial : ℂ)⁻¹ *
    ((1 + nativeStepRatio G g 0)⁻¹ ^ (f / 2) *
      jetAntisymmetrize (routeBReferencePhaseZeroOrderedSource G b g c
        (fun f m hf χ α => routeBReferenceUVMeasure G g V f m hf χ α (hfin f m hf χ α))
        (d, ds)) f a x)
  rw [phaseZeroProjection G b g c _ (d, ds) f a x hf ha]
  simp only [hpin, sub_zero]
  cases hmd
  have hget' : (d :: ds).get = e := funext fun i => by
    simpa only [Fin.cast_refl, id_eq] using hg i
  have hy (i : Fin (f+(d :: ds).length-1+1)) :
      Sum.elim x (anchor ∘ (d :: ds).get) (nativeUVC3LatticeSlots f (d :: ds).length hf.1 i) = y.val i := by
    rw [hget']
    change Sum.elim x (anchor ∘ e) (s i) = y.val i
    have hsi := congrArg y.val (s.symm_apply_apply i)
    cases hi : s i with
    | inl j =>
      rw [hi] at hsi
      exact hsi
    | inr j =>
      rw [hi] at hsi
      exact (ha' j).trans hsi
  have hY : ∀ h0, (⟨fun i => Sum.elim x (anchor ∘ (d :: ds).get)
    (nativeUVC3LatticeSlots f (d :: ds).length hf.1 i), h0⟩ :
      RGAnchoredPositionTuple (f+(d :: ds).length-1)) = y := by
    intro h0
    exact Subtype.ext (funext hy)
  simp only [hY, hg, Fin.cast_refl, id_eq, e, N, weight, W, p, α]
  have hm₀ : ((d :: ds).length.factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

/-- The positive prepared word at shell zero vanishes outside the UV field
support. Antisymmetrization preserves both the label condition and the
absence of derivative slots in the bare sampled endpoint. -/
theorem packet9RouteBReferencePrepared_zero_of_not_UVSupport
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (e : PosWord)
    (f : ℕ) (a : Fin f → JetLeg) (x : Fin f → Pt)
    (h : ¬ ((2 ≤ f ∧ Even f ∧ InfraredBalancedLabels (fun i => (a i).1)) ∧
      ∀ i, (a i).2 = JetMultiIndex.zero)) :
    let Z := packet9RouteBReferenceAllOrderTaylorRun A b g c V hfin
    let Q := routeBRestoreInitialOrdinaryQuartic A g { Z with source := -Z.source }
    Q.toPrimitive.sourcePrepared 0 (e.1 :: e.2) f a x = 0 := by
  classical
  intro Z Q
  have hz : (Q.toPrimitive.history 0).2 = 0 := rfl
  rw [Q.toPrimitive.sourcePrepared_zero_eq_endpoint hz]
  let G := physicalNativeShellChart A
  let W n m hn χ α := routeBReferenceUVMeasure G g V n m hn χ α (hfin n m hn χ α)
  let U := routeBReferencePhaseZeroOrderedSource G b g c W e
  change ((e.1 :: e.2).length.factorial : ℂ)⁻¹ *
    ((1 + nativeStepRatio G g 0)⁻¹ ^ (f / 2) * jetAntisymmetrize U f a x) = 0
  have hPerm (π : Equiv.Perm (Fin f)) : U f (a ∘ π) (x ∘ π) = 0 := by
    by_cases hLabels : 2 ≤ f ∧ Even f ∧ InfraredBalancedLabels (fun i => ((a ∘ π) i).1)
    · have hJets : ¬ ∀ i, ((a ∘ π) i).2 = JetMultiIndex.zero := by
        intro hj
        exact h ⟨⟨hLabels.1, hLabels.2.1, (jetBalanced_comp a π).mp hLabels.2.2⟩,
          fun i => by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hj (π.symm i)⟩
      simp only [U, routeBReferencePhaseZeroOrderedSource, dite_eq_left hLabels, ite_eq_right hJets]
    · simp only [U, routeBReferencePhaseZeroOrderedSource, dite_eq_right hLabels]
  simp only [jetAntisymmetrize, hPerm, mul_zero, Finset.sum_const_zero]

/-- At shell zero the auxiliary run reads the sampled UV measure in
Taylor source units for every positive source order. The exterior
projection permutes field slots and leaves every ordered source slot
fixed. All phases use the phase-zero chart of the actual seed. -/
theorem packet9RouteBReferencePrepared_zero_hasSum
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (m f : ℕ) (hm : 1 ≤ m) (r : Fin m → Fin 3)
    (a : Fin f → JetLeg)
    (hf : 2 ≤ f ∧ Even f ∧ InfraredBalancedLabels (fun i => (a i).1))
    (ha : ∀ i, (a i).2 = JetMultiIndex.zero)
    (hb : 0 < b) (hbπ : 2 * b < Real.pi)
    (q : Fin (f+m-1+1) → ℝ × ℝ) (hsum : ∑ i, q i = 0)
    (hq : ∀ i, ‖q i‖ ≤ routeBReferenceSlotRadius (physicalNativeShellChart A) f m hf.1 b i) :
    let G := physicalNativeShellChart A
    let α := packet7C3SeedLabelEquiv G f (fun i => referenceTorus_jetToLabel (a i).1)
    let s := nativeUVC3LatticeSlots f m hf.1
    let p := routeBReferenceFieldPerm (m := m) hf.1
    let W π χ := routeBReferenceUVMeasure G g V f m hf.1 χ (α ∘ π) (hfin f m hf.1 χ (α ∘ π))
    (∀ (π : Equiv.Perm (Fin f)) χ k, ∀ᵐ x ∂(V f m hf.1 χ (α ∘ π) k).variation, x (.inl ⟨0, by omega⟩) = 0) →
    let weight (χ : Fin m → Bool) :=
      ∏ i, c (r i) (referenceLatticeOrientedFlavor G (if χ i then 0 else 1)) /
        ((infraredScale G.shell 0 : ℂ) * Weak51.packet9InitialDensity G g (if χ i then 1 else -1))
    let N := (1 + nativeStepRatio G g 0)⁻¹ ^ (f / 2) *
      ((f.factorial : ℂ) * (packet7C3SeedPhysicalFactor G f : ℂ))
    let Z := packet9RouteBReferenceAllOrderTaylorRun A b g c V hfin
    let Q := routeBRestoreInitialOrdinaryQuartic A g { Z with source := -Z.source }
    HasSum (fun y : RGAnchoredPositionTuple (f+m-1) =>
      let x i := y.val (s.symm (.inl i))
      let e (i : Fin m) : CoefficientRgEdge := (selectedPatchFourierCoord (y.val (s.symm (.inr i))), r i)
      Q.toPrimitive.sourcePrepared 0
        (List.ofFn e) f a x *
        ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i)))
      (N * ((f.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin f), (Equiv.Perm.sign π : ℂ) *
        ∑ χ, weight χ * ∫ᵛ x, (∏ i, o4WardSamplingPhase
          ((packet7InitialRadius G / 2)⁻¹ • (packet7C3Parameters G).chartInv (q (p π i)))
          (x (s i))) ∂[ContinuousLinearMap.mul ℝ ℂ; W π χ])) := by
  classical
  intro G α s p W hp weight N Z Q
  refine ((routeBReferenceUVSample_mixed_projected_hasSum G g V f m hf.1 α weight
    (fun π χ => hfin f m hf.1 χ (α ∘ π)) hp b hb hbπ q hsum hq).mul_left N).congr_fun ?_
  intro y
  rw [← mul_assoc]
  exact congrArg (· * (∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i))))
    (phaseZeroPreparedPinned A b g c V hfin m f hm r a hf ha y)

/-- In the nonzero reciprocal sector the same shell-zero prepared
coefficient has zero signed Fourier sum. This retains the band test at
every field and source slot of the ordered incoming word. -/
theorem packet9RouteBReferencePrepared_zero_hasSum_zero_of_reciprocal
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (m f : ℕ) (hm : 1 ≤ m) (r : Fin m → Fin 3)
    (a : Fin f → JetLeg)
    (hf : 2 ≤ f ∧ Even f ∧ InfraredBalancedLabels (fun i => (a i).1))
    (ha : ∀ i, (a i).2 = JetMultiIndex.zero)
    (hb : 0 < b) (hbπ : 2 * b < Real.pi)
    (q : Fin (f+m-1+1) → ℝ × ℝ)
    (hrec : InfraredReciprocalMomentum (∑ i, q i)) (hne : (∑ i, q i) ≠ 0)
    (hq : ∀ i, ‖q i‖ ≤ routeBReferenceSlotRadius (physicalNativeShellChart A) f m hf.1 b i) :
    let G := physicalNativeShellChart A
    let α := packet7C3SeedLabelEquiv G f (fun i => referenceTorus_jetToLabel (a i).1)
    let s := nativeUVC3LatticeSlots f m hf.1
    (∀ (π : Equiv.Perm (Fin f)) χ k, ∀ᵐ x ∂(V f m hf.1 χ (α ∘ π) k).variation, x (.inl ⟨0, by omega⟩) = 0) →
    let Z := packet9RouteBReferenceAllOrderTaylorRun A b g c V hfin
    let Q := routeBRestoreInitialOrdinaryQuartic A g { Z with source := -Z.source }
    HasSum (fun y : RGAnchoredPositionTuple (f+m-1) =>
      let x i := y.val (s.symm (.inl i))
      let e (i : Fin m) : CoefficientRgEdge := (selectedPatchFourierCoord (y.val (s.symm (.inr i))), r i)
      Q.toPrimitive.sourcePrepared 0
        (List.ofFn e) f a x *
        ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i)))
      0 := by
  classical
  intro G α s hp Z Q
  let weight (χ : Fin m → Bool) :=
    ∏ i, c (r i) (referenceLatticeOrientedFlavor G (if χ i then 0 else 1)) /
      ((infraredScale G.shell 0 : ℂ) * Weak51.packet9InitialDensity G g (if χ i then 1 else -1))
  let N := (1 + nativeStepRatio G g 0)⁻¹ ^ (f / 2) *
    ((f.factorial : ℂ) * (packet7C3SeedPhysicalFactor G f : ℂ))
  have h := (routeBReferenceUVSample_mixed_projected_hasSum_zero_of_reciprocal
    G g V f m hf.1 α weight (fun π χ => hfin f m hf.1 χ (α ∘ π)) hp b hb hbπ q
    hrec hne hq).mul_left N
  rw [mul_zero] at h
  refine h.congr_fun fun y => ?_
  rw [← mul_assoc]
  exact congrArg (· * (∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i))))
    (phaseZeroPreparedPinned A b g c V hfin m f hm r a hf ha y)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
