-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePhaseZeroFourier
import TiltedIsing.Impl.RG.RouteBReferenceProjectedSupport
import TiltedIsing.Impl.RG.RouteBReferenceRawProjection
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialHistory
import Mathlib.Tactic

/-! # Nonzero reciprocal sectors of the source input -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- For the actual phase-zero prepared words in both source orders,
the tested row vanishes at nonzero reciprocal total momentum. -/
theorem packet8RouteBReferencePhaseZeroTaylorRun_prepared_hasSum_zero_of_reciprocal
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (m f : ℕ) (hm : 1 ≤ m) (hm₂ : m ≤ 2) (r : Fin m → Fin 3)
    (a : Fin f → JetLeg)
    (hf : 2 ≤ f ∧ Even f ∧ InfraredBalancedLabels (fun i => (a i).1))
    (ha : ∀ i, (a i).2 = JetMultiIndex.zero)
    (hb : 0 < b) (hbπ : 2 * b < Real.pi)
    (q : Fin (f+m-1+1) → ℝ × ℝ) (hrec : InfraredReciprocalMomentum (∑ i, q i)) (hne : (∑ i, q i) ≠ 0)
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
    HasSum (fun y : RGAnchoredPositionTuple (f+m-1) =>
      let x i := y.val (s.symm (.inl i))
      let e (i : Fin m) : CoefficientRgEdge := (selectedPatchFourierCoord (y.val (s.symm (.inr i))), r i)
      (packet8RouteBReferencePhaseZeroTaylorRun A b g c V hfin).toPrimitive.sourcePrepared 0
        (List.ofFn e) f a x *
        ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i)))
      0 := by
  classical
  intro G α s p W hp weight N
  have h := (routeBReferenceUVSample_mixed_projected_hasSum_zero_of_reciprocal
    G g V f m hf.1 α weight (fun π χ => hfin f m hf.1 χ (α ∘ π)) hp
    b hb hbπ q hrec hne hq).mul_left N
  rw [mul_zero] at h
  refine h.congr_fun ?_
  intro y
  let x i := y.val (s.symm (.inl i))
  let e (i : Fin m) : CoefficientRgEdge := (selectedPatchFourierCoord (y.val (s.symm (.inr i))), r i)
  let B := (packet8RouteBReferencePhaseZeroTaylorRun A b g c V hfin).toPrimitive
  have hz : (B.history 0).2 = 0 := rfl
  have hlen : (List.ofFn e).length = m := List.length_ofFn
  have hne : List.ofFn e ≠ [] := by
    intro he
    rw [he] at hlen
    simp at hlen
    omega
  obtain ⟨d, ds, he⟩ := List.exists_cons_of_ne_nil hne
  have hds : ds.length ≤ 1 := by
    rw [he, List.length_cons] at hlen
    omega
  have hmd : (d :: ds).length = m := he ▸ hlen
  have hget : ∀ (l : List CoefficientRgEdge) (hl : l = List.ofFn e)
      (i : Fin l.length), l.get i = e (Fin.cast (hl.symm ▸ hlen) i) := by
    intro l hl i
    subst l
    exact List.get_ofFn e i
  have hg (i : Fin (d :: ds).length) := hget (d :: ds) he.symm i
  have hpin : x ⟨0, by omega⟩ = 0 := by
    have hs : s 0 = .inl ⟨0, by omega⟩ := nativeUVC3LatticeSlots_zero f m hf.1
    simp only [x, ← hs, Equiv.symm_apply_apply]
    exact y.property
  have ha' (i : Fin m) : anchor (e i) = y.val (s.symm (.inr i)) := by
    simp [e, anchor, firstTreePlanarOccurrence, Lozenge.blackVertex, selectedPatchFourierCoord]
  change B.sourcePrepared 0 (List.ofFn e) f a x * _ = _
  rw [B.sourcePrepared_zero_eq_endpoint hz, he]
  let phase := ∏ i, renormalizedLatticeCharacter
    (referencePlanar_legMomentum G.shell.p (a i).1) (x i)
  have hphase : phase ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => Complex.exp_ne_zero _)
  have hrow := routeBReferenceMixedSource_eq_projectedRow G b g c
    (fun f m hf χ α => routeBReferenceUVMeasure G g V f m hf χ α (hfin f m hf χ α))
    (d, ds) hds f a x hf ha
  dsimp only at hrow
  rw [routeBReferenceMixedSource_eq_phaseZero_mul] at hrow
  have hdemod := mul_right_cancel₀ hphase hrow
  change (((d :: ds).length.factorial : ℂ)⁻¹ *
    ((1 + nativeStepRatio G g 0)⁻¹ ^ (f / 2) *
      routeBReferencePhaseZeroSource G b g c
        (fun f m hf χ α => routeBReferenceUVMeasure G g V f m hf χ α (hfin f m hf χ α))
        (d, ds) f a x)) * _ = _
  rw [hdemod]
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
  simp only [hY, hg, Fin.cast_refl, id_eq, e, N, weight, α]
  have hm₀ : ((d :: ds).length.factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

end TiltedIsing.Impl.RG.Packet3
