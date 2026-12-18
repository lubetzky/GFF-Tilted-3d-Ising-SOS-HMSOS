-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceMixedRun
public import TiltedIsing.Impl.RG.RouteBReferenceProjectedFourier
import all TiltedIsing.Impl.Reference.C3SeedFourierTransport
import Mathlib.Tactic

/-! # The mixed projected Fourier row in the prescribed raw endpoint -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference

/-- The actual projected source endpoint is the joint pinned signed
average, with the original Fermi character and Taylor factors restored. -/
theorem routeBReferenceMixedSource_eq_projectedRow
    (G : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (W : (f m : ℕ) → 2 ≤ f → (Fin m → Bool) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (e : PosWord) (he : e.2.length ≤ 1)
    (f : ℕ) (a : Fin f → JetLeg) (x : Fin f → Pt)
    (hf : 2 ≤ f ∧ Even f ∧ InfraredBalancedLabels (fun i => (a i).1))
    (ha : ∀ i, (a i).2 = JetMultiIndex.zero) :
    let m := (e.1 :: e.2).length
    let edges := (e.1 :: e.2).get
    let s := nativeUVC3LatticeSlots f m hf.1
    let α := packet7C3SeedLabelEquiv G f (fun i => referenceTorus_jetToLabel (a i).1)
    let y : RGAnchoredPositionTuple (f+m-1) :=
      ⟨fun i => Sum.elim x (anchor ∘ edges) (s i) - x ⟨0, by omega⟩, by
        simp [s, nativeUVC3LatticeSlots_zero] <;> rfl⟩
    let weight (χ : Fin m → Bool) :=
      ∏ i, c (edges i).2 (referenceLatticeOrientedFlavor G (if χ i then 0 else 1)) /
        ((infraredScale G.shell 0 : ℂ) *
          Weak51.packet9InitialDensity G g (if χ i then 1 else -1))
    routeBReferenceMixedSource G b g c W e f a x =
      ((f.factorial : ℂ) * (m.factorial : ℂ) * (packet7C3SeedPhysicalFactor G f : ℂ)) *
      ((f.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin f), (Equiv.Perm.sign π : ℂ) *
        ∑ χ, weight χ * routeBReferenceMixedSample G f m hf.1 b (W f m hf.1 χ (α ∘ π))
          (jetRelativePermute (routeBReferenceFieldPerm hf.1 π) y).val) *
      ∏ i, renormalizedLatticeCharacter (referencePlanar_legMomentum G.shell.p (a i).1) (x i) := by
  classical
  intro m edges s α y weight
  let C : ℂ := (f.factorial : ℂ) * (m.factorial : ℂ) * (packet7C3SeedPhysicalFactor G f : ℂ)
  let phase (i : Fin f) :=
    renormalizedLatticeCharacter (referencePlanar_legMomentum G.shell.p (a i).1) (x i)
  have hon (π : Equiv.Perm (Fin f)) :
      routeBReferenceMixedOrderedSource G b g c W e f (a ∘ π) (x ∘ π) =
        C * (∑ χ, weight χ *
          routeBReferenceMixedSample G f m hf.1 b (W f m hf.1 χ (α ∘ π))
            (jetRelativePermute (routeBReferenceFieldPerm hf.1 π) y).val) *
        ∏ i, phase i := by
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
      cases s i <;> simp <;> abel
    unfold routeBReferenceMixedOrderedSource
    simp only [dite_eq_left hfπ, ite_eq_left haπ]
    change C * (∑ χ, weight χ * routeBReferenceMixedSample G f m hf.1 b
      (W f m hf.1 χ (packet7C3SeedLabelEquiv G f
        ((fun i => referenceTorus_jetToLabel (a i).1) ∘ π)))
      (fun i => Sum.elim (x ∘ π) (anchor ∘ edges) (s i) - x (π ⟨0, by omega⟩))) *
      (∏ i, phase (π i)) = _
    rw [seedLabelEquiv_comp, Equiv.prod_comp π phase]
    rw [← funext hy]
  simp only [routeBReferenceMixedSource, routeBSourceEndpoint, ite_eq_left he,
    one_pow, one_mul, jetAntisymmetrize, hon]
  simp_rw [show ∀ a u : ℂ, a * (C * u * (∏ i, phase i)) =
    C * (a * u) * (∏ i, phase i) by intros; ring]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  change _ = C * _ * (∏ i, phase i)
  ring

end TiltedIsing.Impl.RG.Packet3
