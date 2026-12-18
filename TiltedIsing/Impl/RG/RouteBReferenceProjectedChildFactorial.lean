-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSeedProjection
public import TiltedIsing.Impl.RG.RouteBReferenceVacuumJetLabels
import all TiltedIsing.Impl.RG.RouteBReferenceVacuumJetLabels
import Mathlib.Tactic

/-! # The incoming child factorial in the projected Fourier loop -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open PlaneContract

/-- In the conserved routed loop the normalized projection of an incoming
child cancels its field factorial. Its source factorial and physical
conversion factor remain, with the unprojected receiver colour. -/
theorem routeB_projectedChildFactorial_cancel
    (D : AdaptedInfraredCutoffData) {f m : ℕ} (B : SelectedPlaneWords)
    (col : Fin m → Fin 3) (α : Fin f → Fin 4) (p : Slots f m → Plane)
    (hB : ∀ β : ReceiverLegs f, IsFiniteMeasure (B f m β col).variation) :
    let U (β : ReceiverLegs f) :=
      ∑ π : Equiv.Perm (Fin f), ((π.sign : ℂ) / (f.factorial : ℂ)) •
        (B f m (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2)) col).map
          (fun x => x ∘ Sum.map π.symm id)
    (((f.factorial : ℂ) / (m.factorial : ℂ)) * (packet7C3SeedPhysicalFactor D f : ℂ)) *
      (∑ δ : Fin f → JetMultiIndex,
        let β l := routeBVacuumJetLegEquiv D (α l, δ l)
        receiverLeaf D (U β) (selectedPlaneDirections ∘ β) p) =
      ((packet7C3SeedPhysicalFactor D f : ℂ) / (m.factorial : ℂ)) *
        receiverAction D B col (planeColourOfLabel D ∘ α) p := by
  intro U
  let χ (l : Fin f) := (planeColourOfLabel D (α l)).1
  let τ (l : Fin f) := !(planeColourOfLabel D (α l)).2
  have hLeg (δ : Fin f → JetMultiIndex) (l : Fin f) :
      routeBVacuumJetLegEquiv D (α l, δ l) = ((χ l, τ l), δ l) := by
    change (((planeColourOfLabel D (α l)).1,
      Equiv.swap true false (planeColourOfLabel D (α l)).2), δ l) = _
    cases h : (planeColourOfLabel D (α l)).2 <;> simp [χ, τ, h]
  simp_rw [hLeg]
  rw [packet9RouteBReference_projectedSeedLeaf_eq_receiverAction D B col χ τ p hB]
  have hColour : (fun l => (χ l, !τ l)) = planeColourOfLabel D ∘ α := by
    funext l
    simp [χ, τ, Function.comp_apply]
  rw [hColour]
  have hFac : (f.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero f)
  rw [div_eq_mul_inv, div_eq_mul_inv]
  calc
    _ = ((f.factorial : ℂ) * (f.factorial : ℂ)⁻¹) *
        ((packet7C3SeedPhysicalFactor D f : ℂ) * (m.factorial : ℂ)⁻¹ *
          receiverAction D B col (planeColourOfLabel D ∘ α) p) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hFac, one_mul]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
