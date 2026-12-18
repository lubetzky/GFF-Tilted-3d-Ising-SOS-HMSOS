-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceMarkedTrackSymbol

/-! # Signed contacts of the joined restored native track -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem nativeMarkedContact_zero_of_degree_ne_two
    (D : AdaptedInfraredCutoffData) (pc : ∀ m, NativePositionLocalLabel m → ℂ)
    (N : ℕ) (hN : N ≠ 2) (l : NativePositionLocalLabel 1) (β : Fin N → Fin 4)
    (p : Fin N → ℝ × ℝ) :
    planeLabelTerm D (nativePositionLocalWordLabels.degree 1)
      (nativePositionLocalWordLabels.colors 1) (nativePositionLocalWordLabels.directions 1)
      (markedPush (nativePositionLocalWordLabels.degree 1)
        (nativePositionContactAtoms nativePositionLocalWordLabels pc 1)) N l β p = 0 := by
  exact dite_eq_right (Ne.symm hN)

/-- The two restored native atoms add back the canonical local
quadratic symbol on every conserving neutral test. Their weights
multiply the calibrated densities of their respective columns. -/
theorem routeB_restoredTrackContacts_weighted_eq_of_diagonal
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (a : ℤˣ → ℂ) (K : JetKernel D.shell.p)
    (n : ℕ) (β : Fin (n+2) → Fin 4) (p : Fin (n+2) → ℝ × ℝ)
    (hβ : n = 0 → ∑ l, referenceFlavorCharge (β l) = 0) :
    let q (w : ℤˣ) := a w * (nativeDivisor D g j * packet7C3ComplexDensity D g j w)
    let c := (packet7C3SeedPhysicalFactor D (n+2) : ℂ)
    let L := nativePositionLocalWordLabels
    let pc (w : ℤˣ) (m : Fin 2) (l : NativePositionLocalLabel m) :=
      (packet7C3ComplexOutgoingDensity D g 0 w)⁻¹ * nativePositionPrescribedContacts D g w j m l
    let contact (w : ℤˣ) := ∑ l : NativePositionLocalLabel 1, c *
      planeLabelTerm D (L.degree 1) (L.colors 1) (L.directions 1)
        (markedPush (L.degree 1) (nativePositionContactAtoms L (pc w) 1)) (n+2) l β p
    (∀ w, K.symbol 1 (fun l : Fin 2 => packet7C3SeedJetLabel D w (decide (l = 1))) 0 = q w) →
    a (-1) * contact (-1) + a 1 * contact 1 =
      if n = 0 then K.symbol (n+1) β 0 else 0 := by
  classical
  intro q c L pc contact hQ
  cases n with
  | zero =>
    let pc' (m : Fin 2) (l : NativePositionLocalLabel m) :=
      a (-1) * pc (-1) m l + a 1 * pc 1 m l
    have hpc (l : NativePositionLocalLabel 1) :
        (packet7C3SeedPhysicalFactor D 2 : ℂ) * pc' 1 l =
          (if l = nativePositionLocalPairColors true then q 1 else 0) +
          (if l = nativePositionLocalPairColors false then q (-1) else 0) := by
      change (packet7C3SeedPhysicalFactor D 2 : ℂ) *
        (a (-1) * ((packet7C3ComplexOutgoingDensity D g 0 (-1))⁻¹ *
          nativePositionPrescribedMarkedContacts D g (-1) j l) +
        a 1 * ((packet7C3ComplexOutgoingDensity D g 0 1)⁻¹ *
          nativePositionPrescribedMarkedContacts D g 1 j l)) = _
      have h := routeB_prescribedMarkedContacts_calibrated D g j
        (fun w => a w * (packet7C3ComplexOutgoingDensity D g 0 w)⁻¹) l
      dsimp only [q] at h ⊢
      rw [show a (-1) * ((packet7C3ComplexOutgoingDensity D g 0 (-1))⁻¹ *
          nativePositionPrescribedMarkedContacts D g (-1) j l) +
        a 1 * ((packet7C3ComplexOutgoingDensity D g 0 1)⁻¹ *
          nativePositionPrescribedMarkedContacts D g 1 j l) =
        a 1 * (packet7C3ComplexOutgoingDensity D g 0 1)⁻¹ *
          nativePositionPrescribedMarkedContacts D g 1 j l +
        a (-1) * (packet7C3ComplexOutgoingDensity D g 0 (-1))⁻¹ *
          nativePositionPrescribedMarkedContacts D g (-1) j l by ring, h]
      split_ifs <;> simp only [packet7C3ComplexDensity] <;> ring
    have hw (w : ℤˣ) : contact w = c *
        (pc w 1 (fun i => planeColourOfLabel D (β i)) -
          pc w 1 (fun i => planeColourOfLabel D (β (Equiv.swap 0 1 i)))) := by
      unfold contact
      rw [← Finset.mul_sum, routeB_planeMarkedContact_sum_two]
    rw [if_pos rfl, hw, hw,
      ← routeB_planeMarkedContact_sum_two_of_nativeUnits D K q pc' hpc hQ β (hβ rfl) p,
      routeB_planeMarkedContact_sum_two]
    unfold pc'
    ring
  | succ n =>
    have hz (w : ℤˣ) : contact w = 0 := by
      apply Finset.sum_eq_zero
      intro l _
      rw [nativeMarkedContact_zero_of_degree_ne_two D (pc w) _ (by omega), mul_zero]
    rw [hz, hz, mul_zero, mul_zero, zero_add, if_neg (Nat.succ_ne_zero _)]

end TiltedIsing.Impl.Reference.Packet7R1
