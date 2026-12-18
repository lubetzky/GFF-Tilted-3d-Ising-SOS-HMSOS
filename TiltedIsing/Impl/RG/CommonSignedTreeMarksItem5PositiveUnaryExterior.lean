-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveShellMass

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedExterior

/-! # Exterior averaging for the positive-source occurrence mass -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem item5_sourceExterior_sites {n m : ℕ} (s : ℝ) (x : Fin n → Pt) (e : Fin m → Pt)
    (π : Equiv.Perm (Fin n)) :
    wickSpatialSites s (Fin.append (x ∘ π) e) = wickSpatialSites s (Fin.append x e) := by
  classical
  ext u
  simp only [wickSpatialSites, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩
    refine Fin.addCases (fun l => ?_) (fun l => ?_) k
    · exact ⟨Fin.castAdd m (π l), by simp⟩
    · exact ⟨Fin.natAdd n l, by simp⟩
  · rintro ⟨k, rfl⟩
    refine Fin.addCases (fun l => ?_) (fun l => ?_) k
    · exact ⟨Fin.castAdd m (π.symm l), by simp⟩
    · exact ⟨Fin.natAdd n l, by simp⟩

private theorem item5_enorm_sourceExterior {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ‖(n.factorial : ℂ)⁻¹ * (Equiv.Perm.sign π : ℂ)‖ₑ = (n.factorial : ENNReal)⁻¹ := by
  have hs : ‖(Equiv.Perm.sign π : ℂ)‖ₑ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  rw [enorm_mul, hs, mul_one, enorm_inv (by exact_mod_cast Nat.factorial_ne_zero n)]
  simp [enorm]

/-- After taking the absolute value at each complete sourced Wick row,
the normalized exterior average has the same total weighted mass as
the unpermuted rows at the same ordered source pin. -/
theorem item5_sourceAddressMassAtPin_exterior_eq (D : KernelChart) (A : Item5RemainderSlot → ENNReal)
    (κ b s t : ℝ) (m : ℕ) (y : Pt) :
    item5SourceAddressMassAtPin (fun r => ∑ π : Equiv.Perm (Fin r.degree),
      ‖(r.exteriorProbe D π).weight‖ₑ * A (r.exteriorProbe D π).slot) κ b s t m y =
      item5SourceAddressMassAtPin A κ b s t m y := by
  unfold item5SourceAddressMassAtPin
  apply tsum_congr
  intro n
  apply tsum_congr
  intro e
  let Q := List.ofFn e.val
  let V (l : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Pt) :=
    ENNReal.ofReal (b ^ (n + 2) / (n + 2).factorial *
      t ^ (-engineeringDimension (n + 2) (m + 1)) * t ^ jetWordOrder l *
      Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e.val)))))
  let C := ((n + 2).factorial : ENNReal)⁻¹
  have he (l : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Pt) (π : Equiv.Perm (Fin (n + 2))) :
      ‖((Item5RemainderSlot.mk (List.ofFn e.val) (n + 2) l x).exteriorProbe D π).weight‖ₑ *
        A ((Item5RemainderSlot.mk (List.ofFn e.val) (n + 2) l x).exteriorProbe D π).slot =
        C * A ⟨Q, n + 2, l ∘ π, x ∘ π⟩ := by
    rw [List.ofFn_succ]
    change ‖((n + 2).factorial : ℂ)⁻¹ * (Equiv.Perm.sign π : ℂ)‖ₑ * _ = _
    rw [item5_enorm_sourceExterior]
    simp only [C, Q, List.ofFn_succ, Item5RemainderSlot.exteriorProbe]
  simp_rw [he]
  let E (π : Equiv.Perm (Fin (n + 2))) :=
    (jetOccurrencePermute (A := JetLeg) π).prodCongr (jetOccurrencePermute (A := Pt) π)
  let U := (Fin (n + 2) → JetLeg) × (Fin (n + 2) → Pt)
  let W (u : U) := V u.1 u.2
  let K (u : U) := A ⟨Q, n + 2, u.1, u.2⟩
  have hW (π : Equiv.Perm (Fin (n + 2))) (u : U) : W (E π u) = W u := by
    change V (u.1 ∘ π) (u.2 ∘ π) = V u.1 u.2
    simp only [V, jetWordOrder_comp, item5_sourceExterior_sites]
  change (∑' l : Fin (n + 2) → JetLeg, ∑' x : Fin (n + 2) → Pt,
    W (l, x) * ∑ π : Equiv.Perm (Fin (n + 2)), C * K (E π (l, x))) =
      ∑' l : Fin (n + 2) → JetLeg, ∑' x : Fin (n + 2) → Pt, W (l, x) * K (l, x)
  rw [← ENNReal.tsum_prod' (f := fun u : U =>
      W u * ∑ π : Equiv.Perm (Fin (n + 2)), C * K (E π u)),
    ← ENNReal.tsum_prod' (f := fun u : U => W u * K u)]
  simp_rw [Finset.mul_sum]
  have hswap :
      (∑' u : U, ∑ π : Equiv.Perm (Fin (n + 2)), W u * (C * K (E π u))) =
        ∑ π : Equiv.Perm (Fin (n + 2)), ∑' u : U, W u * (C * K (E π u)) := by
    simpa only [tsum_fintype] using
      (ENNReal.tsum_comm (f := fun u π => W u * (C * K (E π u))))
  rw [hswap]
  have hsum (π : Equiv.Perm (Fin (n + 2))) :
      (∑' u : U, W u * (C * K (E π u))) = C * ∑' u : U, W u * K u := by
    calc
      _ = ∑' u : U, C * (W (E π u) * K (E π u)) := by
        apply tsum_congr
        intro u
        rw [hW]
        ac_rfl
      _ = _ := by
        rw [ENNReal.tsum_mul_left]
        exact congrArg (C * ·) ((E π).tsum_eq (fun u => W u * K u))
  simp_rw [hsum]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  change ((n + 2).factorial : ENNReal) * ((n + 2).factorial : ENNReal)⁻¹ * _ = _
  rw [ENNReal.mul_inv_cancel (by simp [Nat.factorial_ne_zero]) (by simp), one_mul]

end TiltedIsing.Impl.RG.Packet3
