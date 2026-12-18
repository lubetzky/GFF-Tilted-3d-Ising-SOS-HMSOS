-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedEndpoint
public import TiltedIsing.Impl.RG.JetKernelRelativeMass

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkGeometry
import Mathlib.Tactic

/-! # Exterior averaging in the joined spatial mass -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

/-- The joined spatial weight is invariant under a permutation of the
occurrences and the resulting change of anchor. -/
theorem wickSpatialLength_sites_relativePermute {n : ℕ} (s : ℝ)
    (π : Equiv.Perm (Fin (n + 1))) (z : RGAnchoredPositionTuple n) :
    wickSpatialLength (wickSpatialSites s (jetRelativePermute π z).val) =
      wickSpatialLength (wickSpatialSites s z.val) := by
  change wickSpatialLength (wickSpatialSites s (fun i => z.val (π i) - z.val (π 0))) = _
  simp only [sub_eq_add_neg, wickSpatialLength_sites_translate]
  congr 1
  ext x
  simp only [wickSpatialSites, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨π i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨π.symm i, by simpa⟩

/-- The anchored ordered mass of a single retained degree, prior to
division by its degree factorial. -/
@[expose] noncomputable def wickJoinedRelativeMass
    (f : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    (κ s : ℝ) (n : ℕ) : ENNReal :=
  ∑' a : Fin (n + 1) → JetLeg, ∑' z : RGAnchoredPositionTuple n,
    ‖f n a z‖ₑ *
      ENNReal.ofReal (s ^ jetWordOrder a * Real.exp (κ * wickSpatialLength (wickSpatialSites s z.val)))

/-- Each permutation contributes exactly the same total ordered mass,
including repeated labels and the full position sum. -/
theorem wickJoinedRelativeMass_permute
    (f : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    (κ s : ℝ) (n : ℕ) (π : Equiv.Perm (Fin (n + 1))) :
    (∑' a : Fin (n + 1) → JetLeg, ∑' z : RGAnchoredPositionTuple n,
      ‖f n (a ∘ π) (jetRelativePermute π z)‖ₑ *
        ENNReal.ofReal (s ^ jetWordOrder a * Real.exp (κ * wickSpatialLength (wickSpatialSites s z.val)))) =
      wickJoinedRelativeMass f κ s n := by
  have hh (a : Fin (n + 1) → JetLeg) :
      (∑' z : RGAnchoredPositionTuple n,
        ‖f n (a ∘ π) (jetRelativePermute π z)‖ₑ *
          ENNReal.ofReal (s ^ jetWordOrder a * Real.exp (κ * wickSpatialLength (wickSpatialSites s z.val)))) =
      ∑' z : RGAnchoredPositionTuple n, ‖f n (a ∘ π) z‖ₑ *
        ENNReal.ofReal (s ^ jetWordOrder (a ∘ π) * Real.exp (κ * wickSpatialLength (wickSpatialSites s z.val))) := by
    calc
      _ = ∑' z : RGAnchoredPositionTuple n,
          ‖f n (a ∘ π) (jetRelativePermute π z)‖ₑ * ENNReal.ofReal
            (s ^ jetWordOrder (a ∘ π) *
              Real.exp (κ * wickSpatialLength (wickSpatialSites s (jetRelativePermute π z).val))) := by
        apply tsum_congr
        intro z
        rw [jetWordOrder_comp, wickSpatialLength_sites_relativePermute]
      _ = _ := (jetRelativePermute π).tsum_eq
        (fun z => ‖f n (a ∘ π) z‖ₑ * ENNReal.ofReal
          (s ^ jetWordOrder (a ∘ π) * Real.exp (κ * wickSpatialLength (wickSpatialSites s z.val))))
  simp_rw [hh]
  exact (jetOccurrencePermute (A := JetLeg) π).tsum_eq
    (fun a => ∑' z : RGAnchoredPositionTuple n, ‖f n a z‖ₑ *
      ENNReal.ofReal (s ^ jetWordOrder a * Real.exp (κ * wickSpatialLength (wickSpatialSites s z.val))))

/-- Exterior projection of restored relative coefficients costs one
in the complete weighted mass. No finiteness premise is needed. -/
theorem wickJoined_ofRelative_mass_le (p : Fin 2 → ℝ × ℝ)
    (f : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    (κ s : ℝ) (n : ℕ) :
    (∑' a : Fin (n + 1) → JetLeg, ∑' z : RGAnchoredPositionTuple n,
      ‖(JetKernel.ofRelative p f).value (n + 1) a z.val‖ₑ *
        ENNReal.ofReal (s ^ jetWordOrder a * Real.exp (κ * wickSpatialLength (wickSpatialSites s z.val)))) ≤
      wickJoinedRelativeMass f κ s n := by
  let c : ENNReal := ((n + 1).factorial : ENNReal)⁻¹
  let F := fun (π : Equiv.Perm (Fin (n + 1)))
      (a : Fin (n + 1) → JetLeg) (z : RGAnchoredPositionTuple n) =>
    ‖f n (a ∘ π) (jetRelativePermute π z)‖ₑ *
      ENNReal.ofReal (s ^ jetWordOrder a * Real.exp (κ * wickSpatialLength (wickSpatialSites s z.val)))
  calc
    _ ≤ ∑' a : Fin (n + 1) → JetLeg, ∑' z : RGAnchoredPositionTuple n,
        c * ∑ π : Equiv.Perm (Fin (n + 1)), F π a z := by
      apply ENNReal.tsum_le_tsum
      intro a
      apply ENNReal.tsum_le_tsum
      intro z
      have hh := mul_le_mul_left (JetKernel.ofRelative_enorm_le p f n a z)
        (ENNReal.ofReal (s ^ jetWordOrder a * Real.exp (κ * wickSpatialLength (wickSpatialSites s z.val))))
      simpa only [F, c, mul_assoc, Finset.sum_mul] using hh
    _ = c * ∑ π : Equiv.Perm (Fin (n + 1)),
        ∑' a : Fin (n + 1) → JetLeg, ∑' z : RGAnchoredPositionTuple n, F π a z := by
      simp_rw [ENNReal.tsum_mul_left]
      congr 1
      calc
        _ = ∑' a : Fin (n + 1) → JetLeg,
            ∑' π : Equiv.Perm (Fin (n + 1)), ∑' z, F π a z := by
          apply tsum_congr
          intro a
          simpa only [tsum_fintype] using
            (ENNReal.tsum_comm (f := fun z π => F π a z))
        _ = _ := by
          simpa only [tsum_fintype] using
            (ENNReal.tsum_comm (f := fun a π => ∑' z, F π a z))
    _ = c * ∑ _π : Equiv.Perm (Fin (n + 1)), wickJoinedRelativeMass f κ s n := by
      congr 1
      apply Finset.sum_congr rfl
      intro π _
      exact wickJoinedRelativeMass_permute f κ s n π
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc]
      rw [ENNReal.inv_mul_cancel (by simp [Nat.factorial_ne_zero]) (by simp), one_mul]

/-- The exterior average has constant one in the joined norm, also
at degrees larger than four. The original degree factorial is retained. -/
theorem wickJoinedNormAt_ofRelative_le (p : Fin 2 → ℝ × ℝ)
    (f : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    (κ b s : ℝ) :
    wickJoinedNormAt (JetKernel.ofRelative p f) κ b s ≤
      ∑' n : ℕ, ENNReal.ofReal (b ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
        (Nat.factorial (n + 2) : ENNReal)⁻¹ * wickJoinedRelativeMass f κ s (n + 1) := by
  apply ENNReal.tsum_le_tsum
  intro n
  apply mul_le_mul_right
  simpa only [mul_comm (ENNReal.ofReal _)] using wickJoined_ofRelative_mass_le p f κ s (n + 1)

end TiltedIsing.Impl.RG.Packet3
