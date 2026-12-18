-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningSlice
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkWordMajorants
import Mathlib.Tactic

/-! # Absolute native Wick Taylor mass at a retained word -/

public section

namespace TiltedIsing.Impl.RG

open Packet3 Weak51
open scoped NNReal

variable {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}

/-- The ordinary Wick budget covers order zero. Slicing the fixed-mark
mass at the same retained word controls all positive source orders on
the supplied disc. -/
theorem Packet8NativeTrajectoryAt.runningSource_wickCoordinateMass_of_datumMass
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) {κ ρ : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hζ : T.prescription.normalization j ≠ 0)
    {E : Finset CoefficientRgEdge} (R : NNReal)
    {r : ℕ} (c : JetKernelOneStepColorDatum (r + 1))
    (α : Fin c.external → JetLeg) (x : Fin c.external → ℤ × ℤ) :
    let s := infraredScale T.native.shell j
    let G := sourceRGPairing T.native T.shells j
    let input := T.runningSourceInput j E
    let f (u : SourceRGOutgoingWickIndex c) (t : CoefficientRgFiniteSource E) :=
      sourceRGOutgoingWickTerm G c (fun _ => input t) α x u
    SourceRGOrdinaryWickWordBudget G input ρ s (T.prescription.normalization j) R →
    (∀ {m : ℕ} (_hm : m ≠ 0) (e : Fin m → E)
      (h : JetKernelOneStepWickHistories c.family.blackVertex c.family.whiteVertex)
      (π : Equiv.Perm (Fin c.external)),
      Summable fun u : (Fin (c.pairs + c.pairs) → JetLeg × (ℤ × ℤ)) ×
          (Fin c.external → JetLeg × (ℤ × ℤ)) =>
        let a := fun k => (u.2 k).1
        let y := fun k => (u.2 k).2
        s ^ jetWordOrder a * sourceRGFixedMarkOutgoingWeight κ s y (Subtype.val ∘ e) *
          ‖coefficientRgSourceTaylorReadout
            (fun t => sourceRGOutgoingWickTerm G c (fun _ => input t) a y (π, u.1, h)) e‖) →
    (Summable fun m : ℕ =>
      (∑ e : Fin (m + 1) → E, T.runningSourceWickDatumMass j κ ρ c e) * (R : ℝ) ^ (m + 1)) →
    Summable fun u : SourceRGOutgoingWickIndex c × ℕ =>
      (∑ e : Fin u.2 → E, ‖coefficientRgSourceTaylorReadout (f u.1) e‖) * (R : ℝ) ^ u.2 := by
  classical
  intro s G input f hOrd hRows hMass
  have hs : 0 < s := div_pos T.native.shell.dStar.property (by positivity)
  have hSlice (m : ℕ) (hm : m ≠ 0) :=
    T.runningSourceWickDatumMass_slice j hκ hρ.le (NNReal.coe_nonneg R)
      (m := m) c α x (fun e h π => hRows hm e h π)
  let H := JetKernelOneStepWickHistories c.family.blackVertex c.family.whiteVertex
  let W := Equiv.Perm (Fin c.external)
  let Z := Fin (c.pairs + c.pairs) → JetLeg × (ℤ × ℤ)
  let reorder : (H × W × Z) ≃ SourceRGOutgoingWickIndex c :=
    { toFun := fun t => (t.2.1, t.2.2, t.1)
      invFun := fun u => (u.2.2, u.1, u.2.1)
      left_inv := by rintro ⟨h, π, z⟩; rfl
      right_inv := by rintro ⟨π, z, h⟩; rfl }
  let b {m : ℕ} (e : Fin m → E) (u : SourceRGOutgoingWickIndex c) :=
    ‖coefficientRgSourceTaylorReadout (f u) e‖
  have hPos {m : ℕ} (hm : m ≠ 0) (e : Fin m → E) : Summable (b e ∘ reorder) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun h => (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
        ⟨fun π => (hSlice m hm).1 e h π, Summable.of_finite⟩, Summable.of_finite⟩
  let B (m : ℕ) (u : SourceRGOutgoingWickIndex c) := (∑ e : Fin m → E, b e u) * (R : ℝ) ^ m
  have hZero (e : Fin 0 → E) : Summable (b e) := by
    simpa only [b, f, coefficientRgSourceTaylorReadout_zero_order] using hOrd.1 c α x
  have hB (m : ℕ) : Summable (B m) := by
    apply Summable.mul_right
    apply summable_sum
    intro e _
    by_cases hm : m = 0
    · subst m
      exact hZero e
    · exact reorder.summable_iff.mp (hPos hm e)
  let A := ρ ^ c.external * (s / 2) ^ ((c.external : ℝ) / 2 - 2) *
    ‖(T.prescription.normalization j)⁻¹ ^ (c.external / 2)‖ *
    ‖((r + 1).factorial : ℂ)⁻¹‖ * (s ^ jetWordOrder α / (c.external.factorial : ℝ))
  have hFac : ((r + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hA : 0 < A := by
    have hN := norm_pos_iff.mpr (pow_ne_zero (c.external / 2) (inv_ne_zero hζ))
    have hF := norm_pos_iff.mpr (inv_ne_zero hFac)
    dsimp only [A]
    positivity
  have hEq (m : ℕ) (hm : m ≠ 0) :
      sourceRGOutgoingWickBasisMass G c input α x ρ s (T.prescription.normalization j) R m =
        A * ∑' u, B m u := by
    have hOrder (e : Fin m → E) :
        (∑ h : H, ∑ π : W, ∑' z : Z, b e (π, z, h)) = ∑' u, b e u := by
      rw [← reorder.tsum_eq (b e)]
      have h := hPos hm e
      change _ = ∑' u, (b e ∘ reorder) u
      rw [h.tsum_prod, tsum_fintype]
      apply Finset.sum_congr rfl
      intro a _
      rw [(h.prod_factor a).tsum_prod, tsum_fintype]
      rfl
    have hSum := Summable.tsum_finsetSum (s := Finset.univ)
      (fun (e : Fin m → E) _ => reorder.summable_iff.mp (hPos hm e))
    change A * ((∑ e : Fin m → E, ∑ h : H, ∑ π : W, ∑' z : Z, b e (π, z, h)) *
      (R : ℝ) ^ m) = _
    simp only [hOrder, B, tsum_mul_right, hSum]
  have hTotal : Summable (fun m => ∑' u, B m u) := by
    apply (summable_nat_add_iff 1).mp
    refine (hMass.mul_left (A⁻¹ * (2 / s))).of_nonneg_of_le (fun _ => tsum_nonneg fun _ => by
      dsimp only [B, b]
      positivity) fun m => ?_
    have h := (hSlice (m+1) (Nat.succ_ne_zero _)).2
    change sourceRGOutgoingWickBasisMass G c input α x ρ s (T.prescription.normalization j) R (m+1) ≤ _ at h
    rw [hEq _ (Nat.succ_ne_zero _)] at h
    simpa only [← mul_assoc, inv_mul_cancel₀ hA.ne', one_mul] using
      (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hA.le))
  exact ((summable_prod_of_nonneg (fun u : ℕ × SourceRGOutgoingWickIndex c =>
    show 0 ≤ B u.1 u.2 from by dsimp only [B, b]; positivity)).mpr ⟨hB, hTotal⟩).prod_symm

end TiltedIsing.Impl.RG
