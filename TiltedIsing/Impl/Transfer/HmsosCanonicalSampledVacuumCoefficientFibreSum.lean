-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumCoefficientCombinatorics

/-! # Finite quotient reindexing of the three signed vacuum sums -/

public section

namespace TiltedIsing.Impl.Transfer

open scoped Classical

/-- Sum a fixed-allocation split over the complete quotient words.
The long fibre retains its source-image index; the other two fibres
contain one absolute position word. All three sums are absolute on
each fibre, which suffices because the quotient table is finite. -/
theorem hmsosSampledShell_vacuumSum_eq_planar_principal_long
    {Z Y I A : Type*} [Fintype Y] [Fintype I] [Fintype A]
    (project : Z → Y) (Image : A → Type*) (mult : A → ℂ)
    (measured : Y → A → I → ℂ) (planar principal : A → I → Z → ℂ)
    (long : (a : A) → I → Z × Image a → ℂ)
    (h : ∀ y a i,
      let X := {z // project z = y}
      Summable (fun z : X => ‖planar a i z.val‖) ∧
      Summable (fun z : X => ‖principal a i z.val‖) ∧
      Summable (fun z : X × Image a => ‖long a i (z.1.val, z.2)‖) ∧
      measured y a i - (∑' z : X, planar a i z.val) =
        (∑' z : X, principal a i z.val) + ∑' p : X × Image a, long a i (p.1.val, p.2)) :
    (∑ y, ∑ a, mult a * ∑ i, measured y a i) =
      (∑' z, ∑ a, mult a * ∑ i, planar a i z) +
      (∑ i, ∑ a, mult a * ∑' z, principal a i z) +
      ∑ i, ∑ a, mult a * ∑' z, long a i z := by
  let X (y : Y) := {z // project z = y}
  let P (y : Y) (a : A) (i : I) := ∑' z : X y, planar a i z.val
  let R (y : Y) (a : A) (i : I) := ∑' z : X y, principal a i z.val
  let L (y : Y) (a : A) (i : I) := ∑' z : X y × Image a, long a i (z.1.val, z.2)
  have hP (a : A) (i : I) :=
    hmsosSampledShell_vacuumTsum_eq_sum_fibres project (planar a i) (fun y => (h y a i).1)
  have hR (a : A) (i : I) :=
    hmsosSampledShell_vacuumTsum_eq_sum_fibres project (principal a i) (fun y => (h y a i).2.1)
  have hL (a : A) (i : I) :
      (∑' x, long a i x) = ∑ y, L y a i := by
    let e (y : Y) : {x : Z × Image a // project x.1 = y} ≃ X y × Image a :=
      { toFun := fun x => (⟨x.val.1, x.property⟩, x.val.2)
        invFun := fun x => ⟨(x.1.val, x.2), x.1.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hF (y : Y) : Summable (fun x : {x : Z × Image a // project x.1 = y} =>
      ‖long a i x.val‖) := (e y).summable_iff.mpr (h y a i).2.2.1
    refine (hmsosSampledShell_vacuumTsum_eq_sum_fibres
      (fun x : Z × Image a => project x.1) (long a i) hF).2.trans ?_
    exact Finset.sum_congr rfl (fun y _ =>
      (e y).tsum_eq (fun v => long a i (v.1.val, v.2)))
  have hSplit (y : Y) (a : A) (i : I) :
      measured y a i = P y a i + R y a i + L y a i := by
    have hh : measured y a i - P y a i = R y a i + L y a i := (h y a i).2.2.2
    rw [eq_add_of_sub_eq hh, add_comm (R y a i + L y a i), ← add_assoc]
  let total (f : Y → A → I → ℂ) := ∑ y, ∑ a, mult a * ∑ i, f y a i
  have hOrder (f : Y → A → I → ℂ) :
      total f = ∑ i, ∑ a, mult a * ∑ y, f y a i := by
    unfold total
    calc
      _ = ∑ a, ∑ y, mult a * ∑ i, f y a i := Finset.sum_comm
      _ = ∑ a, mult a * ∑ i, ∑ y, f y a i := by
        exact Finset.sum_congr rfl (fun a _ => by simp only [Finset.mul_sum]; exact Finset.sum_comm)
      _ = _ := by simp only [Finset.mul_sum]; exact Finset.sum_comm
  have hPlanar : total P = ∑' z, ∑ a, mult a * ∑ i, planar a i z := by
    rw [Summable.tsum_finsetSum (fun a _ =>
      (summable_sum fun i _ => (hP a i).1.of_norm).mul_left (mult a))]
    unfold total
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [tsum_mul_left, Summable.tsum_finsetSum (fun i _ => (hP a i).1.of_norm)]
    calc
      _ = ∑ i, ∑ y, mult a * P y a i := by
        simp only [Finset.mul_sum]
        exact Finset.sum_comm
      _ = _ := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.mul_sum, (hP a i).2]
  have hPrincipal : total R = ∑ i, ∑ a, mult a * ∑' z, principal a i z := by
    rw [hOrder]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun a _ =>
      congrArg (mult a * ·) (hR a i).2.symm))
  have hLong : total L = ∑ i, ∑ a, mult a * ∑' z, long a i z := by
    rw [hOrder]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun a _ =>
      congrArg (mult a * ·) (hL a i).symm))
  calc
    _ = total P + total R + total L := by
      simp only [total, hSplit, Finset.sum_add_distrib, mul_add]
    _ = _ := by rw [hPlanar, hPrincipal, hLong]

end TiltedIsing.Impl.Transfer

end
