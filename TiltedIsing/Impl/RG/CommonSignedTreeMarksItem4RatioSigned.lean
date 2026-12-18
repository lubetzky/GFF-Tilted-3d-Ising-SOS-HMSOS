-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4DifferentialSeries
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksGroupedShellDifferential

import TiltedIsing.Impl.RG.JetKernelTreeFullChartSeries
import Mathlib.Tactic

/-! # The signed sum of the current ratio births -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric

/-- The field-divisor part of the grouped shell derivative is the signed
sum over the literal ratio births. It keeps the same ordinary addresses
and needs only the normal reserve at the base point. -/
theorem Item4Pencil.item4_ratioBirth_hasSum_of_normalReserve
    {D : KernelChart} {Qin Qout : JetKernelTreeNormParameters} {k : ℕ}
    (P : Item4Pencil D) (L : Item4Lift D Qin Qout (k + 1)) {R r : ℝ}
    (hr : r ≤ R) (hL : P.NormalReserve L R r)
    (x v : Item4EndpointCoordinates D.p Qin (k + 1)) (hx : x ∈ ball 0 r)
    (n : ℕ) (α : Fin (n + 2) → JetLeg) (z : Fin (n + 2) → Pt) :
    let a := x.pencil P.activity P.relativeActivity P.ratio
    let u := P.history + a.history
    let ζ := 1 + (u (k + 1)).2
    let dζ := ((v.pencil P.activity P.relativeActivity P.ratio).history (k + 1)).2
    let m := (n + 2) / 2
    let e := preparedShellGroupEquiv (Item4PositiveInputIx k)
    let B (b : PreparedShellGroup) :=
      (∑' i, L.value (e ⟨b, i⟩) x).val.value (n + 2) α z
    let F (i : Item4RootIx (k + 1)) :=
      ((P.seed x v (k + 1) .endpoint).term (.inr i)).value (n + 2) α z
    HasSum (fun b => (-(m : ℂ) * dζ / ζ) * B b) (∑' i, F i) := by
  intro a u ζ dζ m e B F
  obtain ⟨_, hVal, w, hw, hEnv⟩ := hL
  have hw₀ := hw.comp_injective (i := Sum.inl) Sum.inl_injective
  have hNorm : Summable (fun i => ‖L.value i x‖) := hw₀.of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun i => by
      have h := (hEnv x hx).2.2.1 i
      change _ ≤ w (.inl i)
      linarith only [h, norm_nonneg (L.trim i x), norm_nonneg (fderiv ℂ (L.value i) x),
        norm_nonneg (fderiv ℂ (L.trim i) x)])
  let E (i : ContractIx (Item4PositiveInputIx k)) := (L.value i x).val.value (n + 2) α z
  let ev := jetKernelTreeFullCoefficientCLM (p := D.p) Qout n α z
  have hE : Summable E := (ev.hasSum hNorm.of_norm.hasSum).summable
  let s := -(m : ℂ) * dζ / ζ
  have hF (i : Item4RootIx (k + 1)) : F i = s * E i := by
    change s * ((P.roots x).term i).value (n + 2) α z = _
    exact congrArg (fun K : JetKernel D.p => s * K.value (n + 2) α z)
      ((hVal x (ball_subset_ball hr hx) i).1).symm
  have hA : Summable fun w : ((b : PreparedShellGroup) × b.Children (Item4PositiveInputIx k)) =>
      s * E (e w) := (hE.mul_left s).comp_injective e.injective
  have hB (b : PreparedShellGroup) : (∑' i, s * E (e ⟨b, i⟩)) = s * B b := by
    have hNb : Summable (fun i : b.Children (Item4PositiveInputIx k) =>
        ‖L.value (e ⟨b, i⟩) x‖) :=
      (hNorm.comp_injective e.injective).sigma_factor b
    rw [tsum_mul_left]
    exact congrArg (s * ·) ((ev.map_tsum hNb.of_norm).symm)
  have h := hA.sigma.hasSum
  rw [← hA.tsum_sigma] at h
  change HasSum (fun b => ∑' i, s * E (e ⟨b, i⟩)) (∑' w, (fun i => s * E i) (e w)) at h
  have heq := e.tsum_eq (fun i => s * E i)
  have h' := heq ▸ h
  change HasSum (fun b => s * B b) (∑' i : ContractIx (Item4PositiveInputIx k), F i)
  have hLimit : (∑' i : ContractIx (Item4PositiveInputIx k), F i) =
      ∑' i : ContractIx (Item4PositiveInputIx k), s * E i :=
    tsum_congr (fun i => hF i)
  rw [hLimit]
  simpa only [hB] using h'

end TiltedIsing.Impl.RG.Packet3
