-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! # The `ℓ¹` convolution algebra on an abelian group and its coset sums

Plane kernels `f: G → ℂ` with `∑ ‖f‖ < ∞` form a convolution algebra. For `∑ ‖a‖ ≤ r < 1` the
Neumann series `ρ = ∑ₙ a^{⋆n}` solves `ρ = δ + a ⋆ ρ` and has `∑ ‖ρ‖ ≤ (1 - r)⁻¹`. The coset sum
`(π K) (q) = ∑_{z ∈ q} K z` over a finite-index subgroup `Γ` is multiplicative for the convolution
(`π (f ⋆ g) = π f ⋆_Q π g`), so the circulant matrix of `π ρ` is the inverse of `1 - circ (π a)`.
This is the twisted periodization of a plane resolvent used for the receiving marks of the
finite-section comparison (Plan B). -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped BigOperators Classical

variable {G : Type*} [AddCommGroup G]

/-- Discrete convolution of two kernels on an abelian group. -/
@[expose] noncomputable def uvKernelConv (f g : G → ℂ) (z : G) : ℂ := ∑' u, f (z - u) * g u

/-- The unit of the convolution. -/
@[expose] noncomputable def uvKernelDelta (z : G) : ℂ := if z = 0 then 1 else 0

/-- The shear `(a,u) ↦ (a+u,u)` of the product group. -/
@[expose] def uvKernelShear : G × G ≃ G × G where
  toFun p := (p.1 + p.2, p.2)
  invFun p := (p.1 - p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp

theorem uvKernelConv_family_summable {f g : G → ℂ} (hf : Summable fun z => ‖f z‖)
    (hg : Summable fun z => ‖g z‖) :
    Summable fun p : G × G => ‖f (p.1 - p.2)‖ * ‖g p.2‖ := by
  have h : Summable fun p : G × G => ‖f p.1‖ * ‖g p.2‖ :=
    hf.mul_of_nonneg hg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have h2 := (uvKernelShear (G := G)).symm.summable_iff.mpr h
  exact h2

theorem uvKernelConv_slice_summable {f g : G → ℂ} (hf : Summable fun z => ‖f z‖)
    (hg : Summable fun z => ‖g z‖) (z : G) :
    Summable fun u => ‖f (z - u)‖ * ‖g u‖ := by
  have h : Summable fun p : G × G => ‖f p.1‖ * ‖g p.2‖ :=
    hf.mul_of_nonneg hg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  exact h.comp_injective (i := fun u => (z - u, u)) (fun a b hab => congrArg Prod.snd hab)

theorem uvKernelConv_l1 {f g : G → ℂ} (hf : Summable fun z => ‖f z‖)
    (hg : Summable fun z => ‖g z‖) :
    Summable (fun z => ‖uvKernelConv f g z‖) ∧
      ∑' z, ‖uvKernelConv f g z‖ ≤ (∑' z, ‖f z‖) * ∑' z, ‖g z‖ := by
  have hfam := uvKernelConv_family_summable hf hg
  have hnn : 0 ≤ fun p : G × G => ‖f (p.1 - p.2)‖ * ‖g p.2‖ := fun _ => by positivity
  obtain ⟨hs, hm⟩ := (summable_prod_of_nonneg hnn).mp hfam
  have hb (z : G) : ‖uvKernelConv f g z‖ ≤ ∑' u, ‖f (z - u)‖ * ‖g u‖ := by
    unfold uvKernelConv
    refine (norm_tsum_le_tsum_norm ?_).trans_eq ?_
    · simpa only [norm_mul] using uvKernelConv_slice_summable hf hg z
    · simp only [norm_mul]
  have hsum : Summable (fun z => ‖uvKernelConv f g z‖) :=
    hm.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  refine ⟨hsum, ?_⟩
  calc ∑' z, ‖uvKernelConv f g z‖ ≤ ∑' z, ∑' u, ‖f (z - u)‖ * ‖g u‖ :=
        hsum.tsum_le_tsum hb hm
    _ = ∑' p : G × G, ‖f (p.1 - p.2)‖ * ‖g p.2‖ :=
        (hfam.tsum_prod' hs).symm
    _ = ∑' p : G × G, ‖f p.1‖ * ‖g p.2‖ := by
        exact (uvKernelShear (G := G)).symm.tsum_eq (fun p : G × G => ‖f p.1‖ * ‖g p.2‖)
    _ = _ := (tsum_mul_tsum_of_summable_norm (f := fun z => ‖f z‖) (g := fun z => ‖g z‖)
        (by simpa using hf) (by simpa using hg)).symm

/-- Powers of a kernel under convolution. -/
@[expose] noncomputable def uvKernelPow (a : G → ℂ) : ℕ → G → ℂ
  | 0 => uvKernelDelta
  | n+1 => uvKernelConv a (uvKernelPow a n)

theorem uvKernelDelta_l1 :
    Summable (fun z : G => ‖(uvKernelDelta z : ℂ)‖) ∧ ∑' z : G, ‖(uvKernelDelta z : ℂ)‖ = 1 := by
  have h : (fun z : G => ‖(uvKernelDelta z : ℂ)‖) = fun z => if z = 0 then (1 : ℝ) else 0 := by
    funext z
    unfold uvKernelDelta
    split_ifs <;> simp
  rw [h]
  exact ⟨(hasSum_ite_eq (0 : G) (1 : ℝ)).summable, (hasSum_ite_eq (0 : G) (1 : ℝ)).tsum_eq⟩

theorem uvKernelPow_l1 {a : G → ℂ} (ha : Summable fun z => ‖a z‖) {r : ℝ}
    (hr : ∑' z, ‖a z‖ ≤ r) (n : ℕ) :
    Summable (fun z => ‖uvKernelPow a n z‖) ∧ ∑' z, ‖uvKernelPow a n z‖ ≤ r ^ n := by
  induction n with
  | zero => exact ⟨uvKernelDelta_l1.1, by simp [uvKernelPow, uvKernelDelta_l1.2]⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := uvKernelConv_l1 ha ih.1
    refine ⟨h1, h2.trans ?_⟩
    rw [pow_succ']
    exact mul_le_mul hr ih.2 (tsum_nonneg fun _ => norm_nonneg _)
      ((tsum_nonneg fun _ => norm_nonneg _).trans hr)

/-- The Neumann resolvent kernel of `a`. -/
@[expose] noncomputable def uvKernelRes (a : G → ℂ) (z : G) : ℂ := ∑' n, uvKernelPow a n z

theorem uvKernelPow_joint_summable {a : G → ℂ} (ha : Summable fun z => ‖a z‖) {r : ℝ}
    (hr : ∑' z, ‖a z‖ ≤ r) (hr1 : r < 1) :
    Summable (fun p : ℕ × G => ‖uvKernelPow a p.1 p.2‖) := by
  have hr0 : 0 ≤ r := (tsum_nonneg fun _ => norm_nonneg _).trans hr
  have hnn : 0 ≤ fun p : ℕ × G => ‖uvKernelPow a p.1 p.2‖ := fun _ => norm_nonneg _
  refine (summable_prod_of_nonneg hnn).mpr ⟨fun n => (uvKernelPow_l1 ha hr n).1, ?_⟩
  exact Summable.of_nonneg_of_le (fun n => tsum_nonneg fun _ => norm_nonneg _)
    (fun n => (uvKernelPow_l1 ha hr n).2) (summable_geometric_of_lt_one hr0 hr1)

theorem uvKernelPow_slice_summable {a : G → ℂ} (ha : Summable fun z => ‖a z‖) {r : ℝ}
    (hr : ∑' z, ‖a z‖ ≤ r) (hr1 : r < 1) (z : G) :
    Summable (fun n => ‖uvKernelPow a n z‖) :=
  (uvKernelPow_joint_summable ha hr hr1).comp_injective (i := fun n => (n, z))
    (fun _ _ h => congrArg Prod.fst h)

theorem uvKernelRes_l1 {a : G → ℂ} (ha : Summable fun z => ‖a z‖) {r : ℝ}
    (hr : ∑' z, ‖a z‖ ≤ r) (hr1 : r < 1) :
    Summable (fun z => ‖uvKernelRes a z‖) ∧ ∑' z, ‖uvKernelRes a z‖ ≤ (1 - r)⁻¹ := by
  have hr0 : 0 ≤ r := (tsum_nonneg fun _ => norm_nonneg _).trans hr
  have hj := uvKernelPow_joint_summable ha hr hr1
  set m : G → ℕ → ℝ := fun z n => ‖uvKernelPow a n z‖ with hmdef
  have hsw : Summable (Function.uncurry m) := by
    have h := hj.prod_symm
    exact h
  have hm : Summable (fun z => ∑' n, m z n) := hsw.prod
  have hb (z : G) : ‖uvKernelRes a z‖ ≤ ∑' n, m z n :=
    norm_tsum_le_tsum_norm (uvKernelPow_slice_summable ha hr hr1 z)
  have hs : Summable (fun z => ‖uvKernelRes a z‖) :=
    hm.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  refine ⟨hs, ?_⟩
  have h1 : ∑' z, ‖uvKernelRes a z‖ ≤ ∑' z, ∑' n, m z n := hs.tsum_le_tsum hb hm
  have h2 : ∑' z, ∑' n, m z n = ∑' n, ∑' z, m z n := hsw.tsum_comm.symm
  have hg := summable_geometric_of_lt_one hr0 hr1
  have hmn : Summable (fun n => ∑' z, m z n) :=
    Summable.of_nonneg_of_le (fun n => tsum_nonneg fun _ => norm_nonneg _)
      (fun n => (uvKernelPow_l1 ha hr n).2) hg
  have h3 : ∑' n, ∑' z, m z n ≤ ∑' n : ℕ, r ^ n :=
    Summable.tsum_le_tsum (fun n => (uvKernelPow_l1 ha hr n).2) hmn hg
  rw [tsum_geometric_of_lt_one hr0 hr1] at h3
  exact h1.trans (h2.le.trans h3)

/-- The resolvent kernel solves `ρ = δ + a ⋆ ρ`. -/
theorem uvKernelRes_eq {a : G → ℂ} (ha : Summable fun z => ‖a z‖) {r : ℝ}
    (hr : ∑' z, ‖a z‖ ≤ r) (hr1 : r < 1) (z : G) :
    uvKernelRes a z = uvKernelDelta z + uvKernelConv a (uvKernelRes a) z := by
  have hj := uvKernelPow_joint_summable ha hr hr1
  have hr0 : 0 ≤ r := (tsum_nonneg fun _ => norm_nonneg _).trans hr
  have hbound (x : G) : ‖a x‖ ≤ r :=
    ((ha.le_tsum x (fun _ _ => norm_nonneg _))).trans hr
  have hfam : Summable (fun p : ℕ × G => a (z - p.2) * uvKernelPow a p.1 p.2) := by
    refine Summable.of_norm_bounded (hj.mul_left r) fun p => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hbound _) (norm_nonneg _)
  have hslice (n : ℕ) : Summable (fun u => a (z - u) * uvKernelPow a n u) :=
    hfam.comp_injective (i := fun u => (n, u)) (fun _ _ h => congrArg Prod.snd h)
  have hsw : Summable (Function.uncurry fun (u : G) (n : ℕ) => a (z - u) * uvKernelPow a n u) :=
    hfam.prod_symm
  have hstep : uvKernelConv a (uvKernelRes a) z = ∑' n, uvKernelPow a (n+1) z := by
    unfold uvKernelConv uvKernelRes
    simp_rw [← tsum_mul_left]
    rw [← hsw.tsum_comm]
    rfl
  rw [hstep]
  have h0 := (uvKernelPow_slice_summable ha hr hr1 z).of_norm
  rw [uvKernelRes, h0.tsum_eq_zero_add]
  rfl

section Coset

variable (Γ : AddSubgroup G)

/-- The sum of a kernel over one coset of a subgroup. -/
@[expose] noncomputable def uvKernelCosetSum (K : G → ℂ) (q : G ⧸ Γ) : ℂ :=
  ∑' z : G, if (QuotientAddGroup.mk z : G ⧸ Γ) = q then K z else 0

variable {Γ}

theorem uvKernelCosetSum_summable {K : G → ℂ} (hK : Summable fun z => ‖K z‖) (q : G ⧸ Γ) :
    Summable (fun z : G => ‖if (QuotientAddGroup.mk z : G ⧸ Γ) = q then K z else 0‖) := by
  refine hK.of_nonneg_of_le (fun _ => norm_nonneg _) fun z => ?_
  split_ifs <;> simp

theorem uvKernelCosetSum_conv [Fintype (G ⧸ Γ)] {f g : G → ℂ} (hf : Summable fun z => ‖f z‖)
    (hg : Summable fun z => ‖g z‖) (q : G ⧸ Γ) :
    uvKernelCosetSum Γ (uvKernelConv f g) q =
      ∑ y : G ⧸ Γ, uvKernelCosetSum Γ f (q - y) * uvKernelCosetSum Γ g y := by
  let F : G × G → ℂ := fun p =>
    if ((QuotientAddGroup.mk p.1 : G ⧸ Γ) + (QuotientAddGroup.mk p.2 : G ⧸ Γ)) = q
      then f p.1 * g p.2 else 0
  have hfam := uvKernelConv_family_summable hf hg
  have hprod : Summable fun p : G × G => ‖f p.1‖ * ‖g p.2‖ :=
    hf.mul_of_nonneg hg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hF : Summable (fun p : G × G => ‖F p‖) := by
    refine hprod.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => ?_
    simp only [F]
    split_ifs
    · simp
    · simp only [norm_zero]; positivity
  -- left-hand side
  let φ : G × G → ℂ := fun p =>
    if (QuotientAddGroup.mk p.1 : G ⧸ Γ) = q then f (p.1 - p.2) * g p.2 else 0
  have hφ : Summable (fun p : G × G => ‖φ p‖) := by
    refine hfam.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => ?_
    simp only [φ]
    split_ifs
    · simp
    · simp only [norm_zero]; positivity
  have hL : uvKernelCosetSum Γ (uvKernelConv f g) q = ∑' p, F p := by
    have h1 : uvKernelCosetSum Γ (uvKernelConv f g) q = ∑' w, ∑' u, φ (w, u) := by
      unfold uvKernelCosetSum uvKernelConv
      refine tsum_congr fun w => ?_
      by_cases hw : (QuotientAddGroup.mk w : G ⧸ Γ) = q
      · simp only [hw, ite_true, φ]
      · simp [hw, φ]
    have h2 : ∀ p : G × G, φ p = F (uvKernelShear.symm p) := by
      intro p
      simp [φ, F, uvKernelShear]
    have hslice (w : G) : Summable fun u => φ (w, u) :=
      hφ.of_norm.comp_injective (i := fun u => (w, u)) (fun _ _ h => congrArg Prod.snd h)
    rw [h1, ← hφ.of_norm.tsum_prod' hslice]
    simp_rw [h2]
    exact uvKernelShear.symm.tsum_eq F
  have hR : ∑ y : G ⧸ Γ, uvKernelCosetSum Γ f (q - y) * uvKernelCosetSum Γ g y = ∑' p, F p := by
    let fy (y : G ⧸ Γ) : G → ℂ := fun a =>
      if (QuotientAddGroup.mk a : G ⧸ Γ) = q - y then f a else 0
    let gy (y : G ⧸ Γ) : G → ℂ := fun u =>
      if (QuotientAddGroup.mk u : G ⧸ Γ) = y then g u else 0
    have hfy (y : G ⧸ Γ) : Summable fun a => ‖fy y a‖ := uvKernelCosetSum_summable hf (q - y)
    have hgy (y : G ⧸ Γ) : Summable fun u => ‖gy y u‖ := uvKernelCosetSum_summable hg y
    have hprodY (y : G ⧸ Γ) : uvKernelCosetSum Γ f (q - y) * uvKernelCosetSum Γ g y =
        ∑' p : G × G, fy y p.1 * gy y p.2 :=
      tsum_mul_tsum_of_summable_norm (hfy y) (hgy y)
    have hsumY (y : G ⧸ Γ) : Summable fun p : G × G => fy y p.1 * gy y p.2 :=
      summable_mul_of_summable_norm (hfy y) (hgy y)
    simp_rw [hprodY]
    rw [← Summable.tsum_finsetSum (fun y _ => hsumY y)]
    refine tsum_congr fun p => ?_
    rw [Finset.sum_eq_single (QuotientAddGroup.mk p.2 : G ⧸ Γ)]
    · simp only [F, fy, gy, ite_true, ite_mul, zero_mul]
      by_cases h : (QuotientAddGroup.mk p.1 : G ⧸ Γ) + (QuotientAddGroup.mk p.2 : G ⧸ Γ) = q
      · have h' : (QuotientAddGroup.mk p.1 : G ⧸ Γ) = q - QuotientAddGroup.mk p.2 :=
          eq_sub_of_add_eq h
        simp [h, h']
      · have h' : ¬ (QuotientAddGroup.mk p.1 : G ⧸ Γ) = q - QuotientAddGroup.mk p.2 :=
          fun h'' => h (eq_sub_iff_add_eq.mp h'')
        simp [h, h']
    · intro y _ hy
      simp [gy, Ne.symm hy]
    · intro h
      exact absurd (Finset.mem_univ _) h
  exact hL.trans hR.symm

theorem uvKernelCosetSum_delta (q : G ⧸ Γ) :
    uvKernelCosetSum Γ uvKernelDelta q = if q = 0 then 1 else 0 := by
  unfold uvKernelCosetSum uvKernelDelta
  rw [tsum_eq_single (0 : G)]
  · by_cases hq : q = 0
    · simp [hq]
    · have : ¬ ((0 : G ⧸ Γ) = q) := fun h => hq h.symm
      simp [hq, this]
  · intro z hz
    simp [hz]

theorem uvKernelCosetSum_add {f g : G → ℂ} (hf : Summable fun z => ‖f z‖)
    (hg : Summable fun z => ‖g z‖) (q : G ⧸ Γ) :
    uvKernelCosetSum Γ (fun z => f z + g z) q =
      uvKernelCosetSum Γ f q + uvKernelCosetSum Γ g q := by
  unfold uvKernelCosetSum
  rw [← Summable.tsum_add (uvKernelCosetSum_summable hf q).of_norm
    (uvKernelCosetSum_summable hg q).of_norm]
  refine tsum_congr fun z => ?_
  split_ifs <;> simp

/-- The circulant matrix of a function on a finite quotient. -/
@[expose] noncomputable def uvCirculant (P : G ⧸ Γ → ℂ) : Matrix (G ⧸ Γ) (G ⧸ Γ) ℂ := Matrix.of fun x y => P (x - y)

theorem uvCirculant_mul [Fintype (G ⧸ Γ)] (P P' : G ⧸ Γ → ℂ) :
    uvCirculant P * uvCirculant P' = uvCirculant (fun q => ∑ y, P (q - y) * P' y) := by
  ext x y
  simp only [Matrix.mul_apply, uvCirculant, Matrix.of_apply]
  refine Fintype.sum_equiv (Equiv.subRight y) _ _ fun z => ?_
  simp only [Equiv.subRight_apply]
  rw [show x - y - (z - y) = x - z by abel]

theorem uvCirculant_delta [Fintype (G ⧸ Γ)] :
    uvCirculant (fun q : G ⧸ Γ => if q = 0 then (1 : ℂ) else 0) = 1 := by
  ext x y
  simp [uvCirculant, Matrix.one_apply, sub_eq_zero]

/-- The coset sums of the Neumann resolvent kernel invert `1 - a` on the finite quotient. -/
theorem uvKernel_cosetSum_resolvent [Fintype (G ⧸ Γ)] {a : G → ℂ}
    (ha : Summable fun z => ‖a z‖) {r : ℝ} (hr : ∑' z, ‖a z‖ ≤ r) (hr1 : r < 1) :
    (1 - uvCirculant (uvKernelCosetSum Γ a))⁻¹ =
      uvCirculant (uvKernelCosetSum Γ (uvKernelRes a)) := by
  have hρ := (uvKernelRes_l1 ha hr hr1).1
  have hc := (uvKernelConv_l1 ha hρ).1
  have hδ := (uvKernelDelta_l1 (G := G)).1
  have hq (q : G ⧸ Γ) : uvKernelCosetSum Γ (uvKernelRes a) q =
      (if q = 0 then 1 else 0) +
        ∑ y : G ⧸ Γ, uvKernelCosetSum Γ a (q - y) * uvKernelCosetSum Γ (uvKernelRes a) y := by
    have h1 : uvKernelRes a = fun z => uvKernelDelta z + uvKernelConv a (uvKernelRes a) z :=
      funext fun z => uvKernelRes_eq ha hr hr1 z
    conv_lhs => rw [h1]
    rw [uvKernelCosetSum_add hδ hc, uvKernelCosetSum_delta,
      uvKernelCosetSum_conv ha hρ]
  apply Matrix.inv_eq_right_inv
  rw [sub_mul, one_mul, sub_eq_iff_eq_add', uvCirculant_mul, ← uvCirculant_delta]
  ext x y
  simp only [uvCirculant, Matrix.of_apply, Matrix.add_apply]
  rw [hq (x - y)]
  ring

end Coset

/-- Twisting a kernel by an additive character. -/
@[expose] noncomputable def uvKernelTwist (τ : AddChar G ℂ) (f : G → ℂ) (z : G) : ℂ := τ z * f z

theorem uvKernelConv_twist (τ : AddChar G ℂ) (f g : G → ℂ) :
    uvKernelConv (uvKernelTwist τ f) (uvKernelTwist τ g) = uvKernelTwist τ (uvKernelConv f g) := by
  funext z
  unfold uvKernelConv uvKernelTwist
  rw [← tsum_mul_left]
  refine tsum_congr fun u => ?_
  have : τ z = τ (z - u) * τ u := by
    rw [← AddChar.map_add_eq_mul]; simp
  rw [this]
  ring

theorem uvKernelPow_twist (τ : AddChar G ℂ) (a : G → ℂ) (n : ℕ) :
    uvKernelPow (uvKernelTwist τ a) n = uvKernelTwist τ (uvKernelPow a n) := by
  induction n with
  | zero =>
    funext z
    simp only [uvKernelPow, uvKernelTwist, uvKernelDelta]
    split_ifs with h
    · simp [h]
    · simp
  | succ n ih =>
    simp only [uvKernelPow, ih, uvKernelConv_twist]

theorem uvKernelRes_twist (τ : AddChar G ℂ) (a : G → ℂ) :
    uvKernelRes (uvKernelTwist τ a) = uvKernelTwist τ (uvKernelRes a) := by
  funext z
  simp only [uvKernelRes, uvKernelPow_twist, uvKernelTwist]
  rw [tsum_mul_left]

end TiltedIsing.Impl.RG.Packet3

