-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVInput
import TiltedIsing.Impl.RG.ReferenceTerminalTailAdapted
import Mathlib.Tactic

/-! # Finite transfer support of the quadratic coefficient -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference
open GMT20Parameters

private theorem transfer_mem_box {L : ℝ} (hL : 0 < L) (N : ℤ)
    {a d : ℤ × ℤ} (ha : a ∈ irModes (gmt20NativeUVRadius N) L)
    (hd : d ∈ irModes (gmt20NativeUVRadius N) L) :
    d - a ∈ packet8UVBox L N := by
  let b := gmt20NativeUVRadius N
  let k := 2 * Real.pi / L
  have hk : 0 < k := by dsimp [k]; positivity
  have hb : 0 < b := by unfold b gmt20NativeUVRadius; positivity
  have ha' := (Finset.mem_filter.mp ha).2
  have hd' := (Finset.mem_filter.mp hd).2
  have coordinate (x y : ℤ) (hx : |k * ((x : ℝ) + 1/2)| ≤ b)
      (hy : |k * ((y : ℝ) + 1/2)| ≤ b) :
      y - x ∈ Finset.Icc (-(⌈L * (2 : ℝ) ^ (N + 2)⌉ + 1))
        (⌈L * (2 : ℝ) ^ (N + 2)⌉ + 1) := by
    rw [abs_le] at hx hy
    have hdiff : k * |(y : ℝ) - (x : ℝ)| ≤ 2*b := by
      rw [← abs_of_pos hk, ← abs_mul, abs_le]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    have hπ : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hscale : k * (L * (2*b)) = (2*Real.pi) * (2*b) := by
      dsimp [k]
      field_simp
    have hbound : |(y : ℝ) - (x : ℝ)| ≤ L * (2*b) :=
      (mul_le_mul_iff_right₀ hk).mp
        (hdiff.trans (hscale ▸ le_mul_of_one_le_left (by positivity) hπ))
    have hpow : 2*b = (2 : ℝ) ^ (N+2) := by
      unfold b gmt20NativeUVRadius
      have hp := zpow_add_one₀ (show (2 : ℝ) ≠ 0 by norm_num) (N+1)
      rw [show N+2 = (N+1)+1 by omega, hp, mul_comm]
    rw [hpow] at hbound
    have hceil := hbound.trans (Int.le_ceil _)
    rw [abs_le] at hceil
    rw [Finset.mem_Icc]
    constructor
    · exact_mod_cast (show -(((⌈L * (2 : ℝ) ^ (N+2)⌉ : ℤ) : ℝ) + 1) ≤
          (y : ℝ) - (x : ℝ) by linarith [hceil.1])
    · exact_mod_cast (show (y : ℝ) - (x : ℝ) ≤
          ((⌈L * (2 : ℝ) ^ (N+2)⌉ : ℤ) : ℝ) + 1 by linarith [hceil.2])
  rw [packet8UVBox, Finset.mem_product]
  exact ⟨coordinate a.1 d.1 ((abs_fst_le_planeNorm _).trans ha'.le)
      ((abs_fst_le_planeNorm _).trans hd'.le),
    coordinate a.2 d.2 ((abs_snd_le_planeNorm _).trans ha'.le)
      ((abs_snd_le_planeNorm _).trans hd'.le)⟩

private theorem transfer_injective (D : AdaptedInfraredCutoffData)
    {L : ℝ} (hL : 0 < L) : Function.Injective (packet8UVTransfer D L) := by
  intro a d h
  have hp := congrArg (packet7C3Parameters D).chartInv h
  simp only [packet8UVTransfer, chartInv_chart] at hp
  have hk : 2 * Real.pi / L ≠ 0 := by positivity
  exact Prod.ext
    (by exact_mod_cast mul_left_cancel₀ hk (congrArg Prod.fst hp))
    (by exact_mod_cast mul_left_cancel₀ hk (congrArg Prod.snd hp))

/-- The positive-transfer insertion is zero when its label lies outside the finite transfer box. -/
theorem packet8UVProfileInsertion_zero_of_notMem_box
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) (N : ℤ) (w : ℤˣ)
    {n : ℤ × ℤ} (hn : n ∉ packet8UVBox L N) :
    gmt20NativeProfileInsertion (packet7C3Parameters D) packet7C3UVProfile L N
      (packet8UVPlaneWave L w (packet8UVTransfer D L n)) = 0 := by
  classical
  unfold gmt20NativeProfileInsertion
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun a ha =>
    Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun w' _ => ?_)
  have hne : (packet7C3Parameters D).modeMomentum L d -
      (packet7C3Parameters D).modeMomentum L a ≠ packet8UVTransfer D L n := by
    rw [packet9_modeMomentum_sub]
    intro h
    have hda : d - a = n := transfer_injective D hL h
    exact hn (hda ▸ transfer_mem_box hL N ha hd)
  simp [packet8UVPlaneWave, hne]

/-- Every coupling coefficient of the smoothed quadratic vanishes outside its transfer box. -/
theorem packet8UVYcoeff_zero_of_notMem_box
    (D : AdaptedInfraredCutoffData) (r : ℕ) {L : ℝ} (hL : 0 < L)
    (N : ℤ) (a b : ℤˣ) {n : ℤ × ℤ} (hn : n ∉ packet8UVBox L N) :
    packet8UVYcoeff D r L N a b n = 0 := by
  have hpos := packet8UVProfileInsertion_zero_of_notMem_box D hL N b hn
  have hneg : -n ∉ packet8UVBox L N := by
    simp only [packet8UVBox, Finset.mem_product, Finset.mem_Icc, Prod.fst_neg, Prod.snd_neg] at *
    omega
  have hflip : packet8UVTransfer D L (-n) = -packet8UVTransfer D L n := by
    ext <;> simp [packet8UVTransfer, chart] <;> ring
  have hminus := packet8UVProfileInsertion_zero_of_notMem_box D hL N a hneg
  rw [hflip] at hminus
  have hscalar (u : ℂ) :
      (fun t : Fin 2 → ℂ => packet8UVScalarN D u
        ![packet8UVPlaneWave L a (-(packet8UVTransfer D L n)),
          packet8UVPlaneWave L b (packet8UVTransfer D L n)] L N t) = 0 := by
    funext t
    have hz (q : Fin 2 → ℂ) :
        gmt20SignedUVSourceTerm (packet7C3Parameters D) packet7C3UVProfile L N
          ![packet8UVPlaneWave L a (-(packet8UVTransfer D L n)),
            packet8UVPlaneWave L b (packet8UVTransfer D L n)] q = 0 := by
      simp [gmt20SignedUVSourceTerm, Fin.sum_univ_two, hpos, hminus]
    simp [packet8UVScalarN, gmt20SignedUVWeight, hz]
  unfold packet8UVYcoeff packet8UVYhat packet8UVTwoDensity
  simp [hscalar, gmt20MixedDerivative]

