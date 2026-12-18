-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceJointChart

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkSteiner
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PinnedAllocation
import Mathlib.Tactic

/-! # Finite joint coefficient heads at a first-source pin -/

public section

namespace TiltedIsing.Impl.RG.Packet3

private theorem dist_scaled_sites_le_treeLength_sq {n : ℕ} (hn : 0 < n)
    {s : ℝ} (hs : 0 < s) (z : Fin n → Pt) {R : ℝ} (hR : 0 ≤ R)
    (hz : conditionalRGPositionTreeLength s z ≤ R) (i j : Fin n) :
    ‖rgIntegerDisplacement (z i - z j)‖ ≤ R ^ 2 / s := by
  let A := wickSpatialSites s z
  have hi : s • rgIntegerDisplacement (z i) ∈ A :=
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hj : s • rgIntegerDisplacement (z j) ∈ A :=
    Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hd := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hi hj
  have hSqrt :
      Real.sqrt (dist (s • rgIntegerDisplacement (z i)) (s • rgIntegerDisplacement (z j))) ≤ R :=
    ((Real.sqrt_le_sqrt hd).trans (sqrt_diam_le_wickSpatialLength _)).trans
      ((wickSpatialLength_sites_le_endpointLength hn s hs.le z).trans hz)
  have hp := (Real.sqrt_le_iff).mp hSqrt
  rw [dist_eq_norm, ← smul_sub, ← jetIntegerDisplacement_sub, norm_smul,
    Real.norm_of_nonneg hs.le] at hp
  exact (le_div_iff₀ hs).mpr (by simpa only [mul_comm s] using hp.2)

private theorem displacement_in_box {v y : Pt} {R : ℕ}
    (h : ‖rgIntegerDisplacement (v - y)‖ ≤ (R : ℝ)) :
    v ∈ Set.Icc (y.1 - (R : ℤ), y.2 - (R : ℤ)) (y.1 + (R : ℤ), y.2 + (R : ℤ)) := by
  have h₁ := (norm_fst_le (rgIntegerDisplacement (v - y))).trans h
  have h₂ := (norm_snd_le (rgIntegerDisplacement (v - y))).trans h
  change |(↑(v.1 - y.1) : ℝ)| ≤ (R : ℝ) at h₁
  change |(↑(v.2 - y.2) : ℝ)| ≤ (R : ℝ) at h₂
  have h₁' : |v.1 - y.1| ≤ (R : ℤ) := by exact_mod_cast h₁
  have h₂' : |v.2 - y.2| ≤ (R : ℤ) := by exact_mod_cast h₂
  obtain ⟨hl₁, hu₁⟩ := abs_le.mp h₁'
  obtain ⟨hl₂, hu₂⟩ := abs_le.mp h₂'
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- At a fixed first-source pin the degree and joined-range mask retains
finitely many complete configurations, including every repeated ordered
source word satisfying that mask. -/
theorem sourceJointIndex_finite_head (m : ℕ) (y : Pt) {s : ℝ} (hs : 0 < s) (N : ℕ) :
    Set.Finite {i : SourceJointIndex m y | i.1 ≤ N ∧
      conditionalRGPositionTreeLength s
        (Fin.append i.2.2.2 (anchor ∘ i.2.1.val)) ≤ (N : ℝ)} := by
  classical
  let head := {i : SourceJointIndex m y | i.1 ≤ N ∧ conditionalRGPositionTreeLength s
    (Fin.append i.2.2.2 (anchor ∘ i.2.1.val)) ≤ (N : ℝ)}
  let R := ⌈(N : ℝ) ^ 2 / s⌉₊
  let box := Set.Icc (y.1 - (R : ℤ), y.2 - (R : ℤ)) (y.1 + (R : ℤ), y.2 + (R : ℤ))
  have hbox : box.Finite := Set.finite_Icc _ _
  letI finiteBox : Finite box := hbox.to_subtype
  let Target := Σ n : Fin (N + 1), (Fin (m + 1) → box × Fin 3) ×
    (Fin n.val → JetLeg) × (Fin n.val → box)
  have hPoint (i : head) (k : Fin (i.val.1 + (m + 1))) :
      Fin.append i.val.2.2.2 (anchor ∘ i.val.2.1.val) k ∈ box := by
    let z := Fin.append i.val.2.2.2 (anchor ∘ i.val.2.1.val)
    let k₀ : Fin (i.val.1 + (m + 1)) := Fin.natAdd i.val.1 0
    have h₀ : z k₀ = y := by simpa only [z, k₀, Fin.append_right, Function.comp_apply]
      using i.val.2.1.property
    have hf := dist_scaled_sites_le_treeLength_sq (show 0 < i.val.1 + (m + 1) by omega)
      hs z (Nat.cast_nonneg N) i.property.2 k k₀
    rw [h₀] at hf
    exact displacement_in_box (hf.trans (Nat.le_ceil _))
  let f (i : head) : Target :=
    ⟨⟨i.val.1, Nat.lt_succ_of_le i.property.1⟩,
      fun k => (⟨anchor (i.val.2.1.val k), by
        simpa only [Fin.append_right, Function.comp_apply] using hPoint i (Fin.natAdd i.val.1 k)⟩,
        (i.val.2.1.val k).2),
      i.val.2.2.1,
      fun k => ⟨i.val.2.2.2 k, by
        simpa only [Fin.append_left] using hPoint i (Fin.castAdd (m + 1) k)⟩⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨n, e, a, x⟩, hn⟩ ⟨⟨n', e', a', x'⟩, hn'⟩ h
    have he : n = n' := congrArg (fun u : Target => u.1.val) h
    subst n'
    have hpair := Prod.ext_iff.mp (eq_of_heq (Sigma.mk.inj h).2)
    obtain ⟨ha, hx⟩ := Prod.ext_iff.mp hpair.2
    have he' : e = e' := by
      apply Subtype.ext
      funext k
      have hk := congrFun hpair.1 k
      rw [← item5SourceAt_reconstruct (e.val k), ← item5SourceAt_reconstruct (e'.val k)]
      exact congrArg (fun u : box × Fin 3 => item5SourceAt u.1.val u.2) hk
    have hx' : x = x' := funext fun k => congrArg Subtype.val (congrFun hx k)
    subst e'
    have ha' : a = a' := ha
    subst a'
    subst x'
    rfl
  letI finiteHead : Finite head := Finite.of_injective f hf
  exact Set.toFinite head

end TiltedIsing.Impl.RG.Packet3
