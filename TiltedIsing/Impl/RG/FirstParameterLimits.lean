-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstParameterActivity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Uniform smallness of the infinite rooted node size sums

Step 4 of the proof of Proposition 5.12 [`st:first-parameters`]. Roots and auxiliary parameters are quantified after
the inverse-temperature threshold. Both sums use the actual planar
pattern carrier and the admissible family's actual rooted counts.
-/

@[expose] public section
open Classical Filter
open scoped Topology
namespace TiltedIsing.Impl.RG
open Lozenge

/-- The thin envelope including the prescribed exponential size weight.
The parameter `K` contains the fixed external/Gram occurrence costs. -/
noncomputable def firstThinRootedActivity {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (β K v : ℝ) (root : HexVertex) : ℝ :=
  firstRootedPatternActivity root (fun _ => True)
    ((K*rgFermionThinRate F β)^2*Real.exp (2*v))

/-- Thin rooted envelopes tend to zero uniformly in the root and
auxiliary parameter, for every fixed occurrence cost and size weight. -/
theorem firstThinRootedActivity_small {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (K v δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ξ ∈ F.parameterRange → ∀ root : HexVertex,
        firstThinRootedActivity F β K v root ≤ δ := by
  let q := fun β => (K*rgFermionThinRate F β)^2*Real.exp (2*v)
  have hq : Tendsto q atTop (nhds 0) := by
    have hc : ContinuousAt (fun x : ℝ => (K*x)^2*Real.exp (2*v)) 0 := by fun_prop
    simpa only [Function.comp_def,mul_zero,zero_pow (by norm_num : 2 ≠ 0),zero_mul]
      using hc.tendsto.comp (rgFermionThinRate_tendsto_zero F)
  let rt := fun β => F.C₀*q β
  let rf := fun β => Real.exp (F.epsilon β)*q β
  have hrt : Tendsto rt atTop (nhds 0) := by
    have hc : ContinuousAt (fun x : ℝ => F.C₀*x) 0 := by fun_prop
    simpa only [Function.comp_def,mul_zero] using hc.tendsto.comp hq
  have hrf : Tendsto rf atTop (nhds 0) := by
    have hc : ContinuousAt (fun x : ℝ × ℝ => Real.exp x.1*x.2) (0,0) := by fun_prop
    simpa only [Function.comp_def,Real.exp_zero,one_mul] using
      hc.tendsto.comp (F.epsilon_tendsto_zero.prodMk_nhds hq)
  have ht := firstThinSizeSeries_tendsto_zero rt hrt
  have hf := firstThinSizeSeries_tendsto_zero rf hrf
  have hsum : Tendsto (fun β => firstThinSizeSeries (rt β)+firstThinSizeSeries (rf β))
      atTop (nhds 0) := by
    have hc : ContinuousAt (fun x : ℝ × ℝ => x.1+x.2) (0,0) := by fun_prop
    simpa only [Function.comp_def,zero_add] using hc.tendsto.comp (ht.prodMk_nhds hf)
  have hsmall := (tendsto_order.1 hsum).2 δ hδ
  have hrt₁ := hrt.norm.eventually (eventually_lt_nhds (by norm_num : ‖(0 : ℝ)‖ < 1))
  have hrf₁ := hrf.norm.eventually (eventually_lt_nhds (by norm_num : ‖(0 : ℝ)‖ < 1))
  filter_upwards [hsmall,hrt₁,hrf₁] with β hδβ htβ hfβ
  intro hβ ξ hξ root
  have hq₀ : 0 ≤ q β := by dsimp [q]; positivity
  have h := (firstRootedAllPatternActivity_le F β hβ ξ hξ root (q β) hq₀
    (lt_of_le_of_lt (le_abs_self _) htβ) (lt_of_le_of_lt (le_abs_self _) hfβ)).2
  rw [← firstThinSizeSeries_eq htβ, ← firstThinSizeSeries_eq hfβ] at h
  exact h.trans hδβ.le

/-- The fat envelope after the `-P/4` node margin and the fixed weight
`exp(v*s)`, on the actual fat support family. -/
noncomputable def firstFatRootedActivity {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (P v : ℝ) (root : HexVertex) : ℝ :=
  firstRootedPatternActivity root (F.planarFat β ξ) (Real.exp (-P/2+2*v))

/-- Fat rooted envelopes tend to zero uniformly in the root and
auxiliary parameter. `v=P/16` is fixed before increasing `β`. -/
theorem firstFatRootedActivity_small {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (P : ℝ) (hP : 0 < P) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ξ ∈ F.parameterRange → ∀ root : HexVertex,
        firstFatRootedActivity F β ξ P (P/16) root ≤ δ := by
  let N := fun β => ⌈F.c₀*Real.sqrt β⌉₊
  let rate := fun β => P/2-2*(P/16)-F.epsilon β
  have hN : Tendsto N atTop atTop :=
    tendsto_nat_ceil_atTop.comp (Real.tendsto_sqrt_atTop.const_mul_atTop F.c₀_pos)
  have hε : ∀ᶠ β in atTop, F.epsilon β < P/8 :=
    (tendsto_order.1 F.epsilon_tendsto_zero).2 _ (by positivity)
  have hrate : ∀ᶠ β in atTop, P/4 ≤ rate β := by
    filter_upwards [hε] with β hβ
    dsimp [rate]
    linarith
  have htail := firstFatSizeSeries_tendsto_zero (P/4) (by positivity) rate N hrate hN
  have hsmall := (tendsto_order.1 htail).2 δ hδ
  filter_upwards [hrate,hsmall] with β hrate hsmall
  intro hβ ξ hξ root
  have hratepos : 0 < rate β := (by positivity : 0 < P/4).trans_le hrate
  let q := Real.exp (-P/2+2*(P/16))
  let r := Real.exp (F.epsilon β)
  have hrq : r*q = Real.exp (-rate β) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [rate]
    ring
  have hsize (Q : RGPlanarPattern) (hQ : F.planarFat β ξ Q) :
      N β ≤ rgPlanarPatternSize Q := by
    apply Nat.ceil_le.mpr
    exact (F.fatSize_lower β hβ).trans (F.planar_fat_size β hβ ξ hξ Q hQ)
  have h := firstRootedPatternActivity_le_of_counts root (F.planarFat β ξ)
    (N β) r q (Real.exp_pos _).le (Real.exp_pos _).le
    (by rw [hrq, Real.exp_lt_one_iff]; linarith) hsize
    (fun m => by simpa only [r,← Real.exp_nat_mul,mul_comm] using
      F.planar_fat_root_count β hβ ξ hξ root m)
  apply h.2.trans
  apply le_trans _ hsmall.le
  rw [firstFatSizeSeries_eq _ hratepos, hrq, ← Real.exp_nat_mul]
  congr 2
  ring
  exact le_rfl

end TiltedIsing.Impl.RG
