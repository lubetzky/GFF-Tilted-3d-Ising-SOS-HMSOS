-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3NativeRun
public import TiltedIsing.Impl.Reference.GMT17PureLocalFiniteResidual
import all TiltedIsing.Impl.Reference.C3QuarticShellCarry
import TiltedIsing.Impl.Reference.GMT17PureLocalPairLimit
import Mathlib.Tactic

/-! # The local coordinates of the prepared C.3 action -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

private theorem twoPointKernel_rescaleEven (c L : ℝ) (a : ℂ)
    (V : Alg (irDim c L)) (n : ℤ × ℤ) (w : ℤˣ) :
    twoPointKernel c L (rescaleEven a V) n w = a * twoPointKernel c L V n w := by
  classical
  unfold twoPointKernel
  split_ifs with hn
  · let i := irEquiv c L (⟨n, hn⟩, w)
    let S : Finset (Fin (4 * irDim c L)) := {phiIdx i false, phiIdx i true}
    have hS : S.card = 2 := Finset.card_pair (phiIdx_false_lt_true i).ne
    change (L : ℂ)^2 * (-(basis _).coord S (rescaleEven a V)) =
      a * ((L : ℂ)^2 * (-(basis _).coord S V))
    rw [quarticShell_coord_rescaleEven, hS, show 2 / 2 = 1 by decide, pow_one]
    ring
  · rw [mul_zero]

/-- The compensating quadratic in the true shell input is exactly the
bare dispersion with coefficient `-z`, in each chirality and at every
retained torus mode. Field normalization divides the two-point kernel
once by `1 + z` (§5.7.1 [`sec:sharp-source-flow`]). -/
theorem packet7C3Prepared_twoPointKernel
    (P : GMT20Parameters) (c : ℝ) {L : ℝ} (hL : 0 < L) (z : ℂ)
    (V : Alg (irDim c L)) {n : ℤ × ℤ} (hn : n ∈ irModes c L) (w : ℤˣ) :
    twoPointKernel c L (gmt20NativeShellInput P c L z V) n w =
      (twoPointKernel c L V n w + z * P.dispersion w (P.modeMomentum L n)) / (1 + z) := by
  let K := localQuadratic c L (fun _ => 0) (fun w =>
    (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc))
  change twoPointKernel c L (rescaleEven (1 + z)⁻¹ (V - K)) n w = _
  rw [twoPointKernel_rescaleEven, show V - K = V + (-1 : ℂ) • K by
    rw [neg_one_smul, sub_eq_add_neg], twoPointKernel_add_smul,
    show twoPointKernel c L K n w = -z * P.dispersion w (P.modeMomentum L n) by
      dsimp only [K]
      rw [twoPointKernel_localQuadratic c hL _ _ hn, GMT20Parameters.modeMomentum,
        P.dispersion_chart]
      ring]
  rw [div_eq_mul_inv]
  ring

private theorem prepared_localValues (P : GMT20Parameters) (c L : ℝ)
    (hL : 0 < L) (z : ℂ) (V : Alg (irDim c L))
    (h00 : ((0 : ℤ), (0 : ℤ)) ∈ irModes c L) (h10 : ((-1 : ℤ), (0 : ℤ)) ∈ irModes c L)
    (h01 : ((0 : ℤ), (-1 : ℤ)) ∈ irModes c L) (h11 : ((-1 : ℤ), (-1 : ℤ)) ∈ irModes c L) :
    let a := finiteLocalValues c L V
    let b := finiteLocalValues c L (gmt20NativeShellInput P c L z V)
    (∀ w, b.nu w = a.nu w / (1 + z)) ∧
    (∀ w, (b.grad w).1 = ((a.grad w).1 - z * Complex.I * P.sqrtDisc) / (1 + z)) ∧
    (∀ w, (b.grad w).2 = ((a.grad w).2 + z * ((w : ℤ) : ℂ) * P.sqrtDisc) / (1 + z)) ∧
    b.quartic = a.quartic / (1 + z)^2 := by
  intro a b
  let d (w : ℤˣ) : ℂ × ℂ := (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc)
  let K := localQuadratic c L (fun _ => 0) d
  let U := V - K
  have hK (w : ℤˣ) := finiteLocalValues_localQuadratic c hL (fun _ => 0) d h00 h10 h01 h11 w
  have hU := finiteLocalValues_sub c L V K
  have hν (w : ℤˣ) :
      (finiteLocalValues c L U).nu w = a.nu w := by
    change (finiteLocalValues c L (V - K)).nu w = _
    rw [hU]
    simp only [localValuesDifference, Pi.sub_apply, K, (hK w).1, sub_zero, a]
  have hGrad (w : ℤˣ) :
      (finiteLocalValues c L U).grad w = a.grad w - d w := by
    change (finiteLocalValues c L (V - K)).grad w = _
    rw [hU]
    simp only [localValuesDifference, Pi.sub_apply, K, (hK w).2, a]
  have hScale (w : ℤˣ) :
      b.nu w = (finiteLocalValues c L U).nu w / (1 + z) ∧
      (b.grad w).1 = ((finiteLocalValues c L U).grad w).1 / (1 + z) ∧
      (b.grad w).2 = ((finiteLocalValues c L U).grad w).2 / (1 + z) := by
    change
      (finiteLocalValues c L (rescaleEven (1 + z)⁻¹ U)).nu w = _ ∧
      ((finiteLocalValues c L (rescaleEven (1 + z)⁻¹ U)).grad w).1 = _ ∧
      ((finiteLocalValues c L (rescaleEven (1 + z)⁻¹ U)).grad w).2 = _
    simp only [finiteLocalValues, twoPointKernel_rescaleEven, div_eq_mul_inv]
    exact ⟨by ring, by ring, by ring⟩
  refine ⟨fun w => (hScale w).1.trans (congrArg (· / (1+z)) (hν w)), ?_, ?_, ?_⟩
  · intro w
    rw [(hScale w).2.1, hGrad]
    rfl
  · intro w
    rw [(hScale w).2.2, hGrad]
    simp only [Prod.snd_sub, d, sub_neg_eq_add, neg_mul]
  · exact packet7C3QuarticKernel_nativeShellInput P c L z V

/-- Preparation preserves the volume limits and takes the native
local values to the outgoing field units. The scalar subtracted
in both chiralities is the ratio of this very input history. In
particular the prepared quartic is the normalized native quartic,
and its second positive-chirality slope vanishes (§5.7.1 [`sec:sharp-source-flow`]). -/
theorem packet7C3Prepared_limitLocalValues_of_converge
    (P : GMT20Parameters) (c : ℝ) (hc : 0 < c)
    (V : (L : ℝ) → Alg (irDim c L)) (hV : LocalValuesConverge c V) :
    let a := limitLocalValues c V
    let z := P.scalarRatio a
    let U L := gmt20NativeShellInput P c L z (V L)
    let b := limitLocalValues c U
    LocalValuesConverge c U ∧
    (∀ w, b.nu w = a.nu w / (1 + z)) ∧
    (∀ w, (b.grad w).1 = ((a.grad w).1 - z * Complex.I * P.sqrtDisc) / (1 + z)) ∧
    (∀ w, (b.grad w).2 = ((a.grad w).2 + z * ((w : ℤ) : ℂ) * P.sqrtDisc) / (1 + z)) ∧
    b.quartic = a.quartic / (1 + z)^2 ∧ (b.grad 1).2 = 0 := by
  intro a z U b
  have hL : ∀ᶠ L : ℝ in atTop, 0 < L := eventually_gt_atTop 0
  have h00 := eventually_minimalMode_mem c hc (m := (0, 0)) (Or.inl rfl)
  have h10 := eventually_minimalMode_mem c hc (m := (-1, 0)) (Or.inr (Or.inl rfl))
  have h01 := eventually_minimalMode_mem c hc (m := (0, -1)) (Or.inr (Or.inr (Or.inl rfl)))
  have h11 := eventually_minimalMode_mem c hc (m := (-1, -1)) (Or.inr (Or.inr (Or.inr rfl)))
  have hfinite := hL.and (h00.and (h10.and (h01.and h11)))
  have hν (w : ℤˣ) :
      Tendsto (fun L => (finiteLocalValues c L (U L)).nu w) atTop (𝓝 (a.nu w / (1+z))) := by
    obtain ⟨x, hx⟩ := hV.1 w
    have he : a.nu w = x := hx.limUnder_eq
    rw [he]
    apply (hx.div_const _).congr'
    filter_upwards [hfinite] with L h
    exact ((prepared_localValues P c L h.1 z (V L) h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).1 w).symm
  have h₁ (w : ℤˣ) :
      Tendsto (fun L => ((finiteLocalValues c L (U L)).grad w).1) atTop
        (𝓝 (((a.grad w).1 - z * Complex.I * P.sqrtDisc) / (1+z))) := by
    obtain ⟨x, hx⟩ := hV.2.1 w
    have he : (a.grad w).1 = x := hx.limUnder_eq
    rw [he]
    apply (hx.sub_const _ |>.div_const _).congr'
    filter_upwards [hfinite] with L h
    exact ((prepared_localValues P c L h.1 z (V L) h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).2.1 w).symm
  have h₂ (w : ℤˣ) :
      Tendsto (fun L => ((finiteLocalValues c L (U L)).grad w).2) atTop
        (𝓝 (((a.grad w).2 + z * ((w : ℤ) : ℂ) * P.sqrtDisc) / (1+z))) := by
    obtain ⟨x, hx⟩ := hV.2.2.1 w
    have he : (a.grad w).2 = x := hx.limUnder_eq
    rw [he]
    apply (hx.add_const _ |>.div_const _).congr'
    filter_upwards [hfinite] with L h
    exact ((prepared_localValues P c L h.1 z (V L) h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).2.2.1 w).symm
  have hq : Tendsto (fun L => quarticKernel c L (U L)) atTop (𝓝 (a.quartic / (1+z)^2)) := by
    obtain ⟨x, hx⟩ := hV.2.2.2
    have he : a.quartic = x := hx.limUnder_eq
    rw [he]
    exact (hx.div_const _).congr' (.of_forall fun L =>
      (packet7C3QuarticKernel_nativeShellInput P c L z (V L)).symm)
  refine ⟨⟨fun w => ⟨_, hν w⟩, fun w => ⟨_, h₁ w⟩, fun w => ⟨_, h₂ w⟩, ⟨_, hq⟩⟩,
    fun w => (hν w).limUnder_eq, fun w => (h₁ w).limUnder_eq, fun w => (h₂ w).limUnder_eq,
    hq.limUnder_eq, ?_⟩
  have hs : (P.sqrtDisc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.sqrtDisc_pos.ne'
  change (limUnder atTop fun L => ((finiteLocalValues c L (U L)).grad 1).2) = 0
  rw [(h₂ 1).limUnder_eq]
  simp only [z, scalarRatio, Units.val_one, Int.cast_one, mul_one]
  rw [div_mul_cancel₀ _ hs, add_neg_cancel, zero_div]

end TiltedIsing.Impl.Reference
