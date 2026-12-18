-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceCenteredLocalReadout
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceWickProjection
import Mathlib.Tactic

/-! # Absolute sums for replacing the marked child on a sampled shell -/

public section

namespace TiltedIsing.Impl.RG

/-- At one complete degree the anchored disc mass supplies the marked
absolute position sum. The scale and degree factors lost here can
depend on that degree, since the uniform arity sums retain the full
disc weight. -/
theorem sourceRGRawFixedDegree_anchoredMass_of_discMass
    {κ ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) (hs₁ : s ≤ 1)
    (U : SourceRGRawKernel)
    (hU : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖U i.1 i.2.1 i.2.2‖)
    (n : ℕ) :
    Summable (fun y : Fin n → JetLeg × (ℤ × ℤ) =>
      sourceAnchoredAreaWeight κ s 0 (fun l => (y l).2) *
        ‖U n (fun l => (y l).1) (fun l => (y l).2)‖) := by
  let Y := Fin n → JetLeg × (ℤ × ℤ)
  let pack (y : Y) : HmsosSampledSourceCoefficient :=
    ⟨n, (fun l => (y l).1), (fun l => (y l).2)⟩
  have hpack : Function.Injective pack := by
    intro y z h
    have he := eq_of_heq (Sigma.mk.inj h).2
    exact funext fun l => Prod.ext (congrFun (congrArg Prod.fst he) l)
      (congrFun (congrArg Prod.snd he) l)
  let q := Finset.univ.sup (jetWordOrder (n := n))
  let b := (ρ * Real.sqrt s) ^ n / (n.factorial : ℝ)
  have hb : 0 < b := by dsimp only [b]; positivity
  have hC : 0 < b * s ^ q := mul_pos hb (pow_pos hs _)
  let F (y : Y) := sourceAnchoredAreaWeight κ s 0 (fun l => (y l).2) *
    ‖U n (fun l => (y l).1) (fun l => (y l).2)‖
  have hF (y : Y) : 0 ≤ F y := by unfold F sourceAnchoredAreaWeight jetPositionWeight; positivity
  have h := (hU.comp_injective hpack).div_const (b * s ^ q)
  refine h.of_nonneg_of_le hF (fun y => (le_div_iff₀ hC).mpr ?_)
  let β : Fin n → JetLeg := fun l => (y l).1
  have hq : jetWordOrder β ≤ q := Finset.le_sup (f := jetWordOrder) (Finset.mem_univ β)
  have hscale : s ^ q ≤ s ^ jetWordOrder β := pow_le_pow_of_le_one hs.le hs₁ hq
  calc
    _ = (b * s ^ q) * F y := mul_comm _ _
    _ ≤ (b * s ^ jetWordOrder β) * F y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale hb.le) (hF y)
    _ = hmsosSampledSourceDiscWeight κ ρ s 0 (pack y) * ‖U (pack y).1 (pack y).2.1 (pack y).2.2‖ := by
      simp only [b, β, F, pack, hmsosSampledSourceDiscWeight]
      ring

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary endpoint and an anchored marked endpoint supply
the complete Wick majorant needed for a single signed replacement.
This works at every fixed retained color datum and for every
nonnegative loop radius (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawCompleteMajorant_of_ordinaryFiniteAt_and_markedDiscMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ ρ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs₁ : s ≤ 1) (hρ : 0 < ρ)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (V : JetKernel p) (hV : V.FiniteAt κ ρ s)
    (U : SourceRGRawKernel)
    (hU : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖U i.1 i.2.1 i.2.2‖)
    (T : ℝ) (hT : 0 ≤ T) :
    Summable (jetKernelOneStepCompleteMajorant d.family g.value
      (sourceRGRawMaskedInput d.family d.mask (Function.update (fun _ => V.value) root U))
      T (fun _ _ => 1)) := by
  let a : GaussianOccurrenceFamily (Fin (r + 1)) (d.pairs + d.pairs + d.external) := d.family
  let pivot (i : Fin (r + 1)) : Fin (a.words i).length := Fin.cast (d.length i).symm 0
  let A := sourceRGRawMaskedInput a d.mask (Function.update (fun _ => V.value) root U)
  let K (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
      (x : Fin (a.words i).length → ℤ × ℤ) :=
    Function.update (fun _ => V.value) root U i (a.words i).length α x
  have hAK i α x : ‖A i α x‖ ≤ ‖K i α x‖ := by
    unfold A sourceRGRawMaskedInput
    split
    · rfl
    · exact (norm_zero).trans_le (norm_nonneg _)
  refine sourceRGCompleteMajorant_summable_of_dominatedEndpoints G hs₁ a A K hAK root pivot ?_ ?_ ?_ T hT
  · intro i hi α x t
    simp only [K, Function.update_of_ne hi, V.norm_translate]
  · intro i hi
    have hn : 2 ≤ (a.words i).length := by rw [d.length]; omega
    simpa only [K, Function.update_of_ne hi] using
      sourceRGRawOrdinary_pinnedMass_of_finiteAt hV hρ G.scale_pos hs₁ _ hn (pivot i)
  · simpa only [K, Function.update_self] using
      sourceRGRawFixedDegree_anchoredMass_of_discMass hρ G.scale_pos hs₁ U hU (a.words root).length

end TiltedIsing.Impl.RG
