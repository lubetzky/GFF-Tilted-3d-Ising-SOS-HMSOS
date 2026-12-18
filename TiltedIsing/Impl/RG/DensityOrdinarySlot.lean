-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledExteriorAdaptedForms
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDatumMajorant
import TiltedIsing.Impl.RG.JetKernelOneStepWickAnchor

/-! # Ordinary child tests and absolute Wick majorants for the marked column -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory

/-- The ordinary action equality determines the unfactored Wick test
when any one occurrence supplies a summable anchor. -/
theorem sourceRGAction_fullLowPairing_of_summable_occurrence
    (D : AdaptedInfraredCutoffData) (j : ℕ) {K L : JetKernel D.shell.p}
    (hAct : (sourceRGActionSetoid D j).r K L) {κ ρ : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hK : K.FiniteAt κ ρ (infraredScale D.shell j))
    (hL : L.FiniteAt κ ρ (infraredScale D.shell j))
    {n : ℕ} {R : ℝ} (φ : JetLowFamily R (n + 2))
    (hφ : ∀ i b, ∀ᵐ q ∂(φ i b).spectralMeasure, q ∈ jetAdaptedLowRegion D j)
    (p : Fin (n + 2)) (hp : ∀ a, Summable (fun x => ‖φ.jetValue p a x‖)) :
    (∑ α, ∑' x, K.value (n + 2) α x * ∏ l, φ.jetValue l (α l) (x l)) =
      ∑ α, ∑' x, L.value (n + 2) α x * ∏ l, φ.jetValue l (α l) (x l) := by
  classical
  let σ := Equiv.swap (0 : Fin (n + 2)) p
  let ψ : JetLowFamily (jetEnlargedSamplingRadius D j) (n + 2) := fun i a =>
    { spectralMeasure := (φ (σ i) a).spectralMeasure
      finite := (φ (σ i) a).finite
      density := (φ (σ i) a).density
      density_integrable := (φ (σ i) a).density_integrable
      support := (hφ (σ i) a).mono fun q hq => by
        simpa only [Metric.mem_closedBall, dist_zero_right] using
          jetAdaptedLowRegion_subset_enlargedBall D j hq }
  have hv (i : Fin (n + 2)) (α : JetLeg) (x : ℤ × ℤ) :
      ψ.jetValue i α x = φ.jetValue (σ i) α x := by
    let r := jetEnlargedSamplingRadius D j
    have hfun : (ψ i α.1).weaken (le_max_right R r) =
        (φ (σ i) α.1).weaken (le_max_left R r) := by rfl
    have h := congrArg (fun f : JetLowFunction (max R r) α.1 =>
      (f.jet α.2).value (jetShellSite x)) hfun
    simpa only [JetLowFamily.jetValue, jetShellSite, JetLowFunction.weaken_jet_value] using h
  have hψ : ψ.SummableFirst := by
    intro a
    simpa only [hv, σ, Equiv.swap_apply_left] using hp a
  have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
  have h := (sourceRGAction_lowEquivalentOn_of_finiteAt D j hAct hK hL hκ hρ hs)
    n ψ hψ (fun i a => hφ (σ i) a)
  have hv' (i : Fin (n + 2)) (a : JetLeg) (x : ℤ × ℤ) :
      JetLowFamily.jetValue (fun l => φ (σ l)) i a x = φ.jetValue (σ i) a x := rfl
  have h' : K.lowForm n (fun i => φ (σ i)) = L.lowForm n (fun i => φ (σ i)) := by
    simpa only [JetKernel.lowForm, hv, hv'] using h
  rw [K.lowForm_permute, L.lowForm_permute] at h'
  have he := mul_left_cancel₀ (by exact_mod_cast (Equiv.Perm.sign σ).ne_zero :
    (Equiv.Perm.sign σ : ℂ) ≠ 0) h'
  unfold JetKernel.lowForm at he
  exact mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) he

/-- Every ordinary child can use its own finite kernel in the absolute
Wick majorant. The marked child still supplies the summed anchor. -/
theorem sourceRGRawCompleteMajorant_of_finiteAt_children_and_markedDiscMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ ρ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs : s ≤ 1) (hρ : 0 < ρ)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (V : Fin (r + 1) → JetKernel p) (hV : ∀ i, i ≠ root → (V i).FiniteAt κ ρ s)
    (U : SourceRGRawKernel)
    (hU : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖U i.1 i.2.1 i.2.2‖)
    (T : ℝ) (hT : 0 ≤ T) :
    Summable (jetKernelOneStepCompleteMajorant d.family g.value
      (sourceRGRawMaskedInput d.family d.mask (Function.update (fun i => (V i).value) root U))
      T (fun _ _ => 1)) := by
  let a : GaussianOccurrenceFamily (Fin (r + 1)) (d.pairs + d.pairs + d.external) := d.family
  let pivot (i : Fin (r + 1)) : Fin (a.words i).length := Fin.cast (d.length i).symm 0
  let A := sourceRGRawMaskedInput a d.mask (Function.update (fun i => (V i).value) root U)
  let K (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
      (x : Fin (a.words i).length → ℤ × ℤ) :=
    Function.update (fun i => (V i).value) root U i (a.words i).length α x
  have hAK i α x : ‖A i α x‖ ≤ ‖K i α x‖ := by
    unfold A sourceRGRawMaskedInput
    split
    · rfl
    · exact (norm_zero).trans_le (norm_nonneg _)
  refine sourceRGCompleteMajorant_summable_of_dominatedEndpoints G hs a A K hAK root pivot
    ?_ ?_ ?_ T hT
  · intro i hi α x t
    simp only [K, Function.update_of_ne hi, (V i).norm_translate]
  · intro i hi
    have hn : 2 ≤ (a.words i).length := by
      change 2 ≤ (d.family.words i).length
      rw [d.length]
      omega
    simpa only [K, Function.update_of_ne hi] using
      sourceRGRawOrdinary_pinnedMass_of_finiteAt (hV i hi) hρ G.scale_pos hs _ hn (pivot i)
  · simpa only [K, Function.update_self] using
      sourceRGRawFixedDegree_anchoredMass_of_discMass hρ G.scale_pos hs U hU (a.words root).length

end TiltedIsing.Impl.RG
