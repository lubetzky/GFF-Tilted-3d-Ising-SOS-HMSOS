-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickExactSupport
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourceFlow
public import TiltedIsing.Impl.RG.JetKernelOneStepF54Sampling
import TiltedIsing.Impl.RG.JetKernelClassOperations
import TiltedIsing.Impl.RG.JetKernelPairingEquivalence
import TiltedIsing.Impl.RG.JetKernelLocalNorm
import TiltedIsing.Impl.RG.JetKernelTreeNormedAlgebra
import Mathlib.Tactic

/-! # Exact reciprocal support after the reference Taylor subtraction -/

public section

namespace TiltedIsing.Impl.RG

/-- Conservation on a carrier is inherited on every smaller carrier. -/
theorem JetKernel.ExactMomentumSupport.mono
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {R R' : ℝ}
    (hK : K.ExactMomentumSupport R) (hR : R' ≤ R) :
    K.ExactMomentumSupport R' := by
  intro n α q hq hne
  exact hK n α q ⟨fun i => (hq.1 i).trans hR, hq.2⟩ hne

/-- Field normalization changes only the magnitude of a symbol in each
degree and preserves its exact physical momentum support. -/
theorem JetKernel.ExactMomentumSupport.normalize
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {R : ℝ}
    (hK : K.ExactMomentumSupport R) (ζ : ℂ) :
    (K.normalize ζ).ExactMomentumSupport R := by
  intro n α q hq hne
  exact hK n α q hq (fun hzero => hne (by rw [K.symbol_normalize, hzero, mul_zero]))

/-- Adding finite weighted kernels preserves exact momentum support on
their common carrier. -/
theorem JetKernel.ExactMomentumSupport.add
    {p : Fin 2 → ℝ × ℝ} {K L : JetKernel p} {R κ ρ s : ℝ}
    (hK : K.ExactMomentumSupport R) (hL : L.ExactMomentumSupport R)
    (hKF : K.FiniteAt κ ρ s) (hLF : L.FiniteAt κ ρ s)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) :
    (K.add L).ExactMomentumSupport R := by
  intro n α q hq hne
  cases n with
  | zero =>
    exact (hne ((K.add L).symbol_eq_zero_of_not_supported 0 α q (by
      intro h
      have := h.1
      omega))).elim
  | succ n =>
    by_contra hn
    have hK₀ : K.symbol (n + 1) α q = 0 := by
      by_contra h
      exact hn (hK (n + 1) α q hq h)
    have hL₀ : L.symbol (n + 1) α q = 0 := by
      by_contra h
      exact hn (hL (n + 1) α q hq h)
    exact hne (by rw [hKF.symbol_add hLF hκ hρ hs, hK₀, hL₀, add_zero])

/-- The actual literal Taylor subtraction preserves exact physical
momentum support. The localized counterterm obeys the small-degree
support bound independently of its Taylor coefficients. -/
theorem JetKernel.ExactMomentumSupport.sourceRGRemainder
    (D : AdaptedInfraredCutoffData) (j : ℕ) {K : JetKernel D.shell.p}
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hF : K.FiniteAt κ ρ (infraredScale D.shell j))
    (hK : K.ExactMomentumSupport (jetEnlargedSamplingRadius D j)) :
    (sourceRGRemainder (infraredScale D.shell j) K).ExactMomentumSupport
      (jetEnlargedSamplingRadius D j) := by
  let s := infraredScale D.shell j
  let L := JetKernel.localize D.shell.p s (K.localReadout s)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hL := JetKernel.localize_exactMomentumSupport D j s (K.localReadout s)
  have hneg : (L.smul (-1)).ExactMomentumSupport (jetEnlargedSamplingRadius D j) := by
    intro n α q hq hne
    exact hL n α q hq (fun hzero => hne (by rw [L.symbol_smul, hzero, mul_zero]))
  exact hK.add hneg hF ((JetKernel.localize_finiteAt D.shell.p κ ρ s _).smul (-1))
    hκ hρ hs

/-- The actual subtraction preserves exact physical momentum
support, including on the boundary of the closed sampling plateau.
The form comparison identifies the same complete ordered symbols
using the separation margin (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem JetKernel.ExactMomentumSupport.sampledTrim_of_finiteAt
    (D : AdaptedInfraredCutoffData) (j : ℕ) {K : JetKernel D.shell.p}
    {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (hF : K.FiniteAt κ ρ (infraredScale D.shell j))
    (hK : K.ExactMomentumSupport (jetEnlargedSamplingRadius D j)) :
    let _ : JetSamplingKernel := jetF54SamplingKernel D
    (K.trim D.shell j).FiniteAt κ ρ (infraredScale D.shell j) →
    (K.trim D.shell j).ExactMomentumSupport (jetEnlargedSamplingRadius D j) := by
  intro sampling htrim
  let _ : JetSamplingKernel := sampling
  let s := infraredScale D.shell j
  let a := jetEnlargedSamplingRadius D j
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ha := jetEnlargedSamplingRadius_valid_of_adaptedCutoff D j
  have haπ : a < Real.pi / 2 := by change jetEnlargedSamplingRadius D j < Real.pi / 2; linarith [ha.2]
  let W : RenormalizedQuasiparticleInteraction :=
    { lattice := ⟨fun _ _ _ => 0, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => by simp,
        fun _ _ _ => by simp⟩
      balanced := fun _ _ _ _ => rfl
      fermiPoint := D.shell.p
      radius := a
      radius_pos := ha.1
      separated := by
        intro u v huv
        fin_cases u <;> fin_cases v
        · exact (huv rfl).elim
        · exact jetEnlargedSamplingRadius_separated D j
        · rw [momentumTorusDistance_comm]
          exact jetEnlargedSamplingRadius_separated D j
        · exact (huv rfl).elim }
  have hrem : (TiltedIsing.Impl.RG.sourceRGRemainder s K).FiniteAt κ ρ s :=
    hF.add ((JetKernel.localize_finiteAt D.shell.p κ ρ s _).smul (-1)) hs.le
  have hcomp : (K.trim D.shell j).LowEquivalent a (TiltedIsing.Impl.RG.sourceRGRemainder s K) :=
    jetF54_trim_subtraction D j W hF hκ hρ hs le_rfl
  have hsym := hcomp.symbolEquivalent_of_finiteAt W haπ htrim hrem hκ.le hρ hs
  exact hsym.exactMomentumSupport_iff.mpr (hK.sourceRGRemainder D j hκ.le hρ hF)

/-- The next plateau lies strictly inside the current one. -/
theorem coefficientRgReferenceEnlargedSamplingRadius_succ_lt
    (D : AdaptedInfraredCutoffData) (j : ℕ) :
    jetEnlargedSamplingRadius D (j + 1) < jetEnlargedSamplingRadius D j := by
  unfold jetEnlargedSamplingRadius
  rw [infraredScale_succ]
  have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
  exact mul_lt_mul_of_pos_left (by linarith) (lt_of_lt_of_le zero_lt_one (le_max_left ..))

end TiltedIsing.Impl.RG
