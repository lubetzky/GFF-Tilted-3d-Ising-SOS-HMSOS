-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTrimming
public import TiltedIsing.Impl.RG.JetKernelReadoutVanishing
import Mathlib.Tactic

/-!
# Exact annihilation of local endpoints by jet trimming
 Every local coefficient
has low derivative order and on-site support. The retained summand is
therefore zero, and every Taylor monomial vanishes before sampling.
The readout convention remains the source's symbol derivative, with
white-leg coefficient +i v in Loc.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The unchanged-sector selection commutes with addition. -/
theorem JetKernel.retainIrrelevant_add {p : Fin 2 → ℝ × ℝ}
    (K L : JetKernel p) :
    (K.add L).retainIrrelevant = K.retainIrrelevant.add L.retainIrrelevant := by
  apply JetKernel.ext_value
  funext n a x
  change (if jetIrrelevantWord a then _ + _ else 0) =
    (if jetIrrelevantWord a then _ else 0) + (if jetIrrelevantWord a then _ else 0)
  split_ifs <;> simp

/-- The unchanged-sector selection commutes with finite endpoint sums. -/
theorem JetKernel.retainIrrelevant_finSum {p : Fin 2 → ℝ × ℝ}
    {ι : Type*} [Fintype ι] (K : ι → JetKernel p) :
    (JetKernel.finSum K).retainIrrelevant =
      JetKernel.finSum (fun i => (K i).retainIrrelevant) := by
  apply JetKernel.ext_value
  funext n a x
  change (if jetIrrelevantWord a then ∑ i, (K i).value n a x else 0) =
    ∑ i, if jetIrrelevantWord a then (K i).value n a x else 0
  split_ifs <;> simp

/-- An on-site canonical word of relevant or marginal derivative
order has no retained irrelevant coefficient. -/
theorem JetKernel.retainIrrelevant_onsite_eq_zero (p : Fin 2 → ℝ × ℝ)
    (d : ℕ) (hd : 2 ≤ d) (he : Even d) (b : Fin d → JetLeg)
    (hb : InfraredBalancedLabels (fun i => (b i).1))
    (hm : jetWordMomentum p b = 0) (c : ℂ) (hl : ¬ jetIrrelevantWord b) :
    (JetKernel.onsite p d hd he b hb hm c).retainIrrelevant = JetKernel.zero p := by
  apply JetKernel.ext_value
  funext n a x
  change (if jetIrrelevantWord a then _ else 0) = 0
  split_ifs with ha
  · by_cases hn : n = d
    · subst n
      have hz : jetWordDelta b a = 0 := by
        by_contra h
        obtain ⟨π, hp⟩ := jetWordDelta_nonzero b a h
        have hh := (jetIrrelevantWord_comp a π).mpr ha
        rw [hp] at hh
        exact hl hh
      simp [JetKernel.onsite, hz]
    · simp [JetKernel.onsite, hn]
  · rfl

/-- The retained summand of every source local endpoint is zero. -/
theorem JetKernel.localize_retainIrrelevant_eq_zero (p : Fin 2 → ℝ × ℝ)
    (s : ℝ) (l : JetLocalCoefficients) :
    (JetKernel.localize p s l).retainIrrelevant = JetKernel.zero p := by
  have hq (w : Fin 2) (m : JetMultiIndex) (c : ℂ) (hm : m.order < 2) :
      (jetLocalQuadratic p w m c).retainIrrelevant = JetKernel.zero p := by
    apply JetKernel.retainIrrelevant_onsite_eq_zero
    intro h
    have hh := h.2.1 rfl
    have he : jetWordOrder (jetQuadraticWord w m) = m.order := by
      simp [jetWordOrder, jetQuadraticWord, Fin.sum_univ_two,
        JetMultiIndex.order, JetMultiIndex.zero]
    rw [he] at hh
    omega
  have h4 (c : ℂ) : (jetLocalQuartic p c).retainIrrelevant = JetKernel.zero p := by
    apply JetKernel.retainIrrelevant_onsite_eq_zero
    intro h
    have hh := h.2.2 rfl
    simp [jetWordOrder, jetQuarticWord, JetMultiIndex.order, JetMultiIndex.zero] at hh
  have hz : JetMultiIndex.zero.order < 2 := by
    norm_num [JetMultiIndex.order, JetMultiIndex.zero]
  have he (e : Fin 2) : (JetMultiIndex.unit e).order < 2 := by
    fin_cases e <;> norm_num [JetMultiIndex.order, JetMultiIndex.unit]
  simp only [JetKernel.localize, JetKernel.retainIrrelevant_add,
    JetKernel.retainIrrelevant_finSum, hq _ _ _ hz, hq _ _ _ (he _), h4]
  apply JetKernel.ext_value
  funext n a x
  simp [JetKernel.add, JetKernel.finSum, JetKernel.zero]

/-- All relative Taylor coefficients of on-site inputs vanish. -/
theorem JetKernel.IsOnsite.trimRelativeCoefficients_eq_zero
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} (hK : K.IsOnsite)
    (D : InfraredShellData) (k n : ℕ) (a : Fin (n + 1) → JetLeg)
    (x : RGAnchoredPositionTuple n) : K.trimRelativeCoefficients D k n a x = 0 := by
  rcases n with _ | _ | _ | _ | n <;> simp only [trimRelativeCoefficients]
  all_goals simp [hK.quadraticTrimCoefficient_eq_zero, hK.quarticTrimCoefficient_eq_zero]

/-- R composed with Loc is exactly zero as a full
jet kernel, without an equivalence quotient or norm estimate. -/
theorem JetKernel.trim_localize (p : Fin 2 → ℝ × ℝ) (s : ℝ)
    (l : JetLocalCoefficients) (D : InfraredShellData) (k : ℕ) :
    (JetKernel.localize p s l).trim D k = JetKernel.zero p := by
  unfold JetKernel.trim
  rw [JetKernel.localize_retainIrrelevant_eq_zero,
    JetKernel.ofRelative_eq_zero p _
      ((JetKernel.localize_isOnsite p s l).trimRelativeCoefficients_eq_zero D k)]
  apply JetKernel.ext_value
  funext n a x
  exact add_zero (0 : ℂ)

/-- The source readout of a finite trimmed output is zero, since the
constructed map has irrelevant image. -/
theorem JetKernel.trim_localReadout_eq_zero_of_finiteAt
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (D : InfraredShellData) (k : ℕ)
    {κ ρ s : ℝ} (hK : (K.trim D k).FiniteAt κ ρ s)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s) (t : ℝ) :
    (K.trim D k).localReadout t = ⟨0, 0, 0⟩ :=
  (K.trim_isIrrelevant D k).localReadout_eq_zero hK hκ hρ hs t

end TiltedIsing.Impl.RG
