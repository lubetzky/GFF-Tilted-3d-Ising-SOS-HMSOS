-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceReciprocalTests
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridMomentum
import Mathlib.Tactic

/-! # Tests on the actual shifted flavor grids -/

public section

namespace TiltedIsing.Impl.RG

open Filter
open scoped BigOperators Topology

private theorem eq_of_reciprocal_sub_of_brillouin {q r : ℝ × ℝ}
    (hq : ‖q‖ < Real.pi) (hr : ‖r‖ ≤ Real.pi)
    (h : InfraredReciprocalMomentum (q - r)) : q = r := by
  have hsep (a b : ℝ) (m : ℤ) (ha : |a| < Real.pi) (hb : |b| ≤ Real.pi)
      (he : a - b = 2 * Real.pi * (m : ℝ)) : a = b := by
    by_cases hm : m = 0
    · simp only [hm, Int.cast_zero, mul_zero, sub_eq_zero] at he
      exact he
    · have hm' : (1 : ℝ) ≤ |(m : ℝ)| := by
        exact_mod_cast (Int.add_one_le_iff.mpr (abs_pos.mpr hm) : (1 : ℤ) ≤ |m|)
      have hs : 2 * Real.pi ≤ |a - b| := by
        rw [he, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        exact le_mul_of_one_le_right (by positivity) hm'
      have ht : |a - b| ≤ |a| + |b| := by simpa using abs_sub_le a 0 b
      linarith
  simp only [Prod.norm_def, Real.norm_eq_abs, max_lt_iff, max_le_iff] at hq hr
  obtain ⟨m, n, he⟩ := h
  exact Prod.ext (hsep q.1 r.1 m hq.1 hr.1 (congrArg Prod.fst he))
    (hsep q.2 r.2 n hq.2 hr.2 (congrArg Prod.snd he))

/-- The principal flavor-grid momentum equals the physical shifted
grid lift measured from its Fermi point whenever that lift lies in
the open Brillouin square (§5.4.1 [`sec:infrared-scales`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem finiteVolumeBBFGridMomentum_eq_physical_lift_of_norm_lt
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (w : Fin 2) (χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) (m : ℤ × ℤ) :
    let q := infraredCharacterMomentum (infraredShiftedCharacter Γ θ χ) +
      coefficientRgBrillouinShift m - p w
    ‖q‖ < Real.pi →
    finiteVolumeBBFGridMomentum Γ (finiteVolumeBBFFlavorTwist p θ) (w, χ) = q := by
  intro q hq
  let r := finiteVolumeBBFGridMomentum Γ (finiteVolumeBBFFlavorTwist p θ) (w, χ)
  have hr : ‖r‖ ≤ Real.pi := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
    exact infraredCharacterMomentum_mem _
  symm
  refine eq_of_reciprocal_sub_of_brillouin hq hr ((finiteVolumeBBFGrid_reciprocal_iff _).2 ?_)
  intro x
  let wave (k : ℝ × ℝ) := Complex.exp (Complex.I * (momentumPairing k (x.1, x.2) : ℂ))
  have hwadd (a b : ℝ × ℝ) : wave (a + b) = wave a * wave b := by
    have he : momentumPairing (a + b) (x.1, x.2) =
        momentumPairing a (x.1, x.2) + momentumPairing b (x.1, x.2) := by
      simp only [momentumPairing, Prod.fst_add, Prod.snd_add]
      ring
    simp only [wave, he, Complex.ofReal_add, mul_add, Complex.exp_add]
  have hrec : wave (coefficientRgBrillouinShift m) = 1 :=
    infraredReciprocal_character_eq_one ⟨m.1, m.2, rfl⟩ x
  have hpq : p w + q = infraredCharacterMomentum (infraredShiftedCharacter Γ θ χ) +
      coefficientRgBrillouinShift m := by unfold q; abel
  have heq : wave (p w + q) = wave (p w + r) := by
    rw [hpq, hwadd, hrec, mul_one]
    exact (infraredShiftedCharacter_planeWave Γ θ hθ χ x).trans
      (finiteVolumeBBFGrid_physical_planeWave Γ p θ hθ w χ x).symm
  have hsame : wave q = wave r := by
    rw [hwadd, hwadd] at heq
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) heq
  change wave (q - r) = 1
  have he : wave (q - r) * wave r = 1 * wave r := by
    rw [← hwadd, sub_add_cancel, one_mul, hsame]
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) he

/-- Each strictly interior reciprocal test with distinct labeled legs
has tests of the same field degree in the actual BBF finite generators.
The representatives converge jointly and preserve reciprocal momentum
and the adapted support along each bounded-shape cofinal sequence
(§5.4.1 [`sec:infrared-scales`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem coefficientRgActualGridTests_of_cofinal
    {ι : Type*} {l : Filter ι} (T : ι → RGTorusShape)
    [∀ v, Fintype ((ℤ × ℤ) ⧸ rgPeriodLattice (T v).basis)]
    {C : ℝ} (hC : 0 < C) (hshape : ∀ v, rgTorusShapeNorm (T v) ≤ C)
    (hscale : Tendsto (fun v => ((T v).scale : ℝ)) l atTop)
    (θ : ι → AddChar (ℤ × ℤ) ℂ) (hθ : ∀ v x, ‖θ v x‖ = 1)
    (D : AdaptedInfraredCutoffData) (j : ℕ) {n : ℕ} (α : Fin (n + 1) → Fin 4)
    (hbal : InfraredBalancedLabels α) (q : Fin (n + 1) → ℝ × ℝ)
    (hrec : InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta D.shell.p α q i))
    (hinside : ∀ i, momentumNorm (D.A (q i)) < 2 * infraredScale D.shell j)
    (hchart : ∀ i, ‖q i‖ < Real.pi)
    (hdistinct : Function.Injective (fun i => (α i, q i))) :
    ∃ χ : (v : ι) → Fin (n + 1) → AddChar ((ℤ × ℤ) ⧸ rgPeriodLattice (T v).basis) ℂ,
      let qg (v : ι) (i : Fin (n + 1)) := finiteVolumeBBFGridMomentum
        (rgPeriodLattice (T v).basis) (finiteVolumeBBFFlavorTwist D.shell.p (θ v))
        (infraredLabelFlavor (α i), χ v i)
      Tendsto qg l (𝓝 q) ∧
      ∀ᶠ v in l,
        ((∑ i, infraredPhysicalMomenta D.shell.p α (qg v) i) =
          ∑ i, infraredPhysicalMomenta D.shell.p α q i) ∧
        (∀ i, momentumNorm (D.A (qg v i)) < 2 * infraredScale D.shell j) ∧
        Function.Injective (fun i => (α i, χ v i)) := by
  obtain ⟨χ, wind, hlim, hsum, hins⟩ :=
    coefficientRgReciprocalWord_tendsto_of_cofinal T hC hshape hscale θ hθ D j α hbal q hrec hinside
  let q' (v : ι) (i : Fin (n + 1)) :=
    infraredCharacterMomentum
      (infraredShiftedCharacter (rgPeriodLattice (T v).basis) (θ v) (χ v i)) +
      coefficientRgBrillouinShift (wind v i) - D.shell.p (infraredLabelFlavor (α i))
  have hlt : ∀ᶠ v in l, ∀ i, ‖q' v i‖ < Real.pi := by
    apply Filter.eventually_all.mpr
    intro i
    exact ((tendsto_pi_nhds.mp hlim i).norm.eventually_lt tendsto_const_nhds (hchart i))
  refine ⟨χ, ?_⟩
  intro qg
  have heq : q' =ᶠ[l] qg := hlt.mono fun v hv => funext fun i =>
    (finiteVolumeBBFGridMomentum_eq_physical_lift_of_norm_lt (rgPeriodLattice (T v).basis)
      D.shell.p (θ v) (hθ v) (infraredLabelFlavor (α i)) (χ v i) (wind v i) (hv i)).symm
  have hg := hlim.congr' heq
  refine ⟨hg, ?_⟩
  have hsep : ∀ᶠ v in l, ∀ i k, i ≠ k → α i = α k → qg v i ≠ qg v k := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro k
    by_cases h : i ≠ k ∧ α i = α k
    · have hn : q i - q k ≠ 0 := fun hh =>
        h.1 (hdistinct (Prod.ext h.2 (sub_eq_zero.mp hh)))
      have ht := (tendsto_pi_nhds.mp hg i).sub (tendsto_pi_nhds.mp hg k)
      have he : ∀ᶠ v in l, qg v i - qg v k ≠ 0 :=
        ht.eventually (continuous_id.continuousAt.eventually_ne hn)
      exact he.mono fun v hv _ _ he' => hv (sub_eq_zero.mpr he')
    · exact Eventually.of_forall fun v hne ha => (h ⟨hne, ha⟩).elim
  filter_upwards [heq, hins, hsep] with v hv ha hs
  refine ⟨hv ▸ hsum v, hv ▸ ha, ?_⟩
  intro i k hik
  by_contra hn
  have hα : α i = α k := congrArg Prod.fst hik
  have hc : χ v i = χ v k := congrArg Prod.snd hik
  apply hs i k hn hα
  change finiteVolumeBBFGridMomentum _ _ (infraredLabelFlavor (α i), χ v i) =
    finiteVolumeBBFGridMomentum _ _ (infraredLabelFlavor (α k), χ v k)
  rw [hα, hc]

end TiltedIsing.Impl.RG
