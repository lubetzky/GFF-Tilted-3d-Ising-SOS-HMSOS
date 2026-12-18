-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletRegularSummation
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletTail
import TiltedIsing.Impl.RG.TorusFirstStepImageTorusReserve
import Mathlib.Tactic

/-! # The exceptional torus terms of the centered sampled scalar -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical ENNReal

/-- Spend half a stretched exponential rate to absorb a support
prefactor into the lower size cutoff. The selected rate itself is
independent of that support. -/
theorem hmsosSampledUVRate_absorb_of_size
    {b M N : ℝ} (hb : 0 < b) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hsize : (M / b) ^ 2 ≤ N) :
    M * Real.exp (-(2 * b) * Real.sqrt N) ≤ Real.exp (-b * Real.sqrt N) := by
  have hs : M / b ≤ Real.sqrt N :=
    (Real.le_sqrt (div_nonneg hM hb.le) hN).mpr hsize
  have hM' : M ≤ b * Real.sqrt N := by
    simpa only [mul_comm] using (div_le_iff₀ hb).mp hs
  have he : M ≤ Real.exp (b * Real.sqrt N) :=
    hM'.trans (by linarith [Real.add_one_le_exp (b * Real.sqrt N)])
  calc
    _ ≤ Real.exp (b * Real.sqrt N) * Real.exp (-(2 * b) * Real.sqrt N) :=
      mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The absolute exceptional torus row at the empty exterior index.
It uses the size reserve of the rooted torus series and charges each
nonvanishing centered source product to a physical source endpoint.
For a uniform bound on the reserved rooted mass the decay rate is
uniform in the twist and torus, and the support cost is absorbed into
the lower size cutoff. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVExceptionalTorus_le_of_saturatedRoots
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (P : PhysicalDispersionSetup) (E : Finset CoefficientRgEdge) (ρ η δ a : ℝ)
    (hη : 0 < η) (hδ : 0 ≤ δ) (ha : 0 < a)
    (hsize : (δ * (2 * (E.card : ℝ)) / (η * a)) ^ 2 ≤ (T.scale : ℝ)) :
    let S := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let X := QuotientHexVertex (rgPeriodLattice T.basis)
    ∀ (activity : TorusFirstTreesInput T S → ℝ≥0∞) (edge : X → X → ℝ≥0∞),
    (∀ x z, edge x z = edge z x) →
    (∀ x, firstTreePatternSeries torusFirstTreesInputSupport
      (fun p => ENNReal.ofReal (Real.exp (η * (torusFirstTreesInputSupport p).card)) * activity p)
      edge x ≤ ENNReal.ofReal δ) →
    (∀ (i : HmsosSampledUVTorusTuple T E),
      ENNReal.ofReal (‖hmsosSampledUVTupleSource i.2
        (torusFirstStepProjectSources T E (fun _ => (ρ : ℂ)))‖ *
        ‖hmsosSampledUVTupleCoefficient F β ξ T hT w y P i ∅‖) ≤
      firstTreePatternTupleWeight torusFirstTreesInputSupport activity edge i.2 /
        ((i.1 + 1).factorial : ℝ≥0∞)) →
    ∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ ρ →
      (∑' i : ↥((hmsosSampledUVRegularTorusSet T E a)ᶜ), ENNReal.ofReal
        ‖(hmsosSampledUVTupleSource i.val.2 (torusFirstStepProjectSources T E A) -
          hmsosSampledUVTupleSource i.val.2 0) *
          hmsosSampledUVTupleCoefficient F β ξ T hT w y P i.val ∅‖) ≤
        ENNReal.ofReal (Real.exp (-(η * a) * Real.sqrt (T.scale : ℝ))) := by
  intro S X activity edge hsymm hroot htuple A hA
  let q (e : CoefficientRgEdge) := rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e)
  let R (e : RGTorusEdgeOrbit T) := ∑ x : E, if q x.val = e then ρ else 0
  let Aₜ := torusFirstStepProjectSources T E A
  have hR (e : RGTorusEdgeOrbit T) : ‖Aₜ e‖ ≤ R e := by
    unfold Aₜ torusFirstStepProjectSources R
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    by_cases hx : q x.val = e
    · simpa [q, hx] using (norm_le_pi_norm A x).trans hA
    · simp [q, hx]
  have hprofile : (fun e => (R e : ℂ)) =
      torusFirstStepProjectSources T E (fun _ => (ρ : ℂ)) := by
    funext e
    unfold R torusFirstStepProjectSources
    push_cast
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : q x.val = e <;> simp_all [q]
  have hsupp (e : RGTorusEdgeOrbit T) (he : e ∉ S) : Aₜ e = 0 := by
    unfold Aₜ torusFirstStepProjectSources
    apply Finset.sum_eq_zero
    intro x _
    exact ite_eq_right (fun hx => he (Finset.mem_image.mpr ⟨x.val, x.property, hx⟩))
  let large := (hmsosSampledUVRegularTorusSet T E a)ᶜ
  have hlarge (i : HmsosSampledUVTorusTuple T E) (hi : i ∈ large) :
      2 * (a * (T.scale : ℝ)) ≤ ∑ v, ((torusFirstTreesInputSupport (i.2 v)).card : ℝ) := by
    apply torusFirstTrees_inputSupport_sum_ge_of_pattern i
    change ¬ (∀ v Q, i.2 v = Sum.inl Q → (rgTorusPatternSize Q : ℝ) < a * (T.scale : ℝ)) at hi
    push Not at hi
    exact hi
  have hmass := hmsosSampledUVMarkedSizeTail_le_of_rootedReserve F β ξ T hT w y P S R ∅
    activity edge hsymm η hη.le (ENNReal.ofReal δ) hroot
    (fun r p => by simpa only [hprofile] using htuple ⟨r,p⟩)
    (fun i => i ∈ large) (2 * (a * (T.scale : ℝ))) hlarge Aₜ hsupp hR
  let val (i : HmsosSampledUVTorusTuple T E) := ENNReal.ofReal
    ‖(hmsosSampledUVTupleSource i.2 Aₜ - hmsosSampledUVTupleSource i.2 0) *
      hmsosSampledUVTupleCoefficient F β ξ T hT w y P i ∅‖
  change (∑' i : large, val i.val) ≤ _
  let tail (i : HmsosSampledUVTorusTuple T E) := if i ∈ large then val i else 0
  have hrestrict : (∑' i : large, val i.val) ≤ ∑' i, tail i := by
    calc
      _ = ∑' i : large, tail i.val := tsum_congr fun i => (ite_eq_left i.property).symm
      _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective tail
  refine hrestrict.trans (le_trans ?_ (hmass.trans ?_))
  · apply le_of_eq
    apply tsum_congr
    intro i
    by_cases hi : i ∈ large <;> simp only [tail, val, ite_eq_left, hi]
  have hcard : (rgTorusEdgeFamilySupport S).card ≤ 2 * E.card := by
    calc
      (rgTorusEdgeFamilySupport S).card ≤ S.card * 2 :=
        Finset.card_biUnion_le_card_mul S _ 2 (fun e _ => Finset.card_le_two)
      _ ≤ E.card * 2 := Nat.mul_le_mul_right 2 Finset.card_image_le
      _ = 2 * E.card := Nat.mul_comm _ _
  have hN : 1 ≤ (T.scale : ℝ) := by exact_mod_cast T.scale.property
  have hsqrt : Real.sqrt (T.scale : ℝ) ≤ (T.scale : ℝ) :=
    (Real.sqrt_le_left (by positivity)).2 (by
      rw [pow_two]
      exact le_mul_of_one_le_left (by positivity) hN)
  let M := δ * (2 * (E.card : ℝ))
  have hM : 0 ≤ M := by dsimp [M]; positivity
  calc
    _ ≤ ENNReal.ofReal (Real.exp (-η * (2 * (a * (T.scale : ℝ)))) * M) := by
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul hδ]
      apply mul_le_mul_of_nonneg_left _ bot_le
      apply mul_le_mul_of_nonneg_left _ bot_le
      rw [show 2 * (E.card : ℝ) = ((2 * E.card : ℕ) : ℝ) by push_cast; rfl, ENNReal.ofReal_natCast]
      exact_mod_cast hcard
    _ ≤ ENNReal.ofReal (M * Real.exp (-(2 * (η * a)) * Real.sqrt (T.scale : ℝ))) := by
      apply ENNReal.ofReal_le_ofReal
      rw [mul_comm _ M]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM
      rw [show -η * (2 * (a * (T.scale : ℝ))) = -(2 * (η * a)) * (T.scale : ℝ) by ring]
      exact mul_le_mul_of_nonpos_left hsqrt (neg_nonpos.mpr (by positivity))
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (hmsosSampledUVRate_absorb_of_size (mul_pos hη ha) hM (by positivity) hsize)

end TiltedIsing.Impl.Transfer

end
