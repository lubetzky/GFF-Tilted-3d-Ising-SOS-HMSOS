-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVMarkedPlane
public import TiltedIsing.Impl.Reference.NativeUVWordReconstruction
import all TiltedIsing.Impl.Reference.SelectedUVStart
import Mathlib.Tactic

/-! # The aligned plane words of the actual native UV interaction -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem uvSignedWord_eq_of_cutoffLimits {X : Type*} [MeasurableSpace X]
    (U V : VectorMeasure X ℂ) (W : ℕ → VectorMeasure X ℂ)
    (hU : Tendsto (fun M => VectorMeasure.etvDist U (W M)) atTop (𝓝 0))
    (hV : Tendsto (fun M => VectorMeasure.etvDist V (W M)) atTop (𝓝 0)) :
    U = V := by
  have hlim := hU.add hV
  rw [add_zero] at hlim
  have hle : VectorMeasure.etvDist U V ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    exact Eventually.of_forall fun M => by
      simpa only [VectorMeasure.etvDist_comm (V) (W M)] using
        VectorMeasure.etvDist_triangle U (W M) V
  exact (VectorMeasure.etvDist_eq_zero_iff _ _).mp (le_antisymm hle bot_le)

/-- The marked torus words that reconstruct the actual UV interaction have
an aligned plane family on one common disc. The identification uses the
same signed cutoffs at each fixed period. -/
theorem selectedNativeUVInteraction_signedWords_and_plane
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 1 ≤ ρ) :
    ∃ κT κ d A : ℝ, 0 < κT ∧ 0 < κ ∧ 0 < d ∧ 0 < A ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
      g ∈ Metric.ball (0 : ℂ) d → ∀ w : ℤˣ,
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T (L : ℝ) := c/2*L
      let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
      ∃ (U : ℝ → ∀ l : NativeUVMarkedIndex, VectorMeasure ((Fin l.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ)
        (V : ∀ l : NativeUVMarkedIndex, VectorMeasure ((Fin l.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ),
        (∑' l, ENNReal.ofReal (ρ ^ l.1.val) *
          (∫⁻ x, referencePlanar_steinerWeight (2*κ) x ∂(V l).variation)) ≤ ENNReal.ofReal (A*‖g‖) ∧
        Tendsto (fun L => nativeJetFamilyMassAt (fun l : NativeUVMarkedIndex => l.1.val) (T L)
          κ ρ 1 1 (fun _ _ => []) (fun l => U L l - V l)) atTop (𝓝 0) ∧
        (∀ᶠ L : ℝ in atTop, ∀ [Fact (0 < T L)] [Fact (0 < (1 : ℝ)*T L)],
          ∃ H : Alg (irDim c L),
          NativeUVInteractionLimit (packet7C3Parameters D) packet7C3UVProfile packet7Gaussian
            g c L w H ∧
          nativeJetFamilyMass (fun l : NativeUVMarkedIndex => l.1.val) (T L) κT ρ 1 1
            (fun _ _ => []) (U L) ≤ ENNReal.ofReal (A*‖g‖) ∧
          ∀ u, HasSum (fun l => (basis _).coord u
            (nativeSuccessorPairedJetWord c L (T L) a l.2.2 (fun _ => []) (U L l)))
            ((basis _).coord u H)) := by
  let x := s.val / (4*(1+b*s.val))
  have hx : 0 < x := by unfold x; positivity [s.property, P.hb]
  let K := Icc x (1/2)
  have hK : K ⊆ Ioi 0 := fun _ h => hx.trans_le h.1
  obtain ⟨κ₀, d₀, C₀, hκ₀, hd₀, hC₀, hPlane⟩ :=
    nativeUV_markedPlaneComparison_on_compact K isCompact_Icc hK ρ hρ
  obtain ⟨κT, dT, CT, hκT, hdT, hCT, hRaw⟩ :=
    selectedNativeUVInteraction_signedWords_with_pinnedLimits_eventually P ρ (zero_lt_one.trans_le hρ)
  let A := max CT (C₀ * (s.val^2)⁻¹ * (x*s.val)⁻¹)
  refine ⟨κT, κ₀/2, min dT (s.val^2*d₀), A, hκT, half_pos hκ₀,
    lt_min hdT (by positivity [s.property]), hCT.trans_le (le_max_left ..), ?_⟩
  intro i g hg w D c T a
  let t := c/2
  let Q := packet7C3Parameters D
  let z := g / (Q.discriminant : ℂ)
  let q := ((t*Q.sqrtDisc : ℝ) : ℂ)⁻¹
  have ht : 0 < t := (packet7C3_selectedTopCarrier D).1
  have hw : t ∈ K := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  have hz : ‖z‖ ≤ d₀ :=
    (norm_selected_div_discriminant_le P i g).trans ((div_le_iff₀ (sq_pos_of_pos s.property)).mpr
      (((mem_ball_zero_iff.mp hg).le.trans (min_le_right dT (s.val^2*d₀))).trans_eq
        (mul_comm _ _)))
  let top : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  let χ : Fin 1 → Bool := fun _ => decide (w = 1)
  obtain ⟨F, hCut, hVol⟩ := hPlane ⟨t,hw⟩ top
  obtain ⟨V, hMassV, hCmp⟩ := hVol χ z q hz t ht
  let U (L : ℝ) := nativeUVMarkedMeasure z q
    (fun f hf β r => F ⟨max 1 (t*L), le_max_left _ _⟩ f hf χ β r)
  refine ⟨U, V, ?_, hCmp, ?_⟩
  · rw [show 2*(κ₀/2) = κ₀ by ring]
    refine hMassV.trans (ENNReal.ofReal_le_ofReal ?_)
    have hq : ‖q‖ ≤ (x*s.val)⁻¹ := by
      dsimp [q]
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (mul_pos ht Q.sqrtDisc_pos).le]
      exact (inv_le_inv₀ (mul_pos ht Q.sqrtDisc_pos) (mul_pos hx s.property)).mpr
        (mul_le_mul hw.1 (packet7C3SelectedChart_sqrtDisc_ge P i) s.property.le ht.le)
    calc
      C₀ * ‖z‖ * ‖q‖ ≤ C₀ * (‖g‖ / s.val^2) * (x*s.val)⁻¹ :=
        mul_le_mul (mul_le_mul_of_nonneg_left (norm_selected_div_discriminant_le P i g) hC₀.le)
          hq (norm_nonneg _) (by positivity [s.property])
      _ = (C₀ * (s.val^2)⁻¹ * (x*s.val)⁻¹) * ‖g‖ := by ring
      _ ≤ A * ‖g‖ := mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)
  · have hgT := Metric.ball_subset_ball (min_le_left dT (s.val^2*d₀)) hg
    filter_upwards [hRaw i g hgT w, (tendsto_id.const_mul_atTop ht).eventually (eventually_ge_atTop 1)]
      with L hRawL hL
    intro _ _
    change 1 ≤ t*L at hL
    obtain ⟨H, μ, hUV, hMass, _, hRead, B, hμ, hB⟩ := hRawL
    have he (f : ℕ) (hf : 2 ≤ f ∧ Even f) (β : Fin f → Bool × Bool) (r : ℕ) :
        B f hf β r = F ⟨t*L,hL⟩ f hf χ β r :=
      uvSignedWord_eq_of_cutoffLimits _ _ _ (hB f hf β r top) (hCut ⟨t*L,hL⟩ f hf χ β r)
    have hEq : μ = U L := by
      rw [hμ]
      funext l
      simp only [U, nativeUVMarkedMeasure, max_eq_right hL, he, z, q, t, Q, c, D]
    rw [← hEq]
    exact ⟨H, hUV, hMass.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))), hRead⟩

end TiltedIsing.Impl.Reference.Packet7R1
