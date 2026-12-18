-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardFixedPlaneRawShellInputMass
import all TiltedIsing.Impl.RG.WardFixedPlaneRawShellInputMass
import all TiltedIsing.Impl.RG.ReferencePlanarUniformComparison
import TiltedIsing.Impl.RG.ReferencePlanarQuotientSteiner
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusRootMovingLimit
import TiltedIsing.Impl.Reference.NativeUVInputC3ShellArityBound
import TiltedIsing.Impl.Reference.NativeUVInputC3TopInteriorShellBounds

/-! # The unwrapped planar input cap from native torus comparison -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.WardMerger.Raw

open TiltedIsing.Impl.Reference

/-- The absolute incoming mass of the actual source-free plane rows.
Odd and empty field degrees do not enter the positive-field shell. -/
@[expose] noncomputable def unwrappedPlaneInputMass
    (a : ℝ) (top : NativeUVC3TopDilation) (n h : ℕ) (κ F : ℝ) (r f : ℕ) : ℝ≥0∞ :=
  if hf : 2 ≤ f ∧ Even f then
    if 0 < r then ENNReal.ofReal (F^f) * ∑ β : Fin f → Bool × Bool,
      ∫⁻ x, referencePlanar_steinerWeight κ x ∂
        (nativeUVC3TopPlaneCoefficient (r := r) top a h n Fin.elim0 β
          (.inl ⟨0, by have hf₀ := hf.1; omega⟩)).variation
    else 0
  else 0

set_option backward.isDefEq.respectTransparency false in
/-- Signed-variation Fatou at each finite cutoff transfers the torus
cap to the actual unwrapped plane rows at the same spatial exponent. -/
theorem unwrappedPlaneInputMass_le_volumeCap
    (a : ℝ) (ha : 0 < a) (top : NativeUVC3TopDilation)
    (n h : ℕ) (hn : h ≤ n) (κ F : ℝ) (hk : 0 ≤ κ) (R B : ℝ≥0∞) (hR : R ≠ ⊤)
    (H : ∀ (S : ℝ) [Fact (0 < S)] (hs : 0 < S), 1 ≤ S →
      referenceUV_uvNormScale h * referenceUV_uvJointMass R 0
        (nativeUVC3TopSteinerInputMass S a hs ha top n h κ F) ≤ B) :
    referenceUV_uvNormScale h * (∑' r, ∑' f, R^r * unwrappedPlaneInputMass a top n h κ F r f) ≤ B := by
  classical
  let S (k : ℕ) := referencePlanar_side k
  let hs (k : ℕ) : 0 < S k := referencePlanar_side_pos k
  let X := unwrappedPlaneInputMass a top n h κ F
  let Y k r f :=
    letI : Fact (0 < S k) := ⟨hs k⟩
    nativeUVC3TopSteinerInputMass (S k) a (hs k) ha top n h κ F r 0 f
  have hXY (r f : ℕ) : X r f ≤ liminf (fun k => Y k r f) atTop := by
    by_cases hf : 2 ≤ f ∧ Even f
    swap
    · simp [X, unwrappedPlaneInputMass, hf]
    by_cases hr : 0 < r
    swap
    · simp [X, unwrappedPlaneInputMass, hf, hr]
    have hp : 0 < f := by omega
    let j : Fin f ⊕ Fin 0 := .inl ⟨0, by omega⟩
    letI : Nonempty (Fin f ⊕ Fin 0) := ⟨j⟩
    letI : Nonempty (Fin (r+0)) := ⟨⟨0, by omega⟩⟩
    let P β := nativeUVC3TopPlaneCoefficient (r := r) top a h n Fin.elim0 β j
    let U k β :=
      letI : Fact (0 < S k) := ⟨hs k⟩
      nativeUVC3TopCoefficient (S k) a (hs k) ha top h n r Fin.elim0 β j
    let Qt k β := ∫⁻ x, referencePlanar_torusSteinerWeight k κ x ∂(U k β).variation
    let Pt β := ∫⁻ x, referencePlanar_steinerWeight κ x ∂(P β).variation
    let z := ENNReal.ofReal (F^f)
    have hχ : (default : Fin 0 → Bool) = Fin.elim0 := Subsingleton.elim _ _
    have hX : X r f = z * ∑ β, Pt β := by
      simp only [X, unwrappedPlaneInputMass, dite_eq_left hf, ite_eq_left hr, Pt, P, z, j]
    have hY (k : ℕ) : Y k r f = z * ∑ β, Qt k β := by
      simp only [Y, nativeUVC3TopSteinerInputMass, dite_eq_left hf, Fintype.sum_unique,
        Qt, U, z, hχ, referencePlanar_firstSlot_eq f hf.1, j]
      rfl
    have hv (β : Fin f → Bool × Bool) :
        Tendsto (fun k => (P β - U k β).variation univ) atTop (𝓝 0) := by
      apply ENNReal.tendsto_nhds_zero.mpr
      intro d hd
      obtain ⟨L₀, H₀⟩ := nativeUVC3TopCoefficient_volume_on_interval (r := r)
        ha le_rfl top h n hn Fin.elim0 β j d hd
      filter_upwards [referencePlanar_side_tendsto.eventually_ge_atTop L₀] with k hk'
      letI : Fact (0 < S k) := ⟨hs k⟩
      exact (H₀ (S k) (hs k) hk' a ⟨le_rfl, le_rfl⟩).le
    rw [hX, show (fun k => Y k r f) = fun k => z * ∑ β, Qt k β from funext hY,
      ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
    refine mul_le_mul' le_rfl ((Finset.sum_le_sum fun β _ => ?_).trans
      (referencePlanar_fintypeSum_liminf_le _))
    exact referencePlanar_lintegral_variation_le_liminf _ (P β) (hv β) _
      (referencePlanar_steinerWeight_measurable κ) _ _ boxes_measurableSet boxes_mono boxes_cover
      (referencePlanar_steinerWeight_bdd κ) (referencePlanar_steinerWeight_eventually_le κ hk)
  let c r := referenceUV_uvNormScale h * R^r
  have hc r : c r ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hR)
  simp_rw [← ENNReal.tsum_mul_left, ← mul_assoc]
  change (∑' r, ∑' f, c r * X r f) ≤ B
  calc
    _ ≤ ∑' r, ∑' f, liminf (fun k => c r * Y k r f) atTop := by
      refine ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun f => ?_
      rw [ENNReal.liminf_const_mul_of_ne_top (hc r)]
      exact mul_le_mul' le_rfl (hXY r f)
    _ ≤ ∑' r, liminf (fun k => ∑' f, c r * Y k r f) atTop :=
      ENNReal.tsum_le_tsum fun _ => referencePlanar_tsum_liminf_le _
    _ ≤ liminf (fun k => ∑' r, ∑' f, c r * Y k r f) atTop :=
      referencePlanar_tsum_liminf_le _
    _ ≤ B := by
      refine liminf_le_of_frequently_le' (Eventually.of_forall ?_).frequently
      intro k
      letI : Fact (0 < S k) := ⟨hs k⟩
      have hside : 1 ≤ S k := by
        change 1 ≤ (k : ℝ) + 1
        simp
      have hcap := H (S k) (hs k) hside
      rw [uvJointMass_at_zero_source] at hcap
      simpa only [c, Y, ← ENNReal.tsum_mul_left, ← mul_assoc] using hcap

/-- The unit planar incoming cap shrinks linearly in coupling activity.
The spatial exponent, coupling radius and cap precede width and cutoff. -/
theorem unitUnwrappedPlaneInputCap_on_compact
    (K : Set ℝ) (hK : IsCompact K) (ha : K ⊆ Ioi 0)
    (ε : ℝ) (he : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ δ > 0, ∃ R₀ > 0, ∃ N > 0,
    ∀ R : ℝ, 0 ≤ R → R ≤ R₀ → ∀ (θ : ℝ≥0∞), θ ≤ 1 →
    ∀ (a : ℝ) (hak : a ∈ K) (n h : ℕ), h ≤ n →
      let F := referenceUV_fermionFugacity ε h
      referenceUV_uvNormScale h * (∑' r, ∑' f, (θ * ENNReal.ofReal R)^r *
        unwrappedPlaneInputMass a unitTop n h δ F r f) ≤ θ * ENNReal.ofReal N := by
  obtain ⟨δ, hδ, ρ, _, R₀, hR₀, N, hN, H⟩ := nativeUVC3Top_uniformComparison_on_compact K hK ha ε he hsmall
  refine ⟨δ, hδ, R₀, hR₀, N, hN, ?_⟩
  intro R hR hRR θ hθ a hak n h hhn F
  have hcap (S : ℝ) [Fact (0 < S)] (hs : 0 < S) (hS : 1 ≤ S) :
      referenceUV_uvNormScale h * referenceUV_uvJointMass (θ * ENNReal.ofReal R) 0
        (nativeUVC3TopSteinerInputMass S a hs (ha hak) unitTop n h δ F) ≤ θ * ENNReal.ofReal N := by
    have hbase := ((H R hR hRR a hak S hs hS).1 unitTop n h hhn).2
    let V := nativeUVC3TopSteinerInputMass S a hs (ha hak) unitTop n h δ F
    have hshift := nativeUVC3TopSteinerInputMass_joint_shrink_le S a hs (ha hak) unitTop n h δ F
      θ (ENNReal.ofReal R) 0 hθ
    rw [mul_zero] at hshift
    apply (mul_le_mul' (le_refl (referenceUV_uvNormScale h)) hshift).trans
    rw [mul_left_comm]
    refine mul_le_mul' le_rfl (le_trans ?_ hbase)
    exact mul_le_mul' le_rfl
      (ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun q =>
        ENNReal.tsum_le_tsum fun _ => mul_le_mul' (mul_le_mul' le_rfl
          (pow_le_pow_left' zero_le q)) (le_refl (V r q _)))
  exact unwrappedPlaneInputMass_le_volumeCap a (ha hak) unitTop n h hhn δ F hδ.le
    (θ * ENNReal.ofReal R) (θ * ENNReal.ofReal N)
    (ENNReal.mul_ne_top (hθ.trans_lt ENNReal.one_lt_top).ne ENNReal.ofReal_ne_top) hcap

end TiltedIsing.Impl.RG.Weak51.WardMerger.Raw
