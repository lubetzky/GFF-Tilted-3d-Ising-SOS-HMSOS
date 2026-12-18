-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopSelectedL1
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopSelectedL1
import TiltedIsing.Impl.Reference.NativeUVInputCompactGaussian
import TiltedIsing.Impl.RG.ReferencePlanarWidthCoefficientTransfer
import Mathlib.Tactic

/-! # Uniform fixed-cutoff volume limit of the C.3 coefficient

The compact-width L¹ comparison passes through each selected pushforward,
then the finite sums with the original coupling, source and field
factorials. The projection includes coincident occurrences.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- Before symmetrization the planar coefficient sums the signed
selected densities with their Taylor factorials. -/
noncomputable def nativeUVC3TopPlaneOrderedCoefficient {r q f : ℕ}
    (t : NativeUVC3TopDilation) (w : ℝ) (h M : ℕ) (χ : Fin q → Bool)
    (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ :=
  (((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹) •
    ∑ s ∈ Finset.univ.filter (fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
        referenceUV_bareRetainedWord χ s = α),
      ((referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j)).withDensityᵥ
        (nativeUVC3TopPlaneSelectedDensity t w h M χ s j)).map
          (referenceUV_reanchor j ∘ fun x i => x (referenceUV_bareOutputSite s i))

/-- The symmetrized signed planar coefficient at the same transported
cutoff as the torus kernel. -/
noncomputable def nativeUVC3TopPlaneCoefficient {r q f : ℕ}
    (t : NativeUVC3TopDilation) (w : ℝ) (h M : ℕ) (χ : Fin q → Bool)
    (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ :=
  referenceUV_symmetrizeCoefficient (nativeUVC3TopPlaneOrderedCoefficient (r := r) t w h M) χ α j

private noncomputable def selectedVolumeError {r q f : ℕ}
    (t : NativeUVC3TopDilation) (w L : ℝ) (hL : 0 < L) (h M : ℕ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q) : ℝ≥0∞ :=
  ∫⁻ x, ‖nativeUVC3TopPlaneSelectedDensity t w h M χ s j x -
    nativeUVC3TopLiftedSelectedDensity t w L hL h M χ s j x‖ₑ
      ∂referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j)

private theorem topOrdered_volume_le {r q f : ℕ} [Nonempty (Fin (r+q))]
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (t : NativeUVC3TopDilation) (h M : ℕ) (hh : h ≤ M)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hside : max 1 b ≤ L) (w : ℝ) (hw : w ∈ Icc a b)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    (nativeUVC3TopPlaneOrderedCoefficient (r := r) t w h M χ α j -
      nativeUVC3TopOrderedCoefficient (r := r) L hL (nativeUVTorusPotential L w hL (ha.trans_le hw.1))
        t h M χ α j).variation univ ≤
      ‖((r.factorial : ℂ)*(q.factorial : ℂ))⁻¹‖ₑ *
        ∑ s ∈ Finset.univ.filter (fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
          referenceUV_bareRetainedWord χ s = α),
          selectedVolumeError t w L hL h M χ s j := by
  classical
  obtain ⟨_,_,_,_,_,_,hpot⟩ := nativeUVTorusPotential_uniformBounds_on_interval a b 0 ha hab le_rfl
  have hvc := (hpot w hw.1 hw.2 L hL ((le_max_left _ _).trans hside)).continuous
  rw [nativeUVC3TopOrderedCoefficient_eq_liftedSelectedDensity L w hL
    (ha.trans_le hw.1) hvc t h M χ α j]
  unfold nativeUVC3TopPlaneOrderedCoefficient
  rw [← smul_sub, ← Finset.sum_sub_distrib]
  refine (referencePlanar_variation_smul_univ_le _ _).trans (mul_le_mul' le_rfl ?_)
  refine (referencePlanar_variation_finsetSum_univ_le _ _).trans
    (Finset.sum_le_sum fun s _ => ?_)
  have hiP := (nativeUVC3TopLiftedSelectedDensity_L1_on_interval ha hab t h M hh χ s j).1 w hw
  have hiW := (liftedSelectedDensity_regular t w L (ha.trans_le hw.1) hL
    (hw.2.trans ((le_max_right _ _).trans hside)) h M χ s j).2
  exact referencePlanar_variation_map_sub_le _ hiP hiW
    ((referenceUV_reanchor_measurable j).comp (Measurable.of_eval fun i => measurable_pi_apply _))

private theorem topCoefficient_volume_le {r q f : ℕ} [Nonempty (Fin (r+q))]
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (t : NativeUVC3TopDilation) (h M : ℕ) (hh : h ≤ M)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hside : max 1 b ≤ L) (w : ℝ) (hw : w ∈ Icc a b)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    (nativeUVC3TopPlaneCoefficient (r := r) t w h M χ α j -
      nativeUVC3TopCoefficient L w hL (ha.trans_le hw.1) t h M r χ α j).variation univ ≤
        ‖((f.factorial : ℂ)*(q.factorial : ℂ))⁻¹‖ₑ *
          ∑ p : Equiv.Perm (Fin f), ∑ k : Equiv.Perm (Fin q),
            ‖((r.factorial : ℂ)*(q.factorial : ℂ))⁻¹‖ₑ *
            ∑ s ∈ Finset.univ.filter (fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
              referenceUV_bareRetainedWord (χ ∘ k.symm) s = α ∘ p.symm),
              selectedVolumeError t w L hL h M (χ ∘ k.symm) s ((p.sumCongr k) j) := by
  classical
  unfold nativeUVC3TopPlaneCoefficient nativeUVC3TopCoefficient
  rw [← referenceUV_symmetrizeCoefficient_sub]
  refine (referencePlanar_symmetrize_variation_le _ χ α j).trans (mul_le_mul' le_rfl ?_)
  exact Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun k _ =>
    topOrdered_volume_le ha hab t h M hh L hL hside w hw (χ ∘ k.symm) (α ∘ p.symm) ((p.sumCongr k) j)

/-- At any fixed cutoff and nonempty interaction/source order, the
transported coefficient tends in total variation to the planar
coefficient, with a single side threshold for the width interval. -/
theorem nativeUVC3TopCoefficient_volume_on_interval {r q f : ℕ} [Nonempty (Fin (r+q))]
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (t : NativeUVC3TopDilation) (h M : ℕ) (hh : h ≤ M) (χ : Fin q → Bool)
    (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    ∀ η : ℝ≥0∞, 0 < η → ∃ L₀ : ℝ, ∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L), L₀ ≤ L →
      ∀ (w : ℝ) (hw : w ∈ Icc a b),
        (nativeUVC3TopPlaneCoefficient (r := r) t w h M χ α j -
          nativeUVC3TopCoefficient L w hL (ha.trans_le hw.1) t h M r χ α j).variation univ < η := by
  classical
  let Side := {L : ℝ // max 1 b ≤ L}
  let S := {s // s ∈ referenceUV_bareSelections r q f}
  let hp (L : Side) : 0 < L.val := zero_lt_one.trans_le ((le_max_left _ _).trans L.property)
  let E (L : Side) (χ : Fin q → Bool) (s : S) (j : Fin f ⊕ Fin q) :=
    ⨆ w : Icc a b, selectedVolumeError t w L (hp L) h M χ s j
  have hE (χ : Fin q → Bool) (s : S) (j : Fin f ⊕ Fin q) :
      Tendsto (fun L => E L χ s j) atTop (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.mpr fun δ hδ => ?_
    obtain ⟨L₀,hL₀⟩ := (nativeUVC3TopLiftedSelectedDensity_L1_on_interval ha hab t h M hh χ s j).2 δ hδ
    let lower : Side := ⟨max (max 1 b) L₀, le_max_left _ _⟩
    filter_upwards [eventually_ge_atTop lower] with L hL
    refine iSup_le fun w => ?_
    unfold selectedVolumeError
    refine (lintegral_congr fun x => enorm_sub_rev _ _).le.trans ?_
    exact (hL₀ L (hp L) ((le_max_right _ _).trans hL) w w.property).le
  let D (L : Side) :=
    ‖((f.factorial : ℂ)*(q.factorial : ℂ))⁻¹‖ₑ *
      ∑ p : Equiv.Perm (Fin f), ∑ k : Equiv.Perm (Fin q),
        ‖((r.factorial : ℂ)*(q.factorial : ℂ))⁻¹‖ₑ *
        ∑ s ∈ Finset.univ.filter (fun s : S =>
          referenceUV_bareRetainedWord (χ ∘ k.symm) s = α ∘ p.symm),
          E L (χ ∘ k.symm) s ((p.sumCongr k) j)
  have hD : Tendsto D atTop (𝓝 0) := by
    have hzero : (0 : ℝ≥0∞) = ‖((f.factorial : ℂ)*(q.factorial : ℂ))⁻¹‖ₑ *
      ∑ p : Equiv.Perm (Fin f), ∑ k : Equiv.Perm (Fin q),
        ‖((r.factorial : ℂ)*(q.factorial : ℂ))⁻¹‖ₑ *
        ∑ s ∈ Finset.univ.filter (fun s : S =>
          referenceUV_bareRetainedWord (χ ∘ k.symm) s = α ∘ p.symm), (0 : ℝ≥0∞) := by simp
    rw [hzero]
    exact ENNReal.Tendsto.const_mul (tendsto_finsetSum _ fun p _ =>
      tendsto_finsetSum _ fun k _ => ENNReal.Tendsto.const_mul
        (tendsto_finsetSum _ fun s _ => hE _ s _) (Or.inr enorm_ne_top)) (Or.inr enorm_ne_top)
  intro η hη
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.mp (hD.eventually (Iio_mem_nhds hη))
  refine ⟨L₀.val, ?_⟩
  intro L _ hL hLL w hw
  let ℓ : Side := ⟨L, L₀.property.trans hLL⟩
  refine lt_of_le_of_lt (le_trans (topCoefficient_volume_le ha hab t h M hh L hL ℓ.property w hw χ α j)
    ?_) (hL₀ ℓ hLL)
  refine mul_le_mul' le_rfl (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun k _ =>
    mul_le_mul' le_rfl (Finset.sum_le_sum fun s _ => ?_))
  exact le_iSup (fun w : Icc a b => selectedVolumeError t w L (hp ℓ) h M _ s _) ⟨w,hw⟩

end TiltedIsing.Impl.Reference
