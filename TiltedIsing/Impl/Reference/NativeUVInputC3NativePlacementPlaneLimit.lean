-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputPlacementLimit
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopCoefficientVolume
public import TiltedIsing.Impl.RG.ReferencePlanarLocalConvergence
import all TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputShellNative
import TiltedIsing.Impl.Reference.NativeUVInputC3TopAnchorMass
import TiltedIsing.Impl.Reference.NativeUVInputC3TopQuarticTracePinned
import TiltedIsing.Impl.Reference.NativeUVInputCompactGaussian

/-! # The native occupied placement with its actual cutoff children -/

public section

open MeasureTheory Filter
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- Read one balanced plane placement as its actual sum over rooted BBF histories.
The output is paired on the fixed signed chart, with the supplied child product. -/
@[expose] noncomputable def nativeUVC3PlanarPlacementReadout
    {r d f : ℕ} (f' q' : Fin (r+1) → ℕ)
    (β : ∀ i, Fin (f' i) → Bool × Bool) (κ : ∀ i, Fin (f' i) → Option (Fin f))
    (E : Fin f → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (hc : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack)
    (L : ℝ) [Fact (0 < L)] (h : ℤ) (j : Fin f ⊕ Fin 0)
    (F : ((Fin f ⊕ Fin 0) → ℝ × ℝ) → ℂ) (root : Fin (r+1))
    (p : Fin (firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .external) ≃ Fin f)
    (μ : ∀ i, VectorMeasure ((Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) ℂ) : ℂ := by
  classical
  let role := referenceUV_torusPlacedRole β κ
  let m := firstTreeRoleCount role .fastBlack
  let n := firstTreeRoleCount role .external
  let σ := firstTreeBalancedRoleEnum role hc
  let pick := σ.trans (jetKernelOneStepInputEnum f').symm
  let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f') σ
  let b (i : Fin m) := pick (Fin.castAdd n (Fin.castAdd m i))
  let w (i : Fin m) := pick (Fin.castAdd n (Fin.natAdd m i))
  let χ (i : Fin m) := (β (b i).1 (b i).2).1
  let ψ (i : Fin m) := (β (w i).1 (w i).2).1
  let E' (i : Fin n) := let z := pick (Fin.natAdd (m+m) i); (κ z.1 z.2).elim 0 E
  let I := {i : Fin (r+1) // i ≠ root}
  let Z (z : I → ℝ × ℝ) (i : Fin (r+1)) := if hi : i ≠ root then z ⟨i, hi⟩ else 0
  let p' := p.sumCongr (Equiv.refl (Fin 0))
  exact ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
    ∫ᵛ x, (∫ z : I → ℝ × ℝ, nativeUVC3ShellPlanarHistoryTest a E' u S H L h χ ψ
      f' q' pick (p'.symm j) (fun y => F (y ∘ p'.symm)) (fun i l => x i l + Z z i))
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct μ]

set_option backward.isDefEq.respectTransparency false in
/-- The placement on the actual finite-cutoff native torus children converges
to its planar history readout against the actual plane children. -/
theorem nativeUVC3PinnedInputPlacement_nativeChildren_pair_tendsto
    {r d f : ℕ} (a : ℝ) (ha : 0 < a) (top : NativeUVC3TopDilation)
    (M h : ℕ) (hM : h+1 ≤ M) (r' f' q' : Fin (r+1) → ℕ)
    [∀ i, Nonempty (Fin (r' i + q' i))]
    (β : ∀ i, Fin (f' i) → Bool × Bool) (χ : ∀ i, Fin (q' i) → Bool)
    (j₀ : ∀ i, Fin (f' i) ⊕ Fin (q' i)) (κ : ∀ i, Fin (f' i) → Option (Fin f))
    (e : Fin f ≃ Σ i, ↥(referenceUV_placedSlots κ i)) (t : Fin 0 ≃ Σ i, Fin (q' i))
    (E : Fin f → GeneratorSpace d) (u : Finset (Fin (2*d))) (j : Fin f ⊕ Fin 0)
    (heven : ∀ i, Even (f' i))
    (hc : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack)
    (L₀ : ℝ) [Fact (0 < L₀)] (F : ((Fin f ⊕ Fin 0) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (K : ℝ) (hK : 0 ≤ K) (hFb : ∀ x, ‖F x‖ ≤ K) (root : Fin (r+1)) :
    let role := referenceUV_torusPlacedRole β κ
    let m := firstTreeRoleCount role .fastBlack
    let n := firstTreeRoleCount role .external
    let pick := (firstTreeBalancedRoleEnum role hc).trans (jetKernelOneStepInputEnum f').symm
    let L := referencePlanar_side
    let hL := referencePlanar_side_pos
    letI (k : ℕ) : Fact (0 < L k) := ⟨hL k⟩
    let T k i := nativeUVC3TopCoefficient (L k) a (hL k) ha top (h+1) M (r' i) (χ i) (β i) (j₀ i)
    let P i := nativeUVC3TopPlaneCoefficient (r := r' i) top a (h+1) M (χ i) (β i) (j₀ i)
    let V k := nativeUVC3PinnedInputPlacement (L k) (hL k) (M+1) h (h+1 : ℕ) β κ e t E u (T k)
    ∀ p : Fin n ≃ Fin f,
      (∀ i : Fin n, pick (Fin.natAdd (m+m) i) = ⟨(e (p i)).1, (e (p i)).2.val⟩) →
      Tendsto (fun k => ((L k : ℂ)^2)⁻¹ * (∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ;
        referenceUV_wrappedCoefficientReanchor L₀ j
          (referenceUV_wrappedCoefficientReanchor (L k) j (V k))])) atTop
        (𝓝 (nativeUVC3PlanarPlacementReadout f' q' β κ E u hc L₀ (h+1 : ℕ) j F root p P)) := by
  classical
  intro role m n pick L hL T P V p hp
  letI (k : ℕ) : Fact (0 < L k) := ⟨hL k⟩
  have hside (k : ℕ) : 1 ≤ L k := by
    change 1 ≤ (k : ℝ) + 1
    linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨_, _, _, _, _, _, Hpot⟩ := nativeUVTorusPotential_uniformBounds_on_interval a a 0 ha
    le_rfl le_rfl
  have hv (k : ℕ) : Continuous (nativeUVTorusPotential (L k) a (hL k) ha) :=
    (Hpot a le_rfl le_rfl (L k) (hL k) (hside k)).continuous
  letI (k : ℕ) (i : Fin (r+1)) : IsFiniteMeasure (T k i).variation :=
    topCoefficient_finiteVariation (L k) (hL k) a ha (hv k) top (h+1) M (χ i) (β i) (j₀ i)
  letI (i : Fin (r+1)) : IsFiniteMeasure (P i).variation :=
    topPlaneCoefficient_finiteVariation a ha top (h+1) M hM (χ i) (β i) (j₀ i)
  have hvar (i : Fin (r+1)) : Tendsto (fun k => (T k i - P i).variation Set.univ) atTop (𝓝 0) := by
    apply ENNReal.tendsto_nhds_zero.mpr
    intro c hc
    obtain ⟨L₁, H₀⟩ := nativeUVC3TopCoefficient_volume_on_interval (r := r' i)
      ha le_rfl top (h+1) M hM (χ i) (β i) (j₀ i) c hc
    filter_upwards [referencePlanar_side_tendsto.eventually_ge_atTop L₁] with k hk
    rw [← neg_sub, VectorMeasure.variation_neg]
    exact (H₀ (L k) (hL k) hk a ⟨le_rfl, le_rfl⟩).le
  have hpin (k : ℕ) (i : Fin (r+1)) : ∀ᵐ x ∂(T k i).variation, x (j₀ i) = 0 :=
    nativeUVC3TopCoefficient_pin_ae (L k) a (hL k) ha (hv k) top (h+1) M (χ i) (β i) (j₀ i)
  have hstep := nativeUVC3PinnedInputPlacement_pair_tendsto_plane L hside referencePlanar_side_tendsto
    (M+1) h (hM.trans (Nat.le_succ _)) f' q' T P hvar j₀ (.of_forall hpin)
    β κ e t E u j heven hc L₀ F hF K hK hFb root p hp
  refine hstep.congr' (.of_forall fun k => ?_)
  have hwrap (i : Fin (r+1)) : referenceUV_wrappedCoefficientReanchor (L k) (j₀ i) (T k i) = T k i :=
    (nativeUVC3TopCoefficient_wrapReanchor (L k) a (hL k) ha top (h+1) M (hv k) (heven i)
      (χ i) (β i) (j₀ i) (j₀ i)).symm
  dsimp only at hstep ⊢
  simp_rw [hwrap]
  rfl

end TiltedIsing.Impl.Reference
