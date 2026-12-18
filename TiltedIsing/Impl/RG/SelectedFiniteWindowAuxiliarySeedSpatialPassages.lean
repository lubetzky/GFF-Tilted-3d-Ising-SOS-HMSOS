-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowSeedBareCutoffSpatial
public import TiltedIsing.Impl.RG.SelectedFiniteWindowSeedKineticSpatialLimit
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryCompensatedCutoff
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryCompensatedForwardLimit
import all TiltedIsing.Impl.Reference.PositionSeedHolomorphicCoefficients

/-! # Auxiliary period and cutoff passages for individual compensated seed words -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The compensated seed in plane coordinates. The positive coefficients
retain the chosen signed lifts. The kinetic subtraction is a multiple
of the fixed unit-ratio plane measure on each chirality. -/
@[expose] noncomputable def auxiliaryCompensatedPlaneSeed
    (D : AdaptedInfraredCutoffData) (g : ℝ) (z : ℂ)
    (V : ∀ k : ℕ, ℕ → (Fin (2*(k+1)) → Bool × Bool) → VM (2*(k+1)) 0)
    (p : AuxiliaryCompensatedWord) : VM (auxiliaryCompensatedDegree p) 0 :=
  match p with
  | .inl q => auxiliaryPositiveBareWordFactor D g z q.1 q.2.1 q.2.2 • V q.1 q.2.1 q.2.2
  | .inr v =>
    let s := packet7InitialRadius D/2
    let Q := packet7C3Parameters D
    let a : ℂ := (Real.sqrt (s^3*Q.sqrtDisc) : ℂ)⁻¹
    let F q := a^2 * (s : ℂ)^3 * nativeCenteredKineticSymbol Q 2 0 1 v q
    ((-(1+z)⁻¹)*z) •
      (volume.withDensityᵥ (shellInverseFourierInterpolation F)).map nativeCenteredKineticPositions

private theorem seedSpatial_smul_tendsto {X ι : Type*} [MeasurableSpace X] {l : Filter ι}
    (W : X → ℝ≥0∞) (a : ι → ℂ) (b : ℂ) (U : ι → VectorMeasure X ℂ)
    (V : VectorMeasure X ℂ) (ha : Tendsto a l (𝓝 b))
    (hV : (∫⁻ x, W x ∂V.variation) < ⊤)
    (hU : Tendsto (fun i => ∫⁻ x, W x ∂(U i - V).variation) l (𝓝 0)) :
    Tendsto (fun i => ∫⁻ x, W x ∂(a i • U i - b • V).variation) l (𝓝 0) := by
  have h₁ := ENNReal.Tendsto.mul ha.enorm (Or.inr ENNReal.zero_ne_top) hU (Or.inr enorm_ne_top)
  have h₂ := (ha.sub (tendsto_const_nhds (x := b))).enorm
  simp only [mul_zero] at h₁
  rw [sub_self, enorm_zero] at h₂
  have h₃ := ENNReal.Tendsto.mul_const (b := ∫⁻ x, W x ∂V.variation) h₂ (Or.inr hV.ne)
  rw [zero_mul] at h₃
  have h := h₁.add h₃
  rw [zero_add] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    (fun i => weightedVariation_smul_sub_le W (U i) V (a i) b)

/-- At a fixed physical period, the auxiliary evaluation period can be
removed first on each actual compensated word. The resulting plane
words converge in the same positive spatial weight as the UV cutoff
is removed. Both passages keep the incoming divisor in the same units. -/
theorem finiteWindow_auxiliarySeedSpatialPassages_of_cutoffRatio
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 1 ≤ L)
    (hSize : 1 ≤ (packet7InitialRadius D / 2) * L) (g : ℝ)
    (z : ℂ) (hζ : 1 + z ≠ 0)
    (hZ : Tendsto (fun N : ℕ => zAt ⟨D,L,zero_lt_one.trans_le hL,N⟩ g 0) atTop (𝓝 z)) :
    ∃ κ > 0, ∃ V : ∀ k : ℕ, ℕ → (Fin (2*(k+1)) → Bool × Bool) → VM (2*(k+1)) 0,
      let w (N : ℕ) : Window := ⟨D,L,zero_lt_one.trans_le hL,N⟩
      let s := packet7InitialRadius D/2
      let Z (N : ℕ) := zAt (w N) g 0
      let o (k : ℕ) : Slots (2*(k+1)) 0 := .inl ⟨0,by omega⟩
      let X (N k n : ℕ) (β : Fin (2*(k+1)) → Bool × Bool) :=
        (lift (w N) (n+1) Fin.elim0 β (o k)).plane.map (fun x => s • x)
      let U (N : ℕ) := auxiliaryCompensatedPlaneSeed D g (Z N) (X N)
      let Y := auxiliaryCompensatedPlaneSeed D g z V
      ∀ p : AuxiliaryCompensatedWord,
        (∫⁻ x, referencePlanar_steinerWeight κ x ∂(Y p).variation) < ⊤ ∧
        (∀ N, Tendsto (fun B : ℝ => ∫⁻ x, referencePlanar_steinerWeight κ x
          ∂(auxiliaryCompensatedMeasure (w N) g (s*B) (Z N) p - U N p).variation) atTop (𝓝 0)) ∧
        Tendsto (fun N => ∫⁻ x, referencePlanar_steinerWeight κ x
          ∂(U N p - Y p).variation) atTop (𝓝 0) := by
  classical
  let w (N : ℕ) : Window := ⟨D,L,zero_lt_one.trans_le hL,N⟩
  let s := packet7InitialRadius D/2
  let Q := packet7C3Parameters D
  let a : ℂ := (Real.sqrt (s^3*Q.sqrtDisc) : ℂ)⁻¹
  let hS := packet7InitialRadius_half_pos D
  let o (k : ℕ) : Slots (2*(k+1)) 0 := .inl ⟨0,by omega⟩
  let μ (N k n : ℕ) (β : Fin (2*(k+1)) → Bool × Bool) :=
    (lift (w N) (n+1) Fin.elim0 β (o k)).plane
  let t {d : ℕ} (x : Pos d 0) := s • x
  choose V₀ hFin hCut using fun (k n : ℕ) (β : Fin (2*(k+1)) → Bool × Bool) =>
    finiteWindow_ordinaryLift_cutoff_tendsto_in_spatialVariation D hL hSize
      (n+1) (2*(k+1)) (Nat.succ_pos _) (by omega) (even_two_mul _) β (o k)
  obtain ⟨K,hK,hKinetic⟩ := nativeCenteredC3KineticCoefficient_seedSpatialLimit Q s hS
  let κ := K/4
  let V k n β := (V₀ k n β).map t
  refine ⟨κ,by dsimp [κ]; positivity,V,?_⟩
  intro w' s' Z o' X U Y p
  let invZ := ((tendsto_const_nhds.add hZ).inv₀ hζ)
  cases p with
  | inl q =>
    obtain ⟨k,n,β⟩ := q
    let F (u : ℂ) := auxiliaryPositiveBareWordFactor D g u k n β
    have hF : Tendsto (fun N => F (Z N)) atTop (𝓝 (F z)) := by
      unfold F auxiliaryPositiveBareWordFactor
      exact (tendsto_const_nhds.mul (invZ.pow _)).mul tendsto_const_nhds
    have hm : Measurable (t (d := 2*(k+1))) := measurable_const_smul _
    let W := referencePlanar_steinerWeight (I := Slots (2*(k+1)) 0) κ
    have hV : (∫⁻ x, W x ∂(V k n β).variation) < ⊤ := by
      refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans_lt ?_
      rw [lintegral_map (referencePlanar_steinerWeight_measurable _) hm]
      exact hFin k n β κ s
    have hX : Tendsto (fun N => ∫⁻ x, W x ∂(X N k n β - V k n β).variation)
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hCut k n β κ s)
        (fun _ => zero_le) fun N => ?_
      change (∫⁻ x, W x ∂((μ N k n β).map t - (V₀ k n β).map t).variation) ≤ _
      have hMap : (μ N k n β - V₀ k n β).map t = (μ N k n β).map t - (V₀ k n β).map t :=
        map_sub (VectorMeasure.mapGm (M := ℂ) t) (μ N k n β) (V₀ k n β)
      rw [← hMap]
      refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans_eq ?_
      exact lintegral_map (referencePlanar_steinerWeight_measurable _) hm
    refine ⟨?_,?_,seedSpatial_smul_tendsto W _ _ _ _ hF hV hX⟩
    · change (∫⁻ x, W x ∂(F z • V k n β).variation) < ⊤
      rw [VectorMeasure.variation_smul, lintegral_smul_measure]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top hV
    · intro N
      change Tendsto (fun _ : ℝ => ∫⁻ x, W x ∂(F (Z N) • X N k n β -
        F (Z N) • X N k n β).variation) atTop (𝓝 0)
      simp only [sub_self,VectorMeasure.variation_zero,lintegral_zero_measure,tendsto_const_nhds]
  | inr v =>
    let m q := a^2 * (s : ℂ)^3 * nativeCenteredKineticSymbol Q 2 0 1 v q
    let ν := (volume.withDensityᵥ (shellInverseFourierInterpolation m)).map nativeCenteredKineticPositions
    let b (u : ℂ) := (-(1+u)⁻¹)*u
    let W := referencePlanar_steinerWeight (I := Slots 2 0) κ
    have hV : (∫⁻ x, W x ∂ν.variation) < ⊤ :=
      (lintegral_mono (referencePlanar_steinerWeight_mono_parameter K κ (by dsimp [κ]; linarith))).trans_lt
        (hKinetic 1 v).2.1
    have hb : Tendsto (fun N => b (Z N)) atTop (𝓝 (b z)) := invZ.neg.mul hZ
    refine ⟨?_,?_,seedSpatial_smul_tendsto W _ _ (fun _ => ν) ν hb hV ?_⟩
    · change (∫⁻ x, W x ∂(b z • ν).variation) < ⊤
      rw [VectorMeasure.variation_smul, lintegral_smul_measure]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top hV
    · intro N
      have hB : Tendsto (fun B : ℝ => s*B) atTop atTop := tendsto_id.const_mul_atTop hS
      have h := seedSpatial_smul_tendsto (l := atTop) W (fun _ : ℝ => b (Z N)) (b (Z N))
        (fun B => nativeCenteredC3KineticCoefficient Q s (s*B) 0 1 a v) ν
        tendsto_const_nhds hV ((hKinetic 1 v).2.2.comp hB)
      refine h.congr fun B => ?_
      change _ = ∫⁻ x, W x ∂((-(1+Z N)⁻¹) • nativeCenteredC3KineticCoefficient Q s
        (s*B) 0 (Z N) a v - b (Z N) • ν).variation
      have hEq : (-(1+Z N)⁻¹) • nativeCenteredC3KineticCoefficient Q s
          (s*B) 0 (Z N) a v =
          b (Z N) • nativeCenteredC3KineticCoefficient Q s (s*B) 0 1 a v := by
        rw [centeredC3KineticCoefficient_linear Q s (s*B) 0 (Z N) a v, smul_smul]
      rw [hEq]
    · simp only [sub_self,VectorMeasure.variation_zero,lintegral_zero_measure,tendsto_const_nhds]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
