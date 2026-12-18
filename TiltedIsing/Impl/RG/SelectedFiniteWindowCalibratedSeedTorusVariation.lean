-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowCalibratedSteinerPassages
import all TiltedIsing.Impl.Reference.PositionOrdinaryZeroSeed
import TiltedIsing.Impl.RG.ReferencePlanarQuotientSteiner
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkDegreeSum

/-! # Weighted auxiliary-period convergence of the actual ordinary seed -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- Variation convergence with a common stronger Steiner bound upgrades
to weighted variation when the torus period itself varies. -/
theorem finiteWindow_torusVariation_tendsto_halfSpatialReserve
    {I ι : Type*} [Fintype I] [Nonempty I] {l : Filter ι}
    (T : ι → ℝ) (hT : ∀ n, 0 < T n) {κ : ℝ} (hκ : 0 < κ)
    (U : ι → VectorMeasure (I → ℝ × ℝ) ℂ) (V : VectorMeasure (I → ℝ × ℝ) ℂ)
    (b : ℝ≥0∞) (hb : b ≠ ⊤) :
    let W (k : ℝ) (n : ι) :=
      let : Fact (0 < T n) := ⟨hT n⟩
      referenceUV_torusSteinerWeight (I := I) (T n) k
    (∀ᶠ n in l, (∫⁻ x, W κ n x ∂(U n).variation) ≤ b ∧
      (∫⁻ x, W κ n x ∂V.variation) ≤ b) →
    Tendsto (fun n => VectorMeasure.etvDist (U n) V) l (𝓝 0) →
    Tendsto (fun n => ∫⁻ x, W (κ/2) n x ∂(U n - V).variation) l (𝓝 0) := by
  intro W hBound hLim
  have hStrong : ∀ᶠ n in l, ∫⁻ x, W κ n x ∂(U n - V).variation ≤ b+b := by
    filter_upwards [hBound] with n hn
    refine (lintegral_mono' VectorMeasure.variation_sub_le le_rfl).trans ?_
    rw [lintegral_add_measure]
    exact add_le_add hn.1 hn.2
  have hExp : Tendsto (fun R : ℝ => Real.exp (-κ*R)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hκ)).2 tendsto_id)
  have hTail : Tendsto (fun R : ℝ => ENNReal.ofReal (Real.exp (-κ*R)) * (b+b)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero, zero_mul] using ENNReal.Tendsto.mul_const
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hExp) (Or.inr (ENNReal.add_ne_top.2 ⟨hb,hb⟩))
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  have hHalf : 0 < ε/2 := ENNReal.half_pos (ne_of_gt hε)
  obtain ⟨R,hR,hSmall⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (ENNReal.tendsto_nhds_zero.mp hTail (ε/2) hHalf)).exists
  let A := ENNReal.ofReal ((1+R^2)^2 * Real.exp (κ*R))
  let a := ENNReal.ofReal (Real.exp (-κ*R))
  have hMass : Tendsto (fun n => A * (U n - V).variation univ) l (𝓝 0) := by
    simpa only [VectorMeasure.etvDist, mul_zero] using
      ENNReal.Tendsto.const_mul hLim (a := A) (Or.inr ENNReal.ofReal_ne_top)
  filter_upwards [hStrong, ENNReal.tendsto_nhds_zero.mp hMass (ε/2) hHalf] with n hStrong hMass
  let : Fact (0 < T n) := ⟨hT n⟩
  calc
    _ ≤ ∫⁻ x, A + a * W κ n x ∂(U n - V).variation := by
      refine lintegral_mono fun x => ?_
      unfold A a W referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add (by positivity)]
      · exact ENNReal.ofReal_le_ofReal (steinerWeight_half_le κ R hκ.le hR _)
      · unfold referenceUV_steinerWeight
        positivity
    _ = A * (U n - V).variation univ + a * ∫⁻ x, W κ n x ∂(U n - V).variation := by
      rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul _
        (referenceUV_torusSteinerWeight_measurable _ _)]
    _ ≤ ε := ((add_le_add hMass (mul_le_mul' le_rfl hStrong)).trans
      (add_le_add le_rfl hSmall)).trans_eq (ENNReal.add_halves ε)

/-- At the initial depth the compensated signed rows converge to their
grouped plane seed in the spatial norm of the auxiliary word comparison.
One degree-weighted price covers both sides of the comparison. -/
theorem selectedFiniteWindowCalibratedSeed_torusVariation_tendsto
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (A B : ℝ) (hA : 1 ≤ A) (hB : 0 < B) :
    ∃ κ > 0, ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      let D := packet7C3SelectedChart P i
      let Side := {S : ℝ // 0 < S}
      let l : Filter Side := comap Subtype.val atTop
      let T (S : Side) := packet7InitialRadius D / 2 * S.val
      let torusMass (k : ℝ) (S : Side) {f : ℕ} (μ : VM f 0) :=
        let : Fact (0 < T S) := ⟨mul_pos (packet7InitialRadius_half_pos D) S.property⟩
        ∫⁻ x, referenceUV_torusSteinerWeight (T S) k x ∂μ.variation
      let word (Y : SelectedPlaneWords) (q : SectorWord 0) := Y q.1 0 q.2.1 q.2.2
      let fibre (q : SectorWord 0) := auxiliaryCompensatedSectorWord ⁻¹' {q}
      let move (q : SectorWord 0) (p : fibre q) : VM (auxiliaryCompensatedDegree p.val) 0 → VM q.1 0 :=
        cast (congrArg (fun y : SectorWord 0 => VM y.1 0)
          (show auxiliaryCompensatedSectorWord p.val = q from p.property))
      ∃ E : SectorWord 0 → ℝ≥0∞, (∑' q, E q) < ⊤ ∧
        ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
          let w : Window := ⟨D,L,hL,N⟩
          ∃ (U : Side → SelectedPlaneWords) (V : SelectedPlaneWords),
            (∀ᶠ S in l, ∀ q ∈ {q : SectorWord 0 | 0 < q.1},
              ENNReal.ofReal (A^q.1) * torusMass κ S (word (U S) q) ≤ E q) ∧
            (∀ q, 0 < q.1 → ENNReal.ofReal (A^q.1) *
              (∫⁻ x, referencePlanar_steinerWeight κ x ∂(word V q).variation) ≤ E q) ∧
            (∀ᶠ S in l, ∀ q F, MeasurableSet F →
              HasSum (fun p : fibre q => move q p
                (auxiliaryCompensatedMeasure w g (T S) (zAt w g 0) p.val) F) (word (U S) q F)) ∧
            ∀ q, 0 < q.1 →
              Tendsto (fun S => torusMass (κ/2) S (word (U S) q - word V q)) l (𝓝 0) := by
  obtain ⟨κ₁,hκ₁,d₁,hd₁,hGroup⟩ := selectedFiniteWindowCalibratedOrdinaryWords_of_steinerMass P A B hA hB
  obtain ⟨κ₂,hκ₂,d₂,hd₂,hPass⟩ := selectedFiniteWindowCalibratedOrdinarySteinerPassages P A B hA hB
  let κ := min κ₁ κ₂
  have hκ := lt_min hκ₁ hκ₂
  refine ⟨κ,hκ,min d₁ d₂,lt_min hd₁ hd₂, ?_⟩
  intro i g hg D Side l T torusMass word fibre move
  obtain ⟨M₁,hM₁,_,hGroup⟩ := hGroup i g (hg.trans_le (min_le_left _ _))
  obtain ⟨M₂,hM₂,_,hPass⟩ := hPass i g (hg.trans_le (min_le_right _ _))
  let E (q : SectorWord 0) := (∑' p : fibre q, M₁ p.val) + ∑' p : fibre q, M₂ p.val
  have hE : (∑' q, E q) < ⊤ := by
    simp only [E, ENNReal.tsum_add]
    rw [ENNReal.tsum_fiberwise M₁ auxiliaryCompensatedSectorWord,
      ENNReal.tsum_fiberwise M₂ auxiliaryCompensatedSectorWord]
    exact ENNReal.add_lt_top.mpr ⟨hM₁,hM₂⟩
  refine ⟨E,hE,?_⟩
  filter_upwards [hGroup,hPass] with L hGroup hPass
  intro hL
  obtain ⟨V₀,_,_,_,hTail⟩ := hPass hL
  filter_upwards [hGroup hL,hTail] with N hGroup hPass
  intro w
  obtain ⟨U,hPlane,hLim,hSigned⟩ := hPass
  have hSide : Tendsto (Subtype.val : Side → ℝ) l atTop := tendsto_comap
  have hT (S : Side) : 0 < T S := mul_pos (packet7InitialRadius_half_pos D) S.property
  have hSig := hSide.eventually hSigned
  have hTorus : ∀ᶠ S in l, ∀ q : SectorWord 0, 0 < q.1 →
      ENNReal.ofReal (A^q.1) * torusMass κ S (word (U S.val) q) ≤ E q := by
    filter_upwards [hSig] with S hSigS q hq
    let : Fact (0 < T S) := ⟨hT S⟩
    let : Nonempty (Slots q.1 0) := ⟨.inl ⟨0,hq⟩⟩
    obtain ⟨_,U',hU'⟩ := hGroup (T S)
    have hEq : word (U S.val) q = word U' q := by
      ext F hF
      exact (hSigS q F hF).unique ((hU' q).2 F hF)
    rw [hEq]
    exact ((mul_le_mul' le_rfl (lintegral_mono fun x =>
      referenceTorus_torusSteinerWeight_mono (T S) (min_le_left κ₁ κ₂) x)).trans
      (hU' q).1).trans le_self_add
  have hPlane' (q : SectorWord 0) (hq : 0 < q.1) : ENNReal.ofReal (A^q.1) *
      (∫⁻ x, referencePlanar_steinerWeight κ x ∂(word (V₀ N) q).variation) ≤ E q := by
    let : Nonempty (Slots q.1 0) := ⟨.inl ⟨0,hq⟩⟩
    exact ((mul_le_mul' le_rfl (lintegral_mono fun x =>
      referencePlanar_steinerWeight_mono_parameter _ _ (min_le_right κ₁ κ₂) x)).trans
      (hPlane q)).trans le_add_self
  refine ⟨fun S => U S.val,V₀ N,hTorus,hPlane',hSig,?_⟩
  intro q hq
  let : Nonempty (Slots q.1 0) := ⟨.inl ⟨0,hq⟩⟩
  have hOne : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (A^q.1) :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (one_le_pow₀ hA)
  apply finiteWindow_torusVariation_tendsto_halfSpatialReserve T hT hκ
    (fun S => word (U S.val) q) (word (V₀ N) q) (E q) ((ENNReal.le_tsum q).trans_lt hE).ne
  · filter_upwards [hTorus] with S hS
    let : Fact (0 < T S) := ⟨hT S⟩
    exact ⟨((le_mul_of_one_le_left' hOne).trans (hS q hq)),
      ((lintegral_mono fun x => referencePlanar_torusSteinerWeight_le_planar (T S) κ hκ.le x).trans
        ((le_mul_of_one_le_left' hOne).trans (hPlane' q hq)))⟩
  · exact (hLim q).comp hSide

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
