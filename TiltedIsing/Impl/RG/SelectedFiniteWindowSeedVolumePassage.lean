-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliarySeedSpatialPassages
import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryLiftLimit
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryJointBareEnvelope
import TiltedIsing.Impl.RG.ReferencePlanarEndpointLimit

/-! # The ordinary seed through the physical period limit -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

private theorem seed_etvDist_sectionLimits {I X : Type*} [MeasurableSpace X]
    {l : Filter I} (U : I × ℕ → VectorMeasure X ℂ) (V : I → VectorMeasure X ℂ)
    (Y : VectorMeasure X ℂ)
    (hCut : ∀ᶠ i in l, Tendsto (fun N => VectorMeasure.etvDist (U (i,N)) (V i)) atTop (𝓝 0))
    (hJoint : Tendsto (fun p => VectorMeasure.etvDist (U p) Y)
      (l.curry atTop) (𝓝 0)) :
    Tendsto (fun i => VectorMeasure.etvDist (V i) Y) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  have hε' : 0 < ε/2 := ENNReal.half_pos hε.ne'
  filter_upwards [hCut, eventually_curry_iff.mp (ENNReal.tendsto_nhds_zero.mp hJoint _ hε')]
    with i hi hNear
  obtain ⟨N, hN, hY⟩ := ((ENNReal.tendsto_nhds_zero.mp hi _ hε').and hNear).exists
  rw [VectorMeasure.etvDist_comm] at hN
  exact (VectorMeasure.etvDist_triangle (V i) (U (i,N)) Y).trans
    ((add_le_add hN hY).trans_eq (ENNReal.add_halves ε))

private theorem seed_etvDist_smul_tendsto {I X : Type*} [MeasurableSpace X]
    {l : Filter I} {a : I → ℂ} {b : ℂ} {U : I → VectorMeasure X ℂ}
    {V : VectorMeasure X ℂ} (ha : Tendsto a l (𝓝 b)) (hV : IsFiniteMeasure V.variation)
    (hU : Tendsto (fun i => VectorMeasure.etvDist (U i) V) l (𝓝 0)) :
    Tendsto (fun i => VectorMeasure.etvDist (a i • U i) (b • V)) l (𝓝 0) := by
  letI := hV
  have h₁ := ENNReal.Tendsto.mul ha.enorm (Or.inr ENNReal.zero_ne_top) hU (Or.inr enorm_ne_top)
  have h₂ := (ha.sub (tendsto_const_nhds (x := b))).enorm
  simp only [mul_zero] at h₁
  rw [sub_self, enorm_zero] at h₂
  have h₃ := ENNReal.Tendsto.mul_const h₂ (b := V.variation univ)
    (Or.inr (measure_lt_top _ _).ne)
  rw [zero_mul] at h₃
  have h := h₁.add h₃
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun i => ?_
  unfold VectorMeasure.etvDist
  rw [show a i • U i - b • V = a i • (U i - V) + (a i-b) • V by
    rw [smul_sub, sub_smul]; abel]
  refine (VectorMeasure.variation_add_le univ).trans_eq ?_
  rw [Measure.add_apply, VectorMeasure.variation_smul, VectorMeasure.variation_smul]
  rfl

/-- The signed calibrated seed rows have a single plane limit through
the cutoff and physical period. The auxiliary kinetic word is represented
by its unit-ratio plane measure and the actual signed incoming ratio. -/
theorem finiteWindow_auxiliaryCompensatedSeed_volume_passages
    (D : AdaptedInfraredCutoffData) (g : ℝ)
    (Z : {L : ℝ // max 1 (packet7InitialRadius D/2)⁻¹ ≤ L} → ℂ) (z : ℂ) :
    let s := packet7InitialRadius D/2
    let Side := {L : ℝ // max 1 s⁻¹ ≤ L}
    let l : Filter Side := atTop
    let w (L : Side) (N : ℕ) : Window :=
      ⟨D,L.val,zero_lt_one.trans_le ((le_max_left _ _).trans L.property),N⟩
    let a (L : Side) (N : ℕ) := zAt (w L N) g 0
    let o (k : ℕ) : Slots (2*(k+1)) 0 := .inl ⟨0, by omega⟩
    let X (L : Side) (N k n : ℕ) (β : Fin (2*(k+1)) → Bool × Bool) :=
      ((lift (w L N) (n+1) Fin.elim0 β (o k)).plane).map (fun x => s • x)
    let U (L : Side) (N : ℕ) := auxiliaryCompensatedPlaneSeed D g (a L N) (X L N)
    1 + z ≠ 0 →
    Tendsto (fun p : Side × ℕ => a p.1 p.2) (l.curry atTop) (𝓝 z) →
    (∀ᶠ L in l, 1 + Z L ≠ 0 ∧ Tendsto (a L) atTop (𝓝 (Z L))) →
    ∃ V : Side → (p : AuxiliaryCompensatedWord) → VM (auxiliaryCompensatedDegree p) 0,
      ∃ Y : (p : AuxiliaryCompensatedWord) → VM (auxiliaryCompensatedDegree p) 0,
        (∀ᶠ L in l, ∃ κ > 0, ∀ p,
          (∀ N, Tendsto (fun B : ℝ => ∫⁻ x, referencePlanar_steinerWeight κ x
            ∂(auxiliaryCompensatedMeasure (w L N) g (s*B) (a L N) p - U L N p).variation)
            atTop (𝓝 0)) ∧
          Tendsto (fun N => ∫⁻ x, referencePlanar_steinerWeight κ x
            ∂(U L N p - V L p).variation) atTop (𝓝 0)) ∧
        (∀ p, IsFiniteMeasure (Y p).variation ∧
          Tendsto (fun L => VectorMeasure.etvDist (V L p) (Y p)) l (𝓝 0)) := by
  classical
  intro s Side l w a o X U hz hRatio hCut
  have hs := packet7InitialRadius_half_pos D
  have hFixed (L : Side) (hL : 1 + Z L ≠ 0) (hZ : Tendsto (a L) atTop (𝓝 (Z L))) :
      ∃ V : (p : AuxiliaryCompensatedWord) → VM (auxiliaryCompensatedDegree p) 0,
        ∃ κ > 0, ∀ p,
          (∀ N, Tendsto (fun B : ℝ => ∫⁻ x, referencePlanar_steinerWeight κ x
            ∂(auxiliaryCompensatedMeasure (w L N) g (s*B) (a L N) p - U L N p).variation)
              atTop (𝓝 0)) ∧
          Tendsto (fun N => ∫⁻ x, referencePlanar_steinerWeight κ x
            ∂(U L N p - V p).variation) atTop (𝓝 0) := by
    have hOne : 1 ≤ L.val := (le_max_left _ _).trans L.property
    have hSize : 1 ≤ s * L.val := by
      rw [← div_le_iff₀' hs, one_div]
      exact (le_max_right _ _).trans L.property
    obtain ⟨κ,hκ,B,hB⟩ :=
      finiteWindow_auxiliarySeedSpatialPassages_of_cutoffRatio D hOne hSize g (Z L) hL hZ
    exact ⟨auxiliaryCompensatedPlaneSeed D g (Z L) B,κ,hκ,fun p => (hB p).2⟩
  have hV : ∀ L, ∃ V : (p : AuxiliaryCompensatedWord) → VM (auxiliaryCompensatedDegree p) 0,
      (1 + Z L ≠ 0 ∧ Tendsto (a L) atTop (𝓝 (Z L))) →
      ∃ κ > 0, ∀ p,
        (∀ N, Tendsto (fun B : ℝ => ∫⁻ x, referencePlanar_steinerWeight κ x
          ∂(auxiliaryCompensatedMeasure (w L N) g (s*B) (a L N) p - U L N p).variation)
            atTop (𝓝 0)) ∧
        Tendsto (fun N => ∫⁻ x, referencePlanar_steinerWeight κ x
          ∂(U L N p - V p).variation) atTop (𝓝 0) := by
    intro L
    by_cases h : 1 + Z L ≠ 0 ∧ Tendsto (a L) atTop (𝓝 (Z L))
    · obtain ⟨V,hV⟩ := hFixed L h.1 h.2
      exact ⟨V, fun _ => hV⟩
    · exact ⟨fun _ => 0, fun hh => (h hh).elim⟩
  choose V hV using hV
  have hCut' := hCut.mono fun L hL => hV L hL
  have hJoint (p : AuxiliaryCompensatedWord) :
      ∃ Y : VM (auxiliaryCompensatedDegree p) 0, IsFiniteMeasure Y.variation ∧
        Tendsto (fun t : Side × ℕ => VectorMeasure.etvDist (U t.1 t.2 p) Y)
          (l.curry atTop) (𝓝 0) := by
    have hInv := (tendsto_const_nhds.add hRatio).inv₀ hz
    cases p with
    | inl q =>
      obtain ⟨k,n,β⟩ := q
      obtain ⟨B,hB,hν⟩ := finiteWindow_ordinaryLift_tendsto_etvDist D (n+1) (2*(k+1))
        (Nat.succ_pos _) (by omega) (even_two_mul _) β
      let ν : VM (2*(k+1)) 0 :=
        ((2*(k+1) : ℕ) : ℂ)⁻¹ • ∑ j, (B j).map (referenceUV_reanchor (o k))
      let τ (x : Pos (2*(k+1)) 0) := s • x
      let b (u : ℂ) := auxiliaryPositiveBareWordFactor D g u k n β
      have hνFin : IsFiniteMeasure ν.variation := by
        letI (j : Slots (2*(k+1)) 0) := hB j
        letI (j : Slots (2*(k+1)) 0) :
            IsFiniteMeasure ((B j).map (referenceUV_reanchor (o k))).variation :=
          isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
        letI : IsFiniteMeasure
            (∑ j : Slots (2*(k+1)) 0, ((B j).map (referenceUV_reanchor (o k))).variation) := by
          constructor
          rw [Measure.finsetSum_apply]
          exact ENNReal.sum_lt_top.mpr fun _ _ => measure_lt_top _ _
        letI : IsFiniteMeasure (∑ j : Slots (2*(k+1)) 0,
            (B j).map (referenceUV_reanchor (o k))).variation :=
          isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le _ _)
        unfold ν
        rw [VectorMeasure.variation_smul]
        infer_instance
      have hτ : Measurable τ := measurable_const_smul _
      have hMap : Tendsto (fun t : Side × ℕ => VectorMeasure.etvDist (X t.1 t.2 k n β)
          (ν.map τ)) (l.curry atTop) (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hν (o k))
          (fun _ => zero_le) (fun t => by
            let u := (lift (w t.1 t.2) (n+1) Fin.elim0 β (o k)).plane
            change VectorMeasure.etvDist (u.map τ) (ν.map τ) ≤ VectorMeasure.etvDist u ν
            unfold VectorMeasure.etvDist
            have hSub : (u-ν).map τ = u.map τ - ν.map τ := map_sub (VectorMeasure.mapGm τ) u ν
            rw [← hSub]
            exact (VectorMeasure.variation_map_le (μ := u-ν) (φ := τ) univ).trans_eq
              (by rw [Measure.map_apply hτ MeasurableSet.univ, preimage_univ]))
      have hb : Tendsto (fun t : Side × ℕ => b (a t.1 t.2)) (l.curry atTop) (𝓝 (b z)) := by
        unfold b auxiliaryPositiveBareWordFactor
        exact (tendsto_const_nhds.mul (hInv.pow _)).mul tendsto_const_nhds
      letI := hνFin
      have hFin : IsFiniteMeasure (ν.map τ).variation :=
        isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
      refine ⟨b z • ν.map τ, ?_, seed_etvDist_smul_tendsto hb hFin hMap⟩
      letI := hFin
      change IsFiniteMeasure (b z • (ν.map τ : VM (2*(k+1)) 0)).variation
      rw [VectorMeasure.variation_smul]
      infer_instance
    | inr v =>
      let Q := packet7C3Parameters D
      let d : ℂ := (Real.sqrt (s^3*Q.sqrtDisc) : ℂ)⁻¹
      let F q := d^2 * (s : ℂ)^3 * nativeCenteredKineticSymbol Q 2 0 1 v q
      let ν := (volume.withDensityᵥ (shellInverseFourierInterpolation F)).map nativeCenteredKineticPositions
      let b (u : ℂ) := (-(1+u)⁻¹)*u
      have hFin : IsFiniteMeasure ν.variation :=
        (tendsto_nativeCenteredC3KineticCoefficient_variation Q s 0 1 d v).1
      have hb : Tendsto (fun t : Side × ℕ => b (a t.1 t.2)) (l.curry atTop) (𝓝 (b z)) :=
        hInv.neg.mul hRatio
      refine ⟨b z • ν, ?_, seed_etvDist_smul_tendsto hb hFin ?_⟩
      · letI := hFin
        change IsFiniteMeasure (b z • (ν : VM 2 0)).variation
        rw [VectorMeasure.variation_smul]
        infer_instance
      · change Tendsto (fun _ : Side × ℕ => VectorMeasure.etvDist ν ν) (l.curry atTop) (𝓝 0)
        simpa only [VectorMeasure.etvDist_self] using
          (tendsto_const_nhds : Tendsto (fun _ : Side × ℕ => (0 : ℝ≥0∞)) (l.curry atTop) (𝓝 0))
  choose Y hY hJoint using hJoint
  refine ⟨V,Y,hCut',fun p => ⟨hY p,?_⟩⟩
  apply seed_etvDist_sectionLimits (fun t => U t.1 t.2 p) (fun L => V L p) (Y p) _ (hJoint p)
  filter_upwards [hCut'] with L hL
  obtain ⟨κ,hκ,hL⟩ := hL
  haveI : Nonempty (Slots (auxiliaryCompensatedDegree p) 0) := by
    cases p <;> exact ⟨.inl ⟨0, by simp [auxiliaryCompensatedDegree]⟩⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hL p).2
    (fun _ => bot_le) fun N => ?_
  rw [VectorMeasure.etvDist, ← lintegral_one]
  exact lintegral_mono (referencePlanar_steinerWeight_one_le κ hκ.le)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
