-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowNativeSeedJointLimit
public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedCutoffSeedAlignment
import all TiltedIsing.Impl.RG.SelectedFiniteWindowSeedVolumePassage
import all TiltedIsing.Impl.RG.SelectedFiniteWindowPricedSeedVolume
import all TiltedIsing.Impl.RG.SelectedFiniteWindowStagedSeedWinding

/-! # Weighted period convergence of the grouped depth-zero seed -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

private theorem seedPlanarPrice_le_of_eventual_etvDist
    {I α : Type*} [Fintype I] [Nonempty I] {l : Filter α} [l.NeBot]
    {κ : ℝ} (hκ : 0 ≤ κ) (U : α → VectorMeasure (I → ℝ × ℝ) ℂ)
    (V : VectorMeasure (I → ℝ × ℝ) ℂ) (M : ℝ≥0∞)
    (hLim : Tendsto (fun t => VectorMeasure.etvDist (U t) V) l (𝓝 0))
    (hU : ∀ᶠ t in l, ∫⁻ x, referencePlanar_steinerWeight κ x ∂(U t).variation ≤ M) :
    ∫⁻ x, referencePlanar_steinerWeight κ x ∂V.variation ≤ M := by
  let r (n : ℕ) : ℝ := (n : ℝ)+1
  let e (n : ℕ) := ENNReal.ofReal (r n)⁻¹
  have hr : Tendsto r atTop atTop := by
    unfold r
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1) :
        Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)) atTop atTop)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e,Function.comp_def,ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_inv_atTop_zero.comp hr)
  have hEach (n : ℕ) : ∃ t, VectorMeasure.etvDist (U t) V ≤ e n ∧
      (∫⁻ x, referencePlanar_steinerWeight κ x ∂(U t).variation) ≤ M := by
    have hp : 0 < e n := ENNReal.ofReal_pos.mpr (by dsimp [r]; positivity)
    exact ((ENNReal.tendsto_nhds_zero.mp hLim _ hp).and hU).exists
  choose f hf using hEach
  let T (n : ℕ) : Ioi (0 : ℝ) := ⟨r n,add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one⟩
  exact seedPlanarPrice_le_of_etvDist T hr hκ
    (fun n => U (f n)) V M
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun _ => zero_le) (fun n => (hf n).1))
    (.of_forall fun n => (hf n).2)

private theorem tendsto_tsum_seedMass_zero
    {α I : Type*} {l : Filter α} (f : α → I → ℝ≥0∞) (e : I → ℝ≥0∞)
    (he : (∑' i, e i) ≠ ⊤) (hBound : ∀ᶠ a in l, ∀ i, f a i ≤ e i)
    (hLim : ∀ i, Tendsto (fun a => f a i) l (𝓝 0)) :
    Tendsto (fun a => ∑' i, f a i) l (𝓝 0) := by
  let d (a : α) (i : I) := min (f a i) (e i)
  have hFin i : e i ≠ ⊤ := ENNReal.ne_top_of_tsum_ne_top he i
  have hRaw (a : α) (i : I) : d a i ≤ e i := min_le_right _ _
  have hD i : Tendsto (fun a => d a i) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hLim i)
      (fun _ => zero_le) (fun _ => min_le_left _ _)
  have hDFin a i : d a i ≠ ⊤ := ne_top_of_le_ne_top (hFin i) (hRaw a i)
  have hSumFin a : (∑' i, d a i) ≠ ⊤ :=
    ne_top_of_le_ne_top he (ENNReal.tsum_le_tsum (hRaw a))
  have hNorm (a : α) (i : I) : ‖(d a i).toReal‖ ≤ (e i).toReal := by
    rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono (hFin i) (hRaw a i)
  have h := tendsto_tsum_of_dominated_convergence (f := fun a i => (d a i).toReal)
    (g := fun _ => (0 : ℝ)) (ENNReal.summable_toReal he)
    (fun i => by simpa only [Function.comp_def,ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hD i))
    (.of_forall hNorm)
  have h' := (ENNReal.tendsto_toReal_zero_iff hSumFin).mp (by
    simpa only [ENNReal.tsum_toReal_eq (hDFin _),tsum_zero] using h)
  refine h'.congr' (hBound.mono fun a ha => ?_)
  exact tsum_congr fun i => min_eq_left (ha i)

private theorem seedGroupedDifference_tendsto_of_primitivePrice
    {α I X : Type*} {l : Filter α} [MeasurableSpace X]
    (U : α → I → VectorMeasure X ℂ) (V : I → VectorMeasure X ℂ)
    (u : α → VectorMeasure X ℂ) (v : VectorMeasure X ℂ)
    (W : X → ℝ≥0∞) (hW : ∀ x, 1 ≤ W x) (e : I → ℝ≥0∞)
    (he : (∑' i, e i) ≠ ⊤)
    (hPrice : ∀ᶠ a in l, ∀ i, (∫⁻ x, W x ∂(U a i).variation) ≤ e i)
    (hV : ∀ i, (∫⁻ x, W x ∂(V i).variation) ≤ e i)
    (hSum : ∀ᶠ a in l, ∀ F, MeasurableSet F → HasSum (fun i => U a i F) (u a F))
    (hF : ∀ F, MeasurableSet F → HasSum (fun i => V i F) (v F))
    (hLim : ∀ i, Tendsto (fun a => ∫⁻ x, W x ∂(U a i - V i).variation) l (𝓝 0)) :
    Tendsto (fun a => ∫⁻ x, W x ∂(u a - v).variation) l (𝓝 0) := by
  let d (a : α) (i : I) := ∫⁻ x, W x ∂(U a i - V i).variation
  have hD : ∀ᶠ a in l, ∀ i, d a i ≤ e i + e i := hPrice.mono fun a ha i => by
    refine (lintegral_mono' VectorMeasure.variation_sub_le le_rfl).trans ?_
    rw [lintegral_add_measure]
    exact add_le_add (ha i) (hV i)
  have hE : (∑' i, (e i + e i)) ≠ ⊤ := by
    rw [ENNReal.tsum_add]
    exact ENNReal.add_ne_top.2 ⟨he,he⟩
  have hDlim := tendsto_tsum_seedMass_zero d (fun i => e i + e i) hE hD hLim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hDlim
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [hSum,hD] with a ha hD
  have hFinite : (∑' i, (U a i - V i).variation univ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hE (ENNReal.tsum_le_tsum fun i => ?_)
    refine le_trans ?_ (hD i)
    rw [← lintegral_one]
    exact lintegral_mono hW
  have hs (F : Set X) (hF' : MeasurableSet F) :
      HasSum (fun i => (U a i - V i) F) ((u a - v) F) := by
    simpa only [sub_apply] using (ha F hF').sub (hF F hF')
  refine (lintegral_mono' (receivingWord_variation_le_of_setwise _ _ hFinite hs) le_rfl).trans_eq ?_
  rw [lintegral_sum_measure]

/-- The actual grouped compensated seed converges in a reserved Steiner
weight to the signed grouping of the native prepared seed. The common
row price is taken before both the physical period and the UV cutoff. -/
theorem finiteWindow_groupedCompensatedSeed_tendsto_native_of_cutoffLimits
    (D : AdaptedInfraredCutoffData) (g : ℝ) (z : ℂ) (κ : ℝ) (hκ : 0 < κ)
    (A B : ∀ f : ℕ, 2 ≤ f → (Fin f → Bool × Bool) → ℕ → VM f 0)
    (e : AuxiliaryCompensatedWord → ℝ≥0∞) (he : (∑' p, e p) < ⊤) :
    let t := packet7InitialRadius D/2
    let Side := {L : ℝ // max 1 t⁻¹ ≤ L}
    let l := (atTop : Filter Side).curry (atTop : Filter ℕ)
    let w (x : Side × ℕ) : Window :=
      ⟨D,x.1.val,zero_lt_one.trans_le ((le_max_left _ _).trans x.1.property),x.2⟩
    let Z (x : Side × ℕ) := zAt (w x) g 0
    let Q := packet7C3Parameters D
    let a : ℂ := (Real.sqrt (t^3*Q.sqrtDisc) : ℂ)⁻¹
    let kin v := (volume.withDensityᵥ (shellInverseFourierInterpolation
      (fun q => a^2 * (t : ℂ)^3 * nativeCenteredKineticSymbol Q 2 0 z v q))).map
        nativeCenteredKineticPositions
    let Y := nativeSeedOnAuxiliaryWords (nativeCenteredZeroMeasure z
      ((g : ℂ)/(Q.discriminant : ℂ)) A kin)
    let tag := auxiliaryCompensatedSectorWord
    (∀ f hf β, OrdinaryUVSeedOrderLimits t (packet7InitialRadius_half_pos D) f hf β
      (A f hf β) (B f hf β)) → 1+z ≠ 0 → Tendsto Z l (𝓝 z) →
    (∀ᶠ x in l, ∀ (T : ℝ) [Fact (0 < T)], ∀ p, ∫⁻ y, referenceUV_torusSteinerWeight T κ y
      ∂(auxiliaryCompensatedMeasure (w x) g T (Z x) p).variation ≤ e p) →
    ∃ v : ∀ q : SectorWord 0, VM q.1 0,
      (∀ q F, MeasurableSet F → HasSum (fun p : tag ⁻¹' {q} =>
        (cast (congrArg (fun y : SectorWord 0 => VM y.1 0) p.property) (Y p.val)) F) (v q F)) ∧
      ∀ u : Side × ℕ → ∀ q : SectorWord 0, VM q.1 0,
        (∀ᶠ x in l, FiniteWindowCompensatedPlaneSeedFibres (w x) g (u x)) →
        ∀ q : SelectedScalarInputWord, Tendsto (fun x =>
          ∫⁻ y, referencePlanar_steinerWeight (κ/2) y
            ∂(u x ⟨q.1.val,q.2,Fin.elim0⟩ - v ⟨q.1.val,q.2,Fin.elim0⟩).variation) l (𝓝 0) := by
  classical
  intro t Side l w Z Q a kin Y tag hNative hz hZ hPrice
  let X (x : Side × ℕ) (k n : ℕ) (β : Fin (2*(k+1)) → Bool × Bool) :=
    (lift (w x) (n+1) Fin.elim0 β (.inl ⟨0,by omega⟩)).plane.map (fun y => t • y)
  let U (x : Side × ℕ) := auxiliaryCompensatedPlaneSeed D g (Z x) (X x)
  have hUlim (p : AuxiliaryCompensatedWord) :
      Tendsto (fun x => VectorMeasure.etvDist (U x p) (Y p)) l (𝓝 0) :=
    finiteWindow_auxiliaryCompensatedPlaneSeed_tendsto_native_of_cutoffLimits D g z
      A B hNative hz hZ p
  let : Nonempty Side := ⟨⟨_,le_rfl⟩⟩
  let : IsDirectedOrder Side := ⟨fun x y =>
    ⟨⟨max x.val y.val,x.property.trans (le_max_left _ _)⟩,le_max_left _ _,le_max_right _ _⟩⟩
  let : l.NeBot := by
    apply Filter.neBot_iff.2
    intro hh
    have hh' : ∀ᶠ _ : Side × ℕ in l, False := by rw [hh]; simp
    exact (eventually_curry_iff.mp hh').exists.choose_spec.exists.choose_spec
  have hPositive (p : AuxiliaryCompensatedWord) : 0 < (tag p).1 := by
    cases p <;> simp [tag,auxiliaryCompensatedSectorWord,auxiliaryCompensatedDegree]
  letI (p : AuxiliaryCompensatedWord) : Nonempty (Slots (auxiliaryCompensatedDegree p) 0) :=
    ⟨.inl ⟨0,hPositive p⟩⟩
  have hU : ∀ᶠ x in l, ∀ p, ∫⁻ y, referencePlanar_steinerWeight κ y ∂(U x p).variation ≤ e p := by
    filter_upwards [hPrice] with x hx p
    have ht : 0 < t := packet7InitialRadius_half_pos D
    apply seedPlanarPrice_le_of_auxiliaryVariation ht hκ.le
      (fun R => auxiliaryCompensatedMeasure (w x) g (t*R) (Z x) p) (U x p) (e p)
      (compensatedSeed_periodVariation (w x) g (Z x) p)
    intro T hT
    simpa only [show t*(T/t) = T by field_simp] using hx T p
  have hY (p : AuxiliaryCompensatedWord) :
      (∫⁻ y, referencePlanar_steinerWeight κ y ∂(Y p).variation) ≤ e p :=
    seedPlanarPrice_le_of_eventual_etvDist hκ.le (fun x => U x p) (Y p) (e p)
      (hUlim p) (hU.mono fun _ hx => hx p)
  have hYmass : nativeJetPlaneFamilyMass (fun p => (tag p).1) κ 1 1 1
      (fun p => selectedPlaneDirections ∘ (tag p).2.1) Y < ⊤ := by
    refine (ENNReal.tsum_le_tsum (g := e) fun p => ?_).trans_lt he
    simp only [Real.sqrt_one,one_pow,one_mul,mul_one,div_one,one_smul,ENNReal.ofReal_one]
    exact hY p
  obtain ⟨v,hv,_⟩ := finiteWindowPreparedPlaneFibreMass_of_gradedRows κ 1 1 hκ.le one_pos one_pos tag
    hPositive (fun p => selectedPlaneDirections ∘ (tag p).2.1) Y (fun _ => rfl) hYmass
  refine ⟨v,hv,?_⟩
  intro u hu
  have hAll (q' : SectorWord 0) (hq : 0 < q'.1) : Tendsto (fun x =>
      ∫⁻ y, referencePlanar_steinerWeight (κ/2) y ∂(u x q' - v q').variation) l (𝓝 0) := by
    let F := tag ⁻¹' {q'}
    let row (T : ∀ p, VM (tag p).1 0) (p : F) : VM q'.1 0 :=
      cast (congrArg (fun y : SectorWord 0 => VM y.1 0) p.property) (T p.val)
    let : Nonempty (Slots q'.1 0) := ⟨.inl ⟨0,hq⟩⟩
    let W := referencePlanar_steinerWeight (κ/2) (I := Slots q'.1 0)
    have hE : (∑' p : F, e p.val) ≠ ⊤ :=
      ((ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective e).trans_lt he).ne
    refine seedGroupedDifference_tendsto_of_primitivePrice (fun x => row (U x)) (row Y)
      (fun x => u x q') (v q') W
      (referencePlanar_steinerWeight_one_le (κ/2) (half_pos hκ).le) (fun p => e p.val)
      hE ?_ ?_ (hu.mono fun x hx => hx q') (hv q') ?_
    · filter_upwards [hU] with x hx p
      obtain ⟨p,hp⟩ := p
      change tag p = q' at hp
      subst q'
      exact (lintegral_mono (referencePlanar_steinerWeight_mono_parameter κ (κ/2) (by linarith))).trans (hx p)
    · intro p
      obtain ⟨p,hp⟩ := p
      change tag p = q' at hp
      subst q'
      exact (lintegral_mono (referencePlanar_steinerWeight_mono_parameter κ (κ/2) (by linarith))).trans (hY p)
    · intro p
      obtain ⟨p,hp⟩ := p
      change tag p = q' at hp
      subst q'
      exact finiteWindow_seedPlanarVariation_tendsto_halfSpatialReserve hκ (fun x => U x p) (Y p)
        (e p) ((ENNReal.le_tsum p).trans_lt he).ne (hU.mono fun _ hx => hx p) (hY p) (hUlim p)
  exact fun q => hAll ⟨q.1.val,q.2,Fin.elim0⟩ q.1.property.2

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
