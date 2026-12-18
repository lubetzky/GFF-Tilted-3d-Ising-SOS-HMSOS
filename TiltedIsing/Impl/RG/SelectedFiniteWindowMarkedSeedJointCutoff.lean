-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedSeedOrderPrice
public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedSeedVolumePassage
import TiltedIsing.Impl.RG.CoefficientRgSourceFlowGrowth
import all TiltedIsing.Impl.Reference.SelectedUVStart
import TiltedIsing.Impl.Reference.JointStepGuards
import TiltedIsing.Impl.RG.SelectedFiniteWindowCutoffFibreLimit
import TiltedIsing.Impl.RG.SelectedFiniteWindowPlanePriceLimit
import TiltedIsing.Impl.RG.SelectedFiniteWindowCalibratedSeedTorusVariation
import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedFibreVariation

/-! # A simultaneous field-degree cutoff table for the marked seed -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters PlaneContract

/-- Group the actual marked seed on every positive even field degree on
one cutoff tail. The argument uses the common weighted order price
before the grouping and keeps the same finite-cutoff table in all the
signed and weighted limits. -/
theorem finiteWindowMarkedUVWords_jointCutoff_of_orderPrice
    (D : AdaptedInfraredCutoffData) (g L : ℝ) (hL : 0 < L)
    (top : NativeUVC3TopDilation) (M : ℕ → ℕ) {m : ℕ} (B : Fin m → ℤˣ → ℂ)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (e : {f : ℕ // Even f ∧ 0 < f} → ℕ × (Fin m → ℤˣ) → ℝ≥0∞)
    (he : ∀ f, (∑' i, e f i) < ⊤)
    (V : (f : {f : ℕ // Even f ∧ 0 < f}) → (Fin f.val → Bool × Bool) →
      ℕ × (Fin m → ℤˣ) → VM f.val m) :
    let F := {f : ℕ // Even f ∧ 0 < f}
    let T := packet7InitialRadius D/2*L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
    let w (N : ℕ) : Window := ⟨D,L,hL,N⟩
    let row (N : ℕ) (f : F) (β : Fin f.val → Bool × Bool) (i : ℕ × (Fin m → ℤˣ)) :=
      finiteWindowMarkedUVRow (w N) g top (M N) f.property.2 B β i.1 i.2
    let W (f : F) (x : Pos f.val m) := referenceUV_torusSteinerWeight T κ x
    (∀ f β i, Tendsto (fun N => VectorMeasure.etvDist (row N f β i) (V f β i)) atTop (𝓝 0)) →
    (∀ᶠ N in atTop, ∀ f β i, (∫⁻ x, W f x ∂(row N f β i).variation) ≤ e f i) →
    ∃ (u : ℕ → (f : F) → (Fin f.val → Bool × Bool) → VM f.val m)
      (v : (f : F) → (Fin f.val → Bool × Bool) → VM f.val m),
      (∀ᶠ N in atTop, ∀ f β S, MeasurableSet S → HasSum (fun i => row N f β i S) (u N f β S)) ∧
      (∀ f β S, MeasurableSet S → HasSum (fun i => V f β i S) (v f β S)) ∧
      (∀ᶠ N in atTop, ∀ f β, (∫⁻ x, W f x ∂(u N f β).variation) ≤ ∑' i, e f i) ∧
      (∀ f β, (∫⁻ x, W f x ∂(v f β).variation) ≤ ∑' i, e f i) ∧
      ∀ f β, Tendsto (fun N => ∫⁻ x, W f x ∂(u N f β - v f β).variation) atTop (𝓝 0) := by
  classical
  intro F T w row W hLim hPrice
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  letI (f : F) : Nonempty (Slots f.val m) := ⟨.inl ⟨0,f.property.2⟩⟩
  have hW (f : F) (x : Pos f.val m) : 1 ≤ W f x :=
    referenceUV_torusSteinerWeight_one_le T κ hκ x
  let priced (N : ℕ) := ∀ f β i, (∫⁻ x, W f x ∂(row N f β i).variation) ≤ e f i
  have hGroup (N : ℕ) (h : priced N) (f : F) : ∃ y : (Fin f.val → Bool × Bool) → VM f.val m,
      (∀ β, (y β).variation ≤ Measure.sum (fun i => (row N f β i).variation)) ∧
      ∀ β S, MeasurableSet S → HasSum (fun i => row N f β i S) (y β S) := by
    have hFinite (β : Fin f.val → Bool × Bool) : (∑' i, (row N f β i).variation univ) ≠ ⊤ := by
      apply ne_top_of_le_ne_top (he f).ne
      refine ENNReal.tsum_le_tsum fun i => ?_
      rw [← lintegral_one]
      exact (lintegral_mono (hW f)).trans (h f β i)
    obtain ⟨y,hVar,hSigned,_⟩ := finiteWindowTransferUV_groupedMarkedWords_of_mass
      (w N) g top (M N) f.property.2 B hFinite
    exact ⟨y,hVar,hSigned⟩
  let u (N : ℕ) (f : F) : (Fin f.val → Bool × Bool) → VM f.val m :=
    if h : priced N then (hGroup N h f).choose else 0
  have hu : ∀ᶠ N in atTop, ∀ f β S, MeasurableSet S → HasSum (fun i => row N f β i S) (u N f β S) :=
    hPrice.mono fun N hN f => by
      simpa only [u,dite_eq_left (show priced N from hN)] using (hGroup N (show priced N from hN) f).choose_spec.2
  have huMass : ∀ᶠ N in atTop, ∀ f β, (∫⁻ x, W f x ∂(u N f β).variation) ≤ ∑' i, e f i := by
    filter_upwards [hPrice] with N hN f β
    have hVar : (u N f β).variation ≤ Measure.sum (fun i => (row N f β i).variation) := by
      simpa only [u,dite_eq_left (show priced N from hN)] using (hGroup N (show priced N from hN) f).choose_spec.1 β
    exact ((lintegral_mono' hVar le_rfl).trans_eq (lintegral_sum_measure _ _)).trans
      (ENNReal.tsum_le_tsum (hN f β))
  have hCut (f : F) (β : Fin f.val → Bool × Bool) :
      ∃ v : VM f.val m, (∀ S, MeasurableSet S → HasSum (fun i => V f β i S) (v S)) ∧
        (∫⁻ x, W f x ∂v.variation) ≤ ∑' i, e f i ∧
        Tendsto (fun N => ∫⁻ x, W f x ∂(u N f β - v).variation) atTop (𝓝 0) := by
    obtain ⟨C,_,hC⟩ := referencePlanar_torusSteinerWeight_bounded (I := Slots f.val m) T κ
    exact finiteWindowCutoffFibre_of_pricedRows (fun N => row N f β) (V f β) (fun N => u N f β)
      (W f) (hW f) (ENNReal.ofReal C) ENNReal.ofReal_ne_top hC (e f) (he f)
      (hPrice.mono fun _ h => h f β) (hLim f β) (hu.mono fun _ h => h f β)
  choose v hv hMass hTendsto using hCut
  exact ⟨u,v,hu,hv,huMass,hMass,hTendsto⟩

/-- On the selected top carrier, the marked seed can be chosen before
the field degree and the physical period. A common cutoff tail works
for the whole table, and each word converges to its signed plane fibre. The order limits
are retained for identifying that fibre with the receiver seed. -/
theorem finiteWindowMarkedUVWords_jointPeriod_withOrders_of_orderPrice
    (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ} (hm : 0 < m) (B : Fin m → ℤˣ → ℂ)
    (κ : ℝ) (hκ : 0 < κ)
    (e : {f : ℕ // Even f ∧ 0 < f} → ℕ × (Fin m → ℤˣ) → ℝ≥0∞)
    (he : ∀ f, (∑' i, e f i) < ⊤) :
    let s := packet7InitialRadius D/2
    let Side := {L : ℝ // max 1 s⁻¹ ≤ L}
    let F := {f : ℕ // Even f ∧ 0 < f}
    let T (L : Side) := s*L.val
    let w (L : Side) (N : ℕ) : Window :=
      ⟨D,L.val,zero_lt_one.trans_le ((le_max_left _ _).trans L.property),N⟩
    let W (ν : ℝ) (L : Side) (f : F) (x : Pos f.val m) :=
      letI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) (w L 0).pos⟩
      referenceUV_torusSteinerWeight (T L) ν x
    ∃ (k : ℤ), (2 : ℝ)^k ≤ s ∧ ∃ (top : NativeUVC3TopDilation),
      (∀ (L : ℝ), 0 < L → ∀ (N : ℕ) (q : ℤ × ℤ),
        (packet7C3Parameters D).uvCutoff L ((N : ℤ)+k+1) q = nativeUVC3TopCutoff (s*L) top N q) ∧
      let row (L : Side) (N : ℕ) (f : F) (β : Fin f.val → Bool × Bool) (i : ℕ × (Fin m → ℤˣ)) :=
        finiteWindowMarkedUVRow (w L N) g top ((N : ℤ)-k-1).toNat f.property.2 B β i.1 i.2
      ∀ (Z : Side → ℂ) (z : ℂ), 1+z ≠ 0 → Tendsto Z atTop (𝓝 z) →
      (∀ᶠ L : Side in atTop, 1+Z L ≠ 0 ∧ Tendsto (fun N => zAt (w L N) g 0) atTop (𝓝 (Z L))) →
      (∀ᶠ L : Side in atTop, ∀ᶠ N : ℕ in atTop, ∀ f β i,
        (∫⁻ x, W κ L f x ∂(row L N f β i).variation) ≤ e f i) →
      ∃ (u : Side → ℕ → (f : F) → (Fin f.val → Bool × Bool) → VM f.val m)
        (v : Side → (f : F) → (Fin f.val → Bool × Bool) → VM f.val m)
        (y : (f : F) → (Fin f.val → Bool × Bool) → VM f.val m),
        (∀ᶠ L : Side in atTop,
          (∀ᶠ N : ℕ in atTop,
            (∀ f β S, MeasurableSet S → HasSum (fun i => row L N f β i S) (u L N f β S)) ∧
            ∀ f β, (∫⁻ x, W κ L f x ∂(u L N f β).variation) ≤ ∑' i, e f i) ∧
          (∀ f β, (∫⁻ x, W κ L f x ∂(v L f β).variation) ≤ ∑' i, e f i) ∧
          ∀ f β, Tendsto (fun N => ∫⁻ x, W κ L f x ∂(u L N f β - v L f β).variation) atTop (𝓝 0)) ∧
        ∀ f β, (∫⁻ x, referencePlanar_steinerWeight κ x ∂(y f β).variation) ≤ ∑' i, e f i ∧
          Tendsto (fun L => ∫⁻ x, W (κ/2) L f x ∂(v L f β - y f β).variation) atTop (𝓝 0) ∧
          ∃ (R : (ℕ × (Fin m → ℤˣ)) → Side → VM f.val m)
            (S : (ℕ × (Fin m → ℤˣ)) → VM f.val m),
            (∀ᶠ L : Side in atTop, ∀ i, Tendsto
              (fun N => VectorMeasure.etvDist (row L N f β i) (R i L)) atTop (𝓝 0)) ∧
            (∀ i, Tendsto (fun L => VectorMeasure.etvDist (R i L) (S i)) atTop (𝓝 0)) ∧
            ∀ E, MeasurableSet E → HasSum (fun i => S i E) (y f β E) := by
  classical
  intro s Side F T w W
  let base := max 1 s⁻¹
  have hSide : (atTop : Filter Side) = comap (Subtype.val : Side → ℝ) atTop := atTop_Ici_eq base
  letI : (atTop : Filter Side).IsCountablyGenerated := hSide ▸ inferInstance
  letI : (atTop : Filter Side).NeBot := hSide ▸ comap_neBot_iff_frequently.2
    ((frequently_atTop.2 fun C => ⟨max base C,le_max_right _ _,⟨⟨_,le_max_left _ _⟩,rfl⟩⟩))
  obtain ⟨k,hk,top,hTop,hRow⟩ := finiteWindowMarkedUVRow_cutoff_then_volume D g
  refine ⟨k,hk,top,hTop,?_⟩
  intro row Z z hz hZ hRatio hPrice
  letI (f : F) : Nonempty (Slots f.val m) := ⟨.inl ⟨0,f.property.2⟩⟩
  have hOrder (f : F) (β : Fin f.val → Bool × Bool) (i : ℕ × (Fin m → ℤˣ)) :=
    hRow (show 2 ≤ f.val by
      obtain ⟨n,hn⟩ := f.property.1
      have := f.property.2
      omega) hm B β i.1 i.2 Z z hz hZ
  choose R S _ hCut hPeriod using hOrder
  let guard (L : Side) := (1+Z L ≠ 0 ∧ Tendsto (fun N => zAt (w L N) g 0) atTop (𝓝 (Z L))) ∧
    (∀ᶠ N : ℕ in atTop, ∀ f β i, (∫⁻ x, W κ L f x ∂(row L N f β i).variation) ≤ e f i)
  have hGood : ∀ᶠ L in atTop, guard L := hRatio.and hPrice
  have hGrouped (L : Side) (h : guard L) :=
    finiteWindowMarkedUVWords_jointCutoff_of_orderPrice D g L.val (w L 0).pos top
      (fun N => ((N : ℤ)-k-1).toNat) B κ hκ.le e he (fun f β i => R f β i L)
      (fun f β i => (hCut f β i L h.1.1 h.1.2).2) h.2
  let u (L : Side) :=
    if h : guard L then (hGrouped L h).choose else fun _ _ _ => 0
  let v (L : Side) :=
    if h : guard L then (hGrouped L h).choose_spec.choose else fun _ _ => 0
  have hSigned : ∀ᶠ L in atTop, ∀ f β S, MeasurableSet S →
      HasSum (fun i => R f β i L S) (v L f β S) :=
    hGood.mono fun L h =>
      by simpa only [v,dite_eq_left h] using (hGrouped L h).choose_spec.choose_spec.2.1
  have hMass : ∀ᶠ L in atTop, ∀ f β, (∫⁻ x, W κ L f x ∂(v L f β).variation) ≤ ∑' i, e f i :=
    hGood.mono fun L h =>
      by simpa only [v,dite_eq_left h] using (hGrouped L h).choose_spec.choose_spec.2.2.2.1
  have hRawMass : ∀ᶠ L in atTop, ∀ f β i, (R f β i L).variation univ ≤ e f i := by
    filter_upwards [hGood] with L h f β i
    have hLim := (hCut f β i L h.1.1 h.1.2).2
    have ht := hLim.add (tendsto_const_nhds (x := e f i))
    rw [zero_add] at ht
    apply ge_of_tendsto ht
    filter_upwards [h.2] with N hN
    have hW : ∀ x, 1 ≤ W κ L f x := by
      letI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) (w L 0).pos⟩
      exact referenceUV_torusSteinerWeight_one_le (T L) κ hκ.le
    have hRowMass : (row L N f β i).variation univ ≤ e f i := by
      rw [← lintegral_one]
      exact (lintegral_mono hW).trans (hN f β i)
    have hTri := VectorMeasure.etvDist_triangle (R f β i L) (row L N f β i) 0
    rw [VectorMeasure.etvDist_zero_right, VectorMeasure.etvDist_zero_right,
      VectorMeasure.etvDist_comm (R f β i L) (row L N f β i)] at hTri
    exact hTri.trans (add_le_add le_rfl hRowMass)
  have hPlaneRawMass (f : F) (β : Fin f.val → Bool × Bool) (i : ℕ × (Fin m → ℤˣ)) :
      (S f β i).variation univ ≤ e f i := by
    have ht := (hPeriod f β i).add (tendsto_const_nhds (x := e f i))
    rw [zero_add] at ht
    apply ge_of_tendsto ht
    filter_upwards [hRawMass] with L hL
    have hTri := VectorMeasure.etvDist_triangle (S f β i) (R f β i L) 0
    rw [VectorMeasure.etvDist_zero_right, VectorMeasure.etvDist_zero_right,
      VectorMeasure.etvDist_comm (S f β i) (R f β i L)] at hTri
    exact hTri.trans (add_le_add le_rfl (hL f β i))
  choose y hy using fun f β => exists_receivingWord_of_historyMass (S f β)
    ((ENNReal.tsum_le_tsum (hPlaneRawMass f β)).trans_lt (he f)).ne
  refine ⟨u,v,y,?_,?_⟩
  · filter_upwards [hGood] with L h
    obtain ⟨hN,_,hUMass,hVMass,hLim⟩ := (hGrouped L h).choose_spec.choose_spec
    simp only [u,v,dite_eq_left h]
    exact ⟨hN.and hUMass,hVMass,hLim⟩
  intro f β
  have hCompare : Tendsto (fun L => VectorMeasure.etvDist (v L f β) (y f β)) atTop (𝓝 0) := by
    simpa only [VectorMeasure.etvDist,lintegral_one] using
      receivingWord_weightedVariation_tendsto_of_setwise_envelope (fun (_ : Side) _ => 1)
        (fun L i => R f β i L) (S f β) (fun L => v L f β) (y f β) (fun i => e f i + e f i)
        (by rw [ENNReal.tsum_add]; exact ENNReal.add_ne_top.mpr ⟨(he f).ne,(he f).ne⟩)
        (hSigned.mono fun _ h => h f β) (hy f β) (Eventually.of_forall fun _ _ => le_rfl)
        (hRawMass.mono fun L h i => by
          rw [lintegral_one]
          exact (VectorMeasure.variation_sub_le univ).trans
            (by rw [Measure.add_apply]; exact add_le_add (h f β i) (hPlaneRawMass f β i)))
        (fun i => by simpa only [VectorMeasure.etvDist,lintegral_one] using hPeriod f β i)
  let Tpos (L : Side) : Ioi (0 : ℝ) := ⟨T L,mul_pos (packet7InitialRadius_half_pos D) (w L 0).pos⟩
  have hT : Tendsto (fun L => (Tpos L).val) atTop atTop :=
    (hSide ▸ tendsto_comap : Tendsto (Subtype.val : Side → ℝ) atTop atTop).const_mul_atTop
      (packet7InitialRadius_half_pos D)
  have hRev : Tendsto (fun L => (y f β - v L f β).variation univ) atTop (𝓝 0) :=
    hCompare.congr fun L => VectorMeasure.etvDist_comm (v L f β) (y f β)
  have hPlane := finiteWindowPlaneSteiner_mass_le_of_periodVariation Tpos hT 1 κ one_pos hκ.le
    (fun L => v L f β) (y f β) hRev (∑' i, e f i)
  simp only [one_mul,one_smul] at hPlane
  have hPlaneMass := hPlane (hMass.mono fun L h => h f β)
  refine ⟨hPlaneMass, ?_, R f β, S f β, ?_, hPeriod f β, hy f β⟩
  · apply finiteWindow_torusVariation_tendsto_halfSpatialReserve (fun L : Side => T L)
      (fun L => (Tpos L).property) hκ (fun L => v L f β) (y f β) (∑' i, e f i) (he f).ne ?_ hCompare
    filter_upwards [hMass] with L hL
    letI : Fact (0 < T L) := ⟨(Tpos L).property⟩
    exact ⟨hL f β, (lintegral_mono fun x =>
      referencePlanar_torusSteinerWeight_le_planar (T L) κ hκ.le x).trans hPlaneMass⟩
  · exact hGood.mono fun L h i => (hCut f β i L h.1.1 h.1.2).2

/-- The joint marked seed with the common price and signed window reads. -/
theorem finiteWindowMarkedUVWords_jointPeriod_of_orderPrice
    (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ} (hm : 0 < m) (B : Fin m → ℤˣ → ℂ)
    (κ : ℝ) (hκ : 0 < κ)
    (e : {f : ℕ // Even f ∧ 0 < f} → ℕ × (Fin m → ℤˣ) → ℝ≥0∞)
    (he : ∀ f, (∑' i, e f i) < ⊤) :
    let s := packet7InitialRadius D/2
    let Side := {L : ℝ // max 1 s⁻¹ ≤ L}
    let F := {f : ℕ // Even f ∧ 0 < f}
    let T (L : Side) := s*L.val
    let w (L : Side) (N : ℕ) : Window :=
      ⟨D,L.val,zero_lt_one.trans_le ((le_max_left _ _).trans L.property),N⟩
    let W (ν : ℝ) (L : Side) (f : F) (x : Pos f.val m) :=
      letI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) (w L 0).pos⟩
      referenceUV_torusSteinerWeight (T L) ν x
    ∃ (k : ℤ), (2 : ℝ)^k ≤ s ∧ ∃ (top : NativeUVC3TopDilation),
      (∀ (L : ℝ), 0 < L → ∀ (N : ℕ) (q : ℤ × ℤ),
        (packet7C3Parameters D).uvCutoff L ((N : ℤ)+k+1) q = nativeUVC3TopCutoff (s*L) top N q) ∧
      let row (L : Side) (N : ℕ) (f : F) (β : Fin f.val → Bool × Bool) (i : ℕ × (Fin m → ℤˣ)) :=
        finiteWindowMarkedUVRow (w L N) g top ((N : ℤ)-k-1).toNat f.property.2 B β i.1 i.2
      ∀ (Z : Side → ℂ) (z : ℂ), 1+z ≠ 0 → Tendsto Z atTop (𝓝 z) →
      (∀ᶠ L : Side in atTop, 1+Z L ≠ 0 ∧ Tendsto (fun N => zAt (w L N) g 0) atTop (𝓝 (Z L))) →
      (∀ᶠ L : Side in atTop, ∀ᶠ N : ℕ in atTop, ∀ f β i,
        (∫⁻ x, W κ L f x ∂(row L N f β i).variation) ≤ e f i) →
      ∃ (u : Side → ℕ → (f : F) → (Fin f.val → Bool × Bool) → VM f.val m)
        (v : Side → (f : F) → (Fin f.val → Bool × Bool) → VM f.val m)
        (y : (f : F) → (Fin f.val → Bool × Bool) → VM f.val m),
        (∀ᶠ L : Side in atTop,
          (∀ᶠ N : ℕ in atTop,
            (∀ f β S, MeasurableSet S → HasSum (fun i => row L N f β i S) (u L N f β S)) ∧
            ∀ f β, (∫⁻ x, W κ L f x ∂(u L N f β).variation) ≤ ∑' i, e f i) ∧
          (∀ f β, (∫⁻ x, W κ L f x ∂(v L f β).variation) ≤ ∑' i, e f i) ∧
          ∀ f β, Tendsto (fun N => ∫⁻ x, W κ L f x ∂(u L N f β - v L f β).variation) atTop (𝓝 0)) ∧
        ∀ f β, (∫⁻ x, referencePlanar_steinerWeight κ x ∂(y f β).variation) ≤ ∑' i, e f i ∧
          Tendsto (fun L => ∫⁻ x, W (κ/2) L f x ∂(v L f β - y f β).variation) atTop (𝓝 0) := by
  intro s Side F T w W
  obtain ⟨k, hk, top, hTop, H⟩ :=
    finiteWindowMarkedUVWords_jointPeriod_withOrders_of_orderPrice D g hm B κ hκ e he
  refine ⟨k, hk, top, hTop, ?_⟩
  intro row Z z hz hZ hRatio hPrice
  obtain ⟨u, v, y, hCut, hPlane⟩ := H Z z hz hZ hRatio hPrice
  exact ⟨u, v, y, hCut, fun f β => ⟨(hPlane f β).1, (hPlane f β).2.1⟩⟩

/-- The calibrated UV orders supply a joint field-degree seed on the
selected chart. The finite-cutoff table has one large-cutoff threshold
at each physical period, and the three tables share the same geometric
degree price from the UV estimate. -/
theorem selectedFiniteWindowMarkedUVJointSeedWithOrders_of_ratioPassages
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ κ d : ℝ, 0 < κ ∧ 0 < d ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      let D := packet7C3SelectedChart P i
      let t := packet7InitialRadius D/2
      let Side := {L : ℝ // max 1 t⁻¹ ≤ L}
      let F := {f : ℕ // Even f ∧ 0 < f}
      let w (L : Side) (N : ℕ) : Window :=
        ⟨D,L.val,zero_lt_one.trans_le ((le_max_left _ _).trans L.property),N⟩
      ∀ (Z : ℝ → ℂ) (z : ℂ), ‖z‖ ≤ 1/201 → Tendsto Z atTop (𝓝 z) →
        (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
          Tendsto (fun M => zAt ⟨D,L,hL,M⟩ g 0) atTop (𝓝 (Z L))) →
      ∀ {m : ℕ}, 0 < m → ∀ B : Fin m → ℤˣ → ℂ, ∃ C : ℝ≥0∞, C < ⊤ ∧
      let e (f : F) := (ENNReal.ofReal (ρ^f.val))⁻¹ * C
      let weight (ν : ℝ) (L : Side) (f : F) (x : Pos f.val m) :=
        letI : Fact (0 < t*L.val) := ⟨mul_pos (packet7InitialRadius_half_pos D) (w L 0).pos⟩
        referenceUV_torusSteinerWeight (t*L.val) ν x
      ∃ (k : ℤ) (top : NativeUVC3TopDilation)
        (u : Side → ℕ → (f : F) → (Fin f.val → Bool × Bool) → VM f.val m)
        (v : Side → (f : F) → (Fin f.val → Bool × Bool) → VM f.val m)
        (y : (f : F) → (Fin f.val → Bool × Bool) → VM f.val m),
        (2 : ℝ)^k ≤ t ∧
        (∀ L : ℝ, 0 < L → ∀ (N : ℕ) (n : ℤ × ℤ),
          (packet7C3Parameters D).uvCutoff L ((N : ℤ)+k+1) n = nativeUVC3TopCutoff (t*L) top N n) ∧
        (∀ᶠ L : Side in atTop,
          (∀ᶠ N : ℕ in atTop,
            (∀ (f : F) (β : Fin f.val → Bool × Bool), (∑' p : ℕ × (Fin m → ℤˣ),
              (finiteWindowMarkedUVRow (w L N) g top ((N : ℤ)-k-1).toNat f.property.2 B β p.1 p.2).variation
                univ) ≠ ⊤) ∧
            (∀ f β S, MeasurableSet S → HasSum (fun p : ℕ × (Fin m → ℤˣ) =>
              finiteWindowMarkedUVRow (w L N) g top ((N : ℤ)-k-1).toNat f.property.2 B β p.1 p.2 S)
                (u L N f β S)) ∧
            ∀ f β, (∫⁻ x, weight κ L f x ∂(u L N f β).variation) ≤ e f) ∧
          (∀ f β, (∫⁻ x, weight κ L f x ∂(v L f β).variation) ≤ e f) ∧
          ∀ f β, Tendsto (fun N => ∫⁻ x, weight κ L f x ∂(u L N f β - v L f β).variation) atTop (𝓝 0)) ∧
        ∀ f β, (∫⁻ x, referencePlanar_steinerWeight κ x ∂(y f β).variation) ≤ e f ∧
          Tendsto (fun L => ∫⁻ x, weight (κ/2) L f x ∂(v L f β - y f β).variation) atTop (𝓝 0) ∧
          ∃ (R : (ℕ × (Fin m → ℤˣ)) → Side → VM f.val m)
            (S : (ℕ × (Fin m → ℤˣ)) → VM f.val m),
            (∀ᶠ L : Side in atTop, ∀ p, Tendsto (fun N => VectorMeasure.etvDist
              (finiteWindowMarkedUVRow (w L N) g top ((N : ℤ)-k-1).toNat f.property.2 B β p.1 p.2)
              (R p L)) atTop (𝓝 0)) ∧
            (∀ p, Tendsto (fun L => VectorMeasure.etvDist (R p L) (S p)) atTop (𝓝 0)) ∧
            ∀ E, MeasurableSet E → HasSum (fun p => S p E) (y f β E) := by
  classical
  let K := Icc (s.val/(4*(1+b*s.val))) (1/2 : ℝ)
  have hK : K ⊆ Ioi 0 := fun _ hx => lt_of_lt_of_le
    (div_pos s.property (mul_pos (by norm_num)
      (add_pos_of_pos_of_nonneg one_pos (mul_nonneg P.hb.le s.property.le)))) hx.1
  obtain ⟨κ,δ,σ,A,hκ,hδ,hσ,_,hA,H⟩ := finiteWindowMarkedUV_orders_on_compact K isCompact_Icc hK ρ hρ
  let ε := (min δ 1).toReal
  have hε : 0 < ε := ENNReal.toReal_pos (lt_min hδ (by norm_num)).ne'
    ((min_le_right δ 1).trans_lt ENNReal.one_lt_top).ne
  refine ⟨κ,ε*s.val^2,hκ,mul_pos hε (pow_pos s.property 2),?_⟩
  intro i g hg D t Side F w Z z hz hZ hCut m hm B
  let Q := packet7C3Parameters D
  let cal (ω : Fin m → ℤˣ) : ℂ := (m.factorial : ℂ) *
    (∏ i, ((t : ℂ)*Q.sqrtDisc*packet9InitialDensity D g (ω i))⁻¹) * ∏ i, B i (ω i)
  let C₀ := ∑ ω, ‖cal ω‖ₑ
  have hC₀ : C₀ < ⊤ := ENNReal.sum_lt_top.mpr fun _ _ => enorm_lt_top
  let price (r : ℕ) := (1/2 : ℝ≥0∞)^r * (C₀*((σ^m)⁻¹*A))
  have hPrice : (∑' r, price r) < ⊤ := by
    unfold price
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_lt_top (tsum_geometric_lt_top.mpr (by norm_num [ENNReal.div_lt_iff]))
      (ENNReal.mul_lt_top hC₀ (ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr (pow_ne_zero _ hσ.ne')).lt_top hA))
  let C := (Fintype.card (Fin m → ℤˣ) : ℝ≥0∞) * ∑' r, price r
  have hC : C < ⊤ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hPrice
  refine ⟨C,hC,?_⟩
  let priceWord (f : F) (p : ℕ × (Fin m → ℤˣ)) := (ENNReal.ofReal (ρ^f.val))⁻¹ * price p.1
  have hPriceWord (f : F) : (∑' p, priceWord f p) = (ENNReal.ofReal (ρ^f.val))⁻¹*C := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_prod']
    simp only [C,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,ENNReal.tsum_mul_left]
  have hPriceWordTop (f : F) : (∑' p, priceWord f p) < ⊤ := by
    rw [hPriceWord]
    exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (pow_pos hρ _)).ne').lt_top hC
  have hWidth : t ∈ K := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  have hgδ : ‖(g : ℂ)/(Q.discriminant : ℂ)‖ₑ ≤ δ := by
    have hγ := norm_selected_div_discriminant_le P i (g : ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs] at hγ
    have h₁ : ‖(g : ℂ)/(Q.discriminant : ℂ)‖ ≤ ε :=
      hγ.trans ((div_le_iff₀ (pow_pos s.property 2)).mpr hg.le)
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal h₁).trans ((ENNReal.ofReal_toReal
      ((min_le_right δ 1).trans_lt ENNReal.one_lt_top).ne).le.trans (min_le_left ..))
  have hTop : Tendsto (Subtype.val : Side → ℝ) atTop atTop := (atTop_Ici_eq (max 1 t⁻¹)) ▸ tendsto_comap
  have hZsmall : ∀ᶠ L : Side in atTop, ‖Z L.val‖ < 1/4 :=
    (hZ.norm.comp hTop).eventually (Iio_mem_nhds (hz.trans_lt (by norm_num)))
  have hCut' : ∀ᶠ L : Side in atTop,
      ‖Z L.val‖ < 1/4 ∧ Tendsto (fun N => zAt (w L N) g 0) atTop (𝓝 (Z L.val)) := by
    filter_upwards [hZsmall,hTop.eventually hCut] with L hL h
    exact ⟨hL,h (w L 0).pos⟩
  have hζ (x : ℂ) (hx : ‖x‖ < 1/4) : 1+x ≠ 0 := by
    apply ne_zero_of_norm_sub_one_lt_one
    simpa only [add_sub_cancel_left] using hx.trans (by norm_num : (1:ℝ)/4 < 1)
  obtain ⟨k,hk,top,hLift,HSeed⟩ := finiteWindowMarkedUVWords_jointPeriod_withOrders_of_orderPrice D g hm B κ hκ
    priceWord hPriceWordTop
  let row (L : Side) (N : ℕ) (f : F) (β : Fin f.val → Bool × Bool) (p : ℕ × (Fin m → ℤˣ)) :=
    finiteWindowMarkedUVRow (w L N) g top ((N : ℤ)-k-1).toNat f.property.2 B β p.1 p.2
  let weight (L : Side) (f : F) (x : Pos f.val m) :=
    letI : Fact (0 < t*L.val) := ⟨mul_pos (packet7InitialRadius_half_pos D) (w L 0).pos⟩
    referenceUV_torusSteinerWeight (t*L.val) κ x
  have hSeedPrice : ∀ᶠ L : Side in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ f β p, (∫⁻ x, weight L f x ∂(row L N f β p).variation) ≤ priceWord f p := by
    filter_upwards [hCut'] with L hL
    filter_upwards [hL.2.norm.eventually (Iio_mem_nhds (hL.1.trans (by norm_num : (1:ℝ)/4 < 1/2)))]
      with N hN f β p
    have hSize : 1 ≤ t*L.val := by
      rw [mul_comm t L.val, ← div_le_iff₀ (show 0 < t from packet7InitialRadius_half_pos D),one_div]
      exact (le_max_right ..).trans L.property
    letI : Fact (0 < t*L.val) := ⟨mul_pos (packet7InitialRadius_half_pos D) (w L N).pos⟩
    letI : Fact (0 < (1 : ℝ)*(t*L.val)) := ⟨by simpa only [one_mul] using (Fact.out : 0 < t*L.val)⟩
    let μ := finiteWindowMarkedUVRow (w L N) g top ((N : ℤ)-k-1).toNat f.property.2 B β p.1 p.2
    have hMass := (H (w L N) g top ((N : ℤ)-k-1).toNat f.property.2 f.property.1 B C₀
      hWidth hSize hgδ ((norm_inv_one_add_le _ hN.le).trans (by linarith)) hC₀
      (fun ω => Finset.single_le_sum (f := fun χ => ‖cal χ‖ₑ) (fun _ _ => zero_le) (Finset.mem_univ ω))).2 p.1
    have hTerm : nativeJetMass (t*L.val) κ ρ 1 1 (fun _ => []) μ ≤ price p.1 :=
      (Finset.single_le_sum (f := fun β => nativeJetMass (t*L.val) κ ρ 1 1 (fun _ => [])
        (finiteWindowMarkedUVRow (w L N) g top ((N : ℤ)-k-1).toNat f.property.2 B β p.1 p.2))
        (fun _ _ => zero_le) (Finset.mem_univ β)).trans
        ((Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ p.2)).trans hMass)
    let c := ENNReal.ofReal (ρ^f.val)
    have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hρ _)).ne'
    have hScaled := mul_le_mul' (le_refl (a := c⁻¹)) hTerm
    simp only [nativeJetMass,Real.sqrt_one,one_pow,mul_one,one_mul,div_one,one_smul] at hScaled
    rwa [← mul_assoc, ENNReal.inv_mul_cancel hc ENNReal.ofReal_ne_top, one_mul] at hScaled
  obtain ⟨u,v,y,hUV,hPlane⟩ := HSeed (fun L : Side => Z L.val) z
    (hζ z (hz.trans_lt (by norm_num))) (hZ.comp hTop)
    (hCut'.mono fun L hL => ⟨hζ _ hL.1,hL.2⟩) hSeedPrice
  refine ⟨k,top,u,v,y,hk,hLift,?_,?_⟩
  · filter_upwards [hUV,hSeedPrice] with L hL hP
    refine ⟨(hL.1.and hP).mono fun N hN => ⟨?_,hN.1.1,fun f β => ?_⟩,fun f β => ?_,hL.2.2⟩
    · intro f β
      letI : Nonempty (Slots f.val m) := ⟨.inl ⟨0,f.property.2⟩⟩
      letI : Fact (0 < t*L.val) := ⟨mul_pos (packet7InitialRadius_half_pos D) (w L N).pos⟩
      have hW (x : Pos f.val m) : 1 ≤ weight L f x :=
        referenceUV_torusSteinerWeight_one_le (t*L.val) κ hκ.le x
      refine ne_top_of_le_ne_top (hPriceWordTop f).ne (ENNReal.tsum_le_tsum fun p => ?_)
      change (row L N f β p).variation univ ≤ priceWord f p
      rw [← lintegral_one]
      exact (lintegral_mono hW).trans (hN.2 f β p)
    · rw [← hPriceWord]
      exact hN.1.2 f β
    · rw [← hPriceWord]
      exact hL.2.1 f β
  · intro f β
    simpa only [hPriceWord f] using hPlane f β

/-- The selected marked seed and its two weighted limits. -/
theorem selectedFiniteWindowMarkedUVJointSeed_of_ratioPassages
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ κ d : ℝ, 0 < κ ∧ 0 < d ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      let D := packet7C3SelectedChart P i
      let t := packet7InitialRadius D/2
      let Side := {L : ℝ // max 1 t⁻¹ ≤ L}
      let F := {f : ℕ // Even f ∧ 0 < f}
      let w (L : Side) (N : ℕ) : Window :=
        ⟨D,L.val,zero_lt_one.trans_le ((le_max_left _ _).trans L.property),N⟩
      ∀ (Z : ℝ → ℂ) (z : ℂ), ‖z‖ ≤ 1/201 → Tendsto Z atTop (𝓝 z) →
        (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
          Tendsto (fun M => zAt ⟨D,L,hL,M⟩ g 0) atTop (𝓝 (Z L))) →
      ∀ {m : ℕ}, 0 < m → ∀ B : Fin m → ℤˣ → ℂ, ∃ C : ℝ≥0∞, C < ⊤ ∧
      let e (f : F) := (ENNReal.ofReal (ρ^f.val))⁻¹ * C
      let weight (ν : ℝ) (L : Side) (f : F) (x : Pos f.val m) :=
        letI : Fact (0 < t*L.val) := ⟨mul_pos (packet7InitialRadius_half_pos D) (w L 0).pos⟩
        referenceUV_torusSteinerWeight (t*L.val) ν x
      ∃ (k : ℤ) (top : NativeUVC3TopDilation)
        (u : Side → ℕ → (f : F) → (Fin f.val → Bool × Bool) → VM f.val m)
        (v : Side → (f : F) → (Fin f.val → Bool × Bool) → VM f.val m)
        (y : (f : F) → (Fin f.val → Bool × Bool) → VM f.val m),
        (2 : ℝ)^k ≤ t ∧
        (∀ L : ℝ, 0 < L → ∀ (N : ℕ) (n : ℤ × ℤ),
          (packet7C3Parameters D).uvCutoff L ((N : ℤ)+k+1) n = nativeUVC3TopCutoff (t*L) top N n) ∧
        (∀ᶠ L : Side in atTop,
          (∀ᶠ N : ℕ in atTop,
            (∀ (f : F) (β : Fin f.val → Bool × Bool), (∑' p : ℕ × (Fin m → ℤˣ),
              (finiteWindowMarkedUVRow (w L N) g top ((N : ℤ)-k-1).toNat f.property.2 B β p.1 p.2).variation
                univ) ≠ ⊤) ∧
            (∀ f β S, MeasurableSet S → HasSum (fun p : ℕ × (Fin m → ℤˣ) =>
              finiteWindowMarkedUVRow (w L N) g top ((N : ℤ)-k-1).toNat f.property.2 B β p.1 p.2 S)
                (u L N f β S)) ∧
            ∀ f β, (∫⁻ x, weight κ L f x ∂(u L N f β).variation) ≤ e f) ∧
          (∀ f β, (∫⁻ x, weight κ L f x ∂(v L f β).variation) ≤ e f) ∧
          ∀ f β, Tendsto (fun N => ∫⁻ x, weight κ L f x ∂(u L N f β - v L f β).variation) atTop (𝓝 0)) ∧
        ∀ f β, (∫⁻ x, referencePlanar_steinerWeight κ x ∂(y f β).variation) ≤ e f ∧
          Tendsto (fun L => ∫⁻ x, weight (κ/2) L f x ∂(v L f β - y f β).variation) atTop (𝓝 0) := by
  obtain ⟨κ,d,hκ,hd,hSeed⟩ := selectedFiniteWindowMarkedUVJointSeedWithOrders_of_ratioPassages P ρ hρ
  refine ⟨κ,d,hκ,hd,?_⟩
  intro i g hg D t Side F w Z z hz hZ hCut m hm B
  obtain ⟨C,hC,k,top,u,v,y,hk,hTop,hUV,hPlane⟩ := hSeed i g hg Z z hz hZ hCut hm B
  exact ⟨C,hC,k,top,u,v,y,hk,hTop,hUV,fun f β => ⟨(hPlane f β).1,(hPlane f β).2.1⟩⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
