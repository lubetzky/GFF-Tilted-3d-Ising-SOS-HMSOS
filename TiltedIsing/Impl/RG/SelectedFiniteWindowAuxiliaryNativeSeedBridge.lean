-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryNativeCalibration
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryCompensatedCutoff
public import TiltedIsing.Impl.Reference.PositionOrdinarySeedIdentification
import TiltedIsing.Impl.RG.SelectedFiniteWindowWrappedVariationLimit
import all TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryLiftLimit
import all TiltedIsing.Impl.RG.ReferenceUVTorusDilationMeasure

/-! # Signed identification of the cutoff-limiting auxiliary bare word -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.RG.Packet3

/-- At a fixed physical period the signed wrap of the actual auxiliary
cutoff limit is the normalized native cutoff limit. Both convergence
assumptions use the same ordered colours and pin. -/
theorem finiteWindow_auxiliaryPositiveLimit_wrap_eq_native_of_cutoffLimits
    (D : AdaptedInfraredCutoffData) {L : ℝ}
    (hL : 1 ≤ L) (hSize : 1 ≤ (packet7InitialRadius D/2)*L)
    (g : ℝ) (z : ℂ) (k n : ℕ)
    (β : Fin (2*(k+1)) → Bool × Bool) (ν U : VM (2*(k+1)) 0) :
    let s := packet7InitialRadius D/2
    let T := s*L
    let hs := packet7InitialRadius_half_pos D
    let hT := zero_lt_one.trans_le hSize
    letI : Fact (0 < T) := ⟨hT⟩
    let o : Slots (2*(k+1)) 0 := .inl ⟨0,by omega⟩
    Tendsto (fun N : ℕ => VectorMeasure.etvDist
      (lift ⟨D,L,zero_lt_one.trans_le hL,N⟩ (n+1) Fin.elim0 β o).plane ν) atTop (𝓝 0) →
    (∀ top, Tendsto (fun M => VectorMeasure.etvDist
      (nativeUVC3TopCoefficient T s hT hs top 0 M (n+1) Fin.elim0 β o) U)
      atTop (𝓝 0)) →
    referenceUV_wrappedCoefficientReanchor T o
      (auxiliaryPositiveBareWordFactor D g z k n β • ν.map (fun x => s • x)) =
      ((1+z)⁻¹^(k+1) * ((g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ))^(n+1)) • U := by
  intro s T hs hT o hLift hNative
  obtain ⟨V, _, hV, hWrap⟩ := finiteWindow_auxiliaryPositiveWord_cutoff_wrap_eq_of_nativeOrderLimit
    D hL hSize g z k n β U hNative
  have h : Tendsto (fun N : ℕ => VectorMeasure.etvDist
      (lift ⟨D,L,zero_lt_one.trans_le hL,N⟩ (n+1) Fin.elim0 β o).plane ν +
      VectorMeasure.etvDist
        (lift ⟨D,L,zero_lt_one.trans_le hL,N⟩ (n+1) Fin.elim0 β o).plane V) atTop (𝓝 0) := by
    simpa only [zero_add] using hLift.add hV
  have he : ν = V := by
    apply (VectorMeasure.etvDist_eq_zero_iff _ _).mp
    refine le_antisymm (ge_of_tendsto h (Eventually.of_forall fun N => ?_)) zero_le
    rw [VectorMeasure.etvDist_comm
      (lift ⟨D,L,zero_lt_one.trans_le hL,N⟩ (n+1) Fin.elim0 β o).plane ν]
    exact VectorMeasure.etvDist_triangle _ _ _
  rw [he]
  exact hWrap

/-- The plane limit of an actual positive auxiliary word agrees, after
reanchoring and field conversion, with the native signed seed order. -/
theorem finiteWindow_auxiliaryPositivePlane_eq_native_of_cutoffLimits
    (D : AdaptedInfraredCutoffData) (g : ℝ) (z : ℂ) (k n : ℕ)
    (β : Fin (2*(k+1)) → Bool × Bool)
    (ν : VM (2*(k+1)) 0) [IsFiniteMeasure ν.variation]
    (V W : ℕ → VM (2*(k+1)) 0) :
    let s := packet7InitialRadius D/2
    let hs := packet7InitialRadius_half_pos D
    let S := {L : ℝ // max 1 s⁻¹ ≤ L}
    let o : Slots (2*(k+1)) 0 := .inl ⟨0,by omega⟩
    let w (p : S × ℕ) : Window :=
      ⟨D,p.1.val,zero_lt_one.trans_le ((le_max_left _ _).trans p.1.property),p.2⟩
    OrdinaryUVSeedOrderLimits s hs (2*(k+1)) (by omega) β V W →
    Tendsto (fun p : S × ℕ => VectorMeasure.etvDist
      (lift (w p) (n+1) Fin.elim0 β o).plane ν)
      ((atTop : Filter S).curry (atTop : Filter ℕ)) (𝓝 0) →
    ((1+z)⁻¹^(k+1) * ((g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ))^(n+1)) • V (n+1) =
      (auxiliaryPositiveBareWordFactor D g z k n β • ν.map (fun x => s • x)).map
        (referenceUV_reanchor o) := by
  classical
  intro s hs S o w hNative hAux
  let l (L : S) : 1 ≤ L.val := (le_max_left _ _).trans L.property
  let T (L : S) := s*L.val
  let hT (L : S) : 1 ≤ T L :=
    by simpa only [T, mul_comm s L.val] using
      (inv_le_iff_one_le_mul₀ hs).mp ((le_max_right _ _).trans L.property)
  let N (L : S) : {T : ℝ // 1 ≤ T} := ⟨T L,hT L⟩
  let : Nonempty S := ⟨⟨_,le_rfl⟩⟩
  let : IsDirectedOrder S := ⟨fun a b =>
    ⟨⟨max a.val b.val,a.property.trans (le_max_left _ _)⟩,le_max_left _ _,le_max_right _ _⟩⟩
  have hS : Tendsto (Subtype.val : S → ℝ) atTop atTop := by
    apply tendsto_atTop.mpr
    intro x
    let t : S := ⟨max (max 1 s⁻¹) x,le_max_left _ _⟩
    exact (eventually_ge_atTop t).mono fun _ h => (le_max_right _ _).trans h
  have hTL : Tendsto T atTop atTop := hS.const_mul_atTop hs
  have hN : Tendsto N atTop atTop := by
    apply tendsto_atTop.mpr
    intro R
    exact hTL.eventually_ge_atTop R.val
  obtain ⟨U,_,hUC,hUL⟩ := hNative
  let μ (L : S) (N : ℕ) := (lift (w (L,N)) (n+1) Fin.elim0 β o).plane
  choose ξ hξ hCut using fun L : S => finiteWindow_ordinaryLift_cutoff_tendsto_with_planarMass
    D (l L) (hT L) (n+1) (2*(k+1)) (Nat.succ_pos _) (by omega) (even_two_mul _) β o
  have hξν : Tendsto (fun L => VectorMeasure.etvDist (ξ L) ν) atTop (𝓝 0) := by
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    have hh := (eventually_curry_iff.mp (hAux.eventually_le_const hε))
    refine hh.mono fun L hL => ?_
    have hd := (hCut L).add (tendsto_const_nhds (x := ε))
    rw [zero_add] at hd
    refine ge_of_tendsto hd ?_
    exact hL.mono fun N hN => (by
      rw [VectorMeasure.etvDist_comm (μ L N) (ξ L)]
      exact (VectorMeasure.etvDist_triangle _ (μ L N) _).trans (add_le_add le_rfl hN))
  let a := auxiliaryPositiveBareWordFactor D g z k n β
  let b := (1+z)⁻¹^(k+1) * ((g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ))^(n+1)
  let scale (x : Pos (2*(k+1)) 0) := s • x
  let Z (L : S) := a • (ξ L).map scale
  let Z₀ := a • ν.map scale
  letI : IsFiniteMeasure Z₀.variation := by
    dsimp only [Z₀]
    infer_instance
  have hEq (L : S) :
      let : Fact (0 < T L) := ⟨zero_lt_one.trans_le (hT L)⟩
      referenceUV_wrappedCoefficientReanchor (T L) o (Z L) = b • U (N L) (n+1) :=
    finiteWindow_auxiliaryPositiveLimit_wrap_eq_native_of_cutoffLimits D (l L) (hT L)
      g z k n β (ξ L) (U (N L) (n+1)) (hCut L) (fun top =>
        ((hUC (N L) top (n+1)).1.congr fun M => VectorMeasure.etvDist_comm _ _))
  have hZ : Tendsto (fun L => VectorMeasure.etvDist (Z L) Z₀) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul hξν (a := ‖a‖ₑ) (Or.inr enorm_ne_top)
    rw [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun L => ?_
    have hm := etvDist_map_le_of_measurable scale (measurable_const_smul s) (ξ L) ν
    change VectorMeasure.etvDist (a • (ξ L).map scale) (a • ν.map scale) ≤ _
    rw [VectorMeasure.etvDist, ← smul_sub, VectorMeasure.variation_smul]
    exact mul_le_mul' le_rfl hm
  have hWrap : Tendsto (fun L : S =>
      let : Fact (0 < T L) := ⟨zero_lt_one.trans_le (hT L)⟩
      VectorMeasure.etvDist (referenceUV_wrappedCoefficientReanchor (T L) o (Z L))
        (b • V (n+1))) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (((hUL (n+1)).1).comp hN)
      (a := ‖b‖ₑ) (Or.inr enorm_ne_top)
    rw [mul_zero] at h
    refine h.congr fun L => ?_
    let : Fact (0 < T L) := ⟨zero_lt_one.trans_le (hT L)⟩
    change ‖b‖ₑ * VectorMeasure.etvDist (U (N L) (n+1)) (V (n+1)) =
      VectorMeasure.etvDist (referenceUV_wrappedCoefficientReanchor (T L) o (Z L)) (b • V (n+1))
    rw [hEq L]
    rw [VectorMeasure.etvDist, VectorMeasure.etvDist, ← smul_sub, VectorMeasure.variation_smul]
    rfl
  exact finiteWindow_nativeLimit_eq_reanchor_of_wrappedCoefficient_tendsto T
    (fun L => zero_lt_one.trans_le (hT L)) hTL o Z Z₀ (b • V (n+1)) hZ hWrap

/-- The cutoff-first physical lift and the native plane seed have the
same signed positive word on the distinguished first slot. -/
theorem finiteWindow_auxiliaryPositivePlaneLimit_of_nativeCutoffLimits
    (D : AdaptedInfraredCutoffData) (g : ℝ) (z : ℂ) (k n : ℕ)
    (β : Fin (2*(k+1)) → Bool × Bool) (V W : ℕ → VM (2*(k+1)) 0) :
    let s := packet7InitialRadius D/2
    let hs := packet7InitialRadius_half_pos D
    let S := {L : ℝ // max 1 s⁻¹ ≤ L}
    let o : Slots (2*(k+1)) 0 := .inl ⟨0,by omega⟩
    let w (p : S × ℕ) : Window :=
      ⟨D,p.1.val,zero_lt_one.trans_le ((le_max_left _ _).trans p.1.property),p.2⟩
    OrdinaryUVSeedOrderLimits s hs (2*(k+1)) (by omega) β V W →
    ∃ ν : VM (2*(k+1)) 0, IsFiniteMeasure ν.variation ∧
      Tendsto (fun p : S × ℕ => VectorMeasure.etvDist
        (lift (w p) (n+1) Fin.elim0 β o).plane ν)
        ((atTop : Filter S).curry (atTop : Filter ℕ)) (𝓝 0) ∧
      ((1+z)⁻¹^(k+1) * ((g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ))^(n+1)) • V (n+1) =
        auxiliaryPositiveBareWordFactor D g z k n β • ν.map (fun x => s • x) := by
  classical
  intro s hs S o w hNative
  obtain ⟨B,hFin,H⟩ := finiteWindow_ordinaryLift_tendsto_etvDist D (n+1) (2*(k+1))
    (Nat.succ_pos _) (by omega) (even_two_mul _) β
  let ν := (((2*(k+1) : ℕ) : ℂ)⁻¹ • ∑ a, (B a).map (referenceUV_reanchor o))
  letI (a : Slots (2*(k+1)) 0) : IsFiniteMeasure (B a).variation := hFin a
  letI (a : Slots (2*(k+1)) 0) : IsFiniteMeasure ((B a).map (referenceUV_reanchor o)).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  letI : IsFiniteMeasure (∑ a : Slots (2*(k+1)) 0, (B a).map (referenceUV_reanchor o)).variation := by
    let : IsFiniteMeasure (∑ a : Slots (2*(k+1)) 0, ((B a).map (referenceUV_reanchor o)).variation) := by
      constructor
      rw [Measure.finsetSum_apply]
      exact ENNReal.sum_lt_top.mpr fun _ _ => measure_lt_top _ _
    exact isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le _ _)
  letI : IsFiniteMeasure ν.variation := by
    dsimp only [ν]
    rw [VectorMeasure.variation_smul]
    infer_instance
  have hAux := H o
  refine ⟨ν,inferInstance,hAux,?_⟩
  have h := finiteWindow_auxiliaryPositivePlane_eq_native_of_cutoffLimits D g z k n β ν V W hNative hAux
  refine h.trans ?_
  let m (x : Pos (2*(k+1)) 0) := s • x
  let pin : Pos (2*(k+1)) 0 → Pos (2*(k+1)) 0 := referenceUV_reanchor o
  have hm : Measurable m := measurable_const_smul _
  have hp : Measurable pin := referenceUV_reanchor_measurable _
  change (auxiliaryPositiveBareWordFactor D g z k n β • ν.map m).map pin = _
  rw [VectorMeasure.map_smul, vmap_map _ hm hp]
  dsimp only [ν]
  simp only [VectorMeasure.map_smul, vmap_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro a _
  rw [vmap_map _ hp (hp.comp hm), vmap_map _ hp hm]
  congr 1
  funext x j
  change s • (x j - x o) - s • (x o - x o) = s • (x j-x o)
  rw [sub_self, smul_zero, sub_zero]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
