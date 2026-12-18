-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedMarkedSeedIdentification
public import TiltedIsing.Impl.RG.SelectedP7DepthZero
public import TiltedIsing.Impl.Reference.NativeUVProbeWord
import all TiltedIsing.Impl.RG.SelectedTwoSourceRestoredSeedOrder
import all TiltedIsing.Impl.RG.ReferencePlanarTestedIncrementLimit
import TiltedIsing.Impl.Reference.NativeUVInputC3TopAnchorMass
import TiltedIsing.Impl.Reference.NativeUVInputScaleBounds
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopVacuumShell
import all TiltedIsing.Impl.Reference.C3SeedVolumeUniqueness
import TiltedIsing.Impl.Reference.W4MarkedSeedIdentification
import TiltedIsing.Impl.Reference.MarkedUVReadoutAbsolute
import TiltedIsing.Impl.Reference.JointStepGuards
import TiltedIsing.Impl.Reference.FreeRun
import Mathlib.Tactic

@[expose] public section

open Classical Filter MeasureTheory
open scoped Topology ENNReal BigOperators
open TiltedIsing.Impl.RG TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Transfer

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

noncomputable section

theorem q9PinMass (T : ℝ) [Fact (0 < T)] (μ : VM 2 1) :
    referenceUV_wrappedCoefficientReanchor T (.inl 0) μ Set.univ =
      μ Set.univ - 2 * μ (referenceUV_positiveWrap T (.inl 0))ᶜ := by
  let o : Slots 2 1 := .inl 0
  let P := referenceUV_positiveWrap T o
  have hp := referenceUV_positiveWrap_measurable T o
  change ((μ.restrict P - μ.restrict Pᶜ).map (referenceUV_wrapReanchor T o)) Set.univ =
    μ Set.univ - 2 * μ Pᶜ
  rw [VectorMeasure.map_apply _ (referenceUV_wrapReanchor_measurable T o) MeasurableSet.univ,
    Set.preimage_univ, sub_apply, VectorMeasure.restrict_apply _ hp MeasurableSet.univ,
    VectorMeasure.restrict_apply _ hp.compl MeasurableSet.univ, Set.univ_inter, Set.univ_inter,
    VectorMeasure.of_compl hp]
  ring

private def q9NegSet (T : Set.Ici (1 : ℝ)) : Set (Pos 2 1) :=
  letI : Fact (0 < T.val) := ⟨zero_lt_one.trans_le T.property⟩
  (referenceUV_positiveWrap T.val (.inl 0))ᶜ

private theorem q9NegVanish (U : Set.Ici (1 : ℝ) → VM 2 1) (V : VM 2 1)
    [IsFiniteMeasure V.variation]
    (h : Tendsto (fun T => VectorMeasure.etvDist (U T) V) atTop (𝓝 0)) :
    Tendsto (fun T => U T (q9NegSet T)) atTop (𝓝 0) := by
  let B (t : ℝ) := {x : Pos 2 1 | t ≤ 8 * ‖x‖}
  have hb : (⋂ t, B t) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro hx
    exact (not_le_of_gt (lt_add_one (8 * ‖x‖))) (hx _)
  have hv : Tendsto (V.variation ∘ B) atTop (𝓝 0) := by
    have hs : ∀ t, MeasurableSet (B t) :=
      fun t => measurableSet_le measurable_const (measurable_const.mul measurable_id.norm)
    have hm : Antitone B := fun _ _ h _ hx => h.trans hx
    simpa only [hb, measure_empty] using tendsto_measure_iInter_atTop
      (μ := V.variation) (s := B) (fun t => (hs t).nullMeasurableSet) hm
      ⟨0, measure_ne_top _ _⟩
  have ht : Tendsto (fun T : Set.Ici (1 : ℝ) => T.val) atTop atTop := by
    refine tendsto_atTop.mpr fun a => ?_
    filter_upwards [eventually_ge_atTop (⟨max 1 a, le_max_left _ _⟩ : Set.Ici (1 : ℝ))]
      with T hT
    exact (le_max_right _ _).trans hT
  have hsum := h.add (hv.comp ht)
  rw [zero_add] at hsum
  rw [tendsto_iff_enorm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) (fun T => ?_)
  have hi : q9NegSet T ⊆ B T.val := by
    intro x hx
    by_contra hn
    have ht' : 8 * ‖x‖ < T.val := lt_of_not_ge hn
    let : Fact (0 < T.val) := ⟨zero_lt_one.trans_le T.property⟩
    let o : Slots 2 1 := .inl 0
    have hw := (referencePlanar_wrapReanchor_eq_of_close T.val o x (fun i =>
      (norm_sub_le _ _).trans (by linarith [norm_le_pi_norm x i, norm_le_pi_norm x o]))).2
    apply hx
    change referenceUV_liftSign (referenceUV_wrapImages T.val o x) = 1
    simp [hw, referenceUV_liftSign, referenceDensityTorusImageSign]
  rw [sub_zero]
  have he := VectorMeasure.variation_add_le (μ := U T - V) (ν := V)
  rw [sub_add_cancel] at he
  refine (VectorMeasure.enorm_measure_le_variation _ _).trans ((he _).trans ?_)
  rw [Measure.add_apply]
  exact add_le_add (measure_mono (Set.subset_univ _)) (measure_mono hi)

theorem q9MarkedPinLimit (D : AdaptedInfraredCutoffData) (t : NativeUVC3TopDilation)
    (w : ℤˣ) (α : Fin 2 → Bool × Bool) (r : ℕ) :
    ∃ u : Set.Ici (1 : ℝ) → ℂ,
      (∀ T : Set.Ici (1 : ℝ),
        let hT := zero_lt_one.trans_le T.property
        letI : Fact (0 < T.val) := ⟨hT⟩
        Tendsto (fun M => nativeUVC3TopCoefficient T.val (packet7InitialRadius D / 2)
          hT (packet7C3PositionScale_pos D) t 0 M (r+1)
          (fun _ : Fin 1 => decide (w = 1)) α (.inl 0) Set.univ) atTop (𝓝 (u T))) ∧
      Tendsto u atTop (𝓝 (markedUVOrders D w 2 le_rfl α (r+1) Set.univ)) := by
  let s := packet7InitialRadius D / 2
  let K := Set.Icc s s
  let v : K := ⟨s, le_rfl, le_rfl⟩
  have hp : K ⊆ Set.Ioi 0 := fun _ hx => (packet7C3PositionScale_pos D).trans_le hx.1
  let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
  have he : 0 < ε := by unfold ε; positivity
  have hs : Real.sqrt 1000 * ε ≤ 1/64 := by
    unfold ε
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  obtain ⟨κ,hκ,γ,hγ,H⟩ := nativeUVC3Top_planeDiagonal_on_compact K isCompact_Icc hp ε he hs t
  let χ : Fin 1 → Bool := fun _ => decide (w = 1)
  obtain ⟨F,_,A,hA,hcut,_,_⟩ := H 2 1 le_rfl χ α (.inr 0)
  let U (T : Set.Ici (1 : ℝ)) := F v T (r+1)
  have hc (T : Set.Ici (1 : ℝ)) (top : NativeUVC3TopDilation) :
      let hT := zero_lt_one.trans_le T.property
      letI : Fact (0 < T.val) := ⟨hT⟩
      Tendsto (fun M => VectorMeasure.etvDist (U T)
        (nativeUVC3TopCoefficient T.val s hT (packet7C3PositionScale_pos D)
          top 0 M (r+1) χ α (.inr 0))) atTop (𝓝 0) := by
    intro hT
    let : Fact (0 < T.val) := ⟨hT⟩
    let C (M k : ℕ) := nativeUVC3TopCoefficient T.val s hT (packet7C3PositionScale_pos D)
      top 0 M k χ α (.inr 0)
    refine packet7C3Seed_orderCutoff_tendsto_of_geometric (F v T) C
      (ENNReal.ofReal_pos.mpr hγ) hA (fun M => ?_) (r+1)
    refine (ENNReal.tsum_le_tsum fun k => mul_le_mul' le_rfl ?_).trans (hcut v T top M)
    unfold VectorMeasure.etvDist
    rw [← lintegral_one]
    exact lintegral_mono fun x => nativeUVWeight_one_le κ hκ.le _
  have hv := markedUVOrders_tendsto_of_fixedPeriodCutoffLimits D w 2 le_rfl α (r+1)
    U (fun T => hc T ⟨1, by norm_num⟩)
  let := markedUVOrders_isFiniteMeasure D w 2 ⟨le_rfl, even_two⟩ α r
  refine ⟨fun T => U T Set.univ - 2 * U T (q9NegSet T), ?_, ?_⟩
  · intro T hT
    let : Fact (0 < T.val) := ⟨hT⟩
    have h := hc T t
    simp only [VectorMeasure.etvDist_comm (U T)] at h
    have hm := (tendsto_apply_of_variation h Set.univ).sub
      ((tendsto_apply_of_variation h (q9NegSet T)).const_mul 2)
    obtain ⟨_,_,_,_,_,_,hPot⟩ := nativeUVTorusPotential_uniformBounds s 0
      (packet7C3PositionScale_pos D) le_rfl
    refine hm.congr fun M => ?_
    let : Nonempty (Fin ((r+1)+1)) := ⟨0⟩
    rw [nativeUVC3TopCoefficient_wrapReanchor T.val s hT (packet7C3PositionScale_pos D)
      t 0 M (hPot T.val hT T.property).continuous even_two χ α (.inr 0) (.inl 0),
      q9PinMass] <;> rfl
  · simpa only [mul_zero, sub_zero] using
      (tendsto_apply_of_variation hv Set.univ).sub ((q9NegVanish U _ hv).const_mul 2)

def q9MarkedBare (D : AdaptedInfraredCutoffData) (g : ℝ) (b : Bool)
    (α : Fin 2 → Bool × Bool) : ℂ :=
  (if α = ![(b,true), (b,false)] then (1/2 : ℂ)
   else if α = ![(b,false), (b,true)] then -(1/2 : ℂ) else 0) *
    selectedMarkedUVPositionSeed D g (if b then 1 else -1) 1 (.inl ()) Set.univ

def q9MarkedPositive (D : AdaptedInfraredCutoffData) (g : ℝ) (b : Bool)
    (α : Fin 2 → Bool × Bool) (r : ℕ) : ℂ :=
  selectedMarkedUVPositionSeed D g (if b then 1 else -1) 1
    (.inr ⟨⟨2, le_rfl, even_two⟩, r, α⟩) Set.univ

private def q9Weight (D : AdaptedInfraredCutoffData) (g : ℝ) (b : Bool) (k : ℕ) : ℂ :=
  ((g : ℂ) / (packet7C3Parameters D).discriminant)^k *
    ((packet7C3ComplexOutgoingDensity D g 0 (if b then 1 else -1))⁻¹ *
      ((((packet7InitialRadius D / 2) * (packet7C3Parameters D).sqrtDisc : ℝ) : ℂ)⁻¹))

variable (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Bool → ℂ)
  (t : NativeUVC3TopDilation) (col : Fin 1 → Fin 3) (α : Fin 2 → Bool × Bool)

private theorem q9MarkedUnfold (k : ℕ) (L : ℝ) (hL : 0 < L) (M : ℕ) :
    let s := packet7InitialRadius D / 2
    let hs := packet7C3PositionScale_pos D
    let hT := mul_pos hs hL
    letI : Fact (0 < s*L) := ⟨hT⟩
    seedOrder D g c t (fun i => (α i, JetMultiIndex.zero)) col (.inl 0) k Set.univ L hL M =
      ∑ b : Bool, c (col 0) b * (q9Weight D g b k *
        nativeUVC3TopCoefficient (s*L) s hT hs t 0 M k (fun _ : Fin 1 => b) α
          (.inl 0) Set.univ) := by
  intro s hs hT
  simp only [seedOrder, eq_self, implies_true, ite_true, Nat.factorial_one, Nat.cast_one,
    one_mul, Fin.prod_univ_one, Finset.mul_sum]
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
  apply Finset.sum_congr rfl
  intro b _
  have hχ : (Equiv.funUnique (Fin 1) Bool).symm b = (fun _ => b) :=
    (Equiv.funUnique (Fin 1) Bool).symm_apply_eq.mpr rfl
  rw [hχ]
  simp only [s, q9Weight,
    Complex.ofReal_mul, packet7C3ComplexOutgoingDensity_real, packet9InitialDensity,
    div_eq_mul_inv, mul_inv_rev]
  ring

theorem q9MarkedSuccOrder (r : ℕ) {p : ℂ}
    (hp : ViaUV D 0 (seedOrder D g c t (fun i => (α i, JetMultiIndex.zero)) col
      (.inl 0) (r+1) Set.univ) p) :
    p = ∑ b : Bool, c (col 0) b * q9MarkedPositive D g b α r := by
  let w (b : Bool) : ℤˣ := if b then 1 else -1
  have hw (b : Bool) : decide (w b = 1) = b := by cases b <;> decide
  choose u hu hv using fun b : Bool => q9MarkedPinLimit D t (w b) α r
  let s := packet7InitialRadius D / 2
  let T (L : ℝ) : Set.Ici (1 : ℝ) := ⟨max 1 (s*L), le_max_left _ _⟩
  have hL' : Tendsto (fun L : ℝ => s*L) atTop atTop :=
    tendsto_id.const_mul_atTop (packet7C3PositionScale_pos D)
  have ht : Tendsto T atTop atTop := by
    refine tendsto_atTop.mpr fun a => ?_
    filter_upwards [hL'.eventually_ge_atTop a.val] with L hL
    exact hL.trans (le_max_right _ _)
  have he (b : Bool) : q9MarkedPositive D g b α r =
      q9Weight D g b (r+1) * markedUVOrders D (w b) 2 le_rfl α (r+1) Set.univ := by
    rw [q9MarkedPositive, selectedMarkedUVPositionSeed_word] <;> rfl
  simp_rw [he]
  have hg := tendsto_finsetSum (Finset.univ : Finset Bool) (fun b _ =>
    (((hv b).comp ht).const_mul (q9Weight D g b (r+1))).const_mul (c (col 0) b))
  refine tendsto_nhds_unique hp.2 (hg.congr' ?_)
  filter_upwards [eventually_gt_atTop (0:ℝ), hL'.eventually_ge_atTop 1] with L hL hside
  simp only [dite_eq_left hL]
  symm
  apply Tendsto.limUnder_eq
  have hf := tendsto_finsetSum (Finset.univ : Finset Bool) (fun b _ =>
    ((hu b (T L)).const_mul (q9Weight D g b (r+1))).const_mul (c (col 0) b))
  refine hf.congr fun M => ?_
  rw [q9MarkedUnfold]
  apply Finset.sum_congr rfl
  intro b _
  have hT : T L = ⟨s*L,hside⟩ := Subtype.ext (max_eq_right hside)
  rw [hT, hw]

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
