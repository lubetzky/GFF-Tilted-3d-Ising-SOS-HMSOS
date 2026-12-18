-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryLiftLimit
import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryLiftCompactMoment
import TiltedIsing.Impl.Reference.C3QuarticOccupiedMomentTransfer

/-! # First displacement moments of the actual lifted ordinary seed -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

private theorem displacementSq_lintegral_le_of_etvDist
    {J X : Type*} [MeasurableSpace X] {l : Filter J} [l.NeBot]
    (μ : J → VectorMeasure X ℂ) (ν : VectorMeasure X ℂ)
    (w : X → ℝ) (hw : Measurable w) (B : ℝ≥0∞)
    (hconv : Tendsto (fun j => VectorMeasure.etvDist (μ j) ν) l (𝓝 0))
    (hB : ∀ᶠ j in l, (∫⁻ x, ENNReal.ofReal (w x)^2 ∂(μ j).variation) ≤ B) :
    (∫⁻ x, ENNReal.ofReal (w x)^2 ∂ν.variation) ≤ B := by
  let F (x : X) := ENNReal.ofReal (w x)^2
  let E (n : ℕ) := {x : X | w x ≤ (n : ℝ)}
  have hF : Measurable F := (ENNReal.measurable_ofReal.comp hw).pow_const 2
  have hE (n : ℕ) : MeasurableSet (E n) := measurableSet_le hw measurable_const
  have hMono : Monotone E := by
    intro n m h x hx
    change w x ≤ (m : ℝ)
    exact (show w x ≤ (n : ℝ) from hx).trans (by exact_mod_cast h)
  have hSup (x : X) : (⨆ n, (E n).indicator F x) = F x := by
    obtain ⟨n, hn⟩ := exists_nat_gt (w x)
    exact le_antisymm (iSup_le fun n => indicator_le_self _ _ x)
      (le_iSup_of_le n (by rw [indicator_of_mem (show x ∈ E n from hn.le)]))
  change (∫⁻ x, F x ∂ν.variation) ≤ B
  simp_rw [← hSup]
  rw [lintegral_iSup (fun n => hF.indicator (hE n))
    (fun n m h x => indicator_le_indicator_of_subset (hMono h) (fun _ => zero_le) x)]
  refine iSup_le fun n => ?_
  let K := ENNReal.ofReal ((n : ℝ)^2)
  have hK : K ≠ ⊤ := ENNReal.ofReal_ne_top
  have hLim : Tendsto (fun j => B + K * VectorMeasure.etvDist (μ j) ν) l (𝓝 B) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add
      (ENNReal.Tendsto.const_mul hconv (Or.inr hK))
  refine ge_of_tendsto hLim (hB.mono fun j hj => ?_)
  have hsplit : ν.variation ≤ (μ j).variation + (μ j - ν).variation := by
    rw [← VectorMeasure.variation_neg (μ j - ν), neg_sub]
    simpa only [add_sub_cancel] using (VectorMeasure.variation_add_le (μ := μ j) (ν := ν - μ j))
  have hBound (x : X) : (E n).indicator F x ≤ K := by
    by_cases hx : x ∈ E n
    · rw [indicator_of_mem hx]
      change ENNReal.ofReal (w x)^2 ≤ ENNReal.ofReal ((n : ℝ)^2)
      rw [ENNReal.ofReal_pow (Nat.cast_nonneg n)]
      exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal hx) 2
    · rw [indicator_of_notMem hx]
      exact bot_le
  calc
    _ ≤ ∫⁻ x, (E n).indicator F x ∂((μ j).variation + (μ j - ν).variation) :=
      lintegral_mono' hsplit le_rfl
    _ ≤ B + K * VectorMeasure.etvDist (μ j) ν := by
      rw [lintegral_add_measure]
      exact add_le_add ((lintegral_mono fun x => indicator_le_self _ _ x).trans hj)
        ((lintegral_mono hBound).trans_eq (lintegral_const K))

/-- The actual cutoff-first seed limit controls a single displacement
weight in variation, at every positive even field degree and positive
coupling order. This is the topology needed for the signed kinetic test. -/
theorem finiteWindow_ordinaryLift_weightedVariation_tendsto
    (D : AdaptedInfraredCutoffData) (r f : ℕ) (hr : 0 < r) (hf : 2 ≤ f) (he : Even f)
    (β : Fin f → Bool × Bool) :
    let s := packet7InitialRadius D / 2
    let Side := {L : ℝ // max 1 s⁻¹ ≤ L}
    let l := (atTop : Filter Side).curry (atTop : Filter ℕ)
    let w (p : Side × ℕ) : Window :=
      ⟨D,p.1.val,zero_lt_one.trans_le ((le_max_left _ _).trans p.1.property),p.2⟩
    ∃ V : Slots f 0 → VM f 0, (∀ o, IsFiniteMeasure (V o).variation) ∧
      ∀ o i j : Slots f 0,
        let ν := ((f : ℕ) : ℂ)⁻¹ • ∑ k, (V k).map (referenceUV_reanchor o)
        let μ (p : Side × ℕ) := (lift (w p) r Fin.elim0 β o).plane
        Tendsto (fun p => ∫⁻ x, ENNReal.ofReal ‖x i - x j‖ ∂(μ p - ν).variation) l (𝓝 0) := by
  classical
  intro s Side l w
  obtain ⟨V,hFin,H⟩ := finiteWindow_ordinaryLift_tendsto_etvDist D r f hr hf he β
  refine ⟨V,hFin,fun o i j => ?_⟩
  dsimp only
  let ν : VM f 0 := ((f : ℕ) : ℂ)⁻¹ • ∑ k, (V k).map (referenceUV_reanchor o)
  let μ (p : Side × ℕ) := (lift (w p) r Fin.elim0 β o).plane
  let d (x : Pos f 0) := ‖x i - x j‖
  have hd : Measurable d := ((continuous_apply i).sub (continuous_apply j)).norm.measurable
  have hs : 0 < s := packet7InitialRadius_half_pos D
  have hpos : ({s} : Set ℝ) ⊆ Ioi 0 := singleton_subset_iff.mpr hs
  obtain ⟨γ,hγ,C,_,hMass⟩ := finiteWindow_ordinaryLiftMoment_tail_on_compact
    {s} isCompact_singleton hpos 1 one_pos
  let e := ENNReal.ofReal (γ^r)
  let b := (packet7C3Parameters D).sqrtDisc
  let B := ENNReal.ofReal (C * (max 1 s⁻¹)^2) *
    ‖(-(s / b)) ^ ((4*r-f)/2) * ((s^2)^r * (s⁻¹^2)^(2*r-1))‖ₑ / e
  have he₀ : e ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hγ r)).ne'
  have heT : e ≠ ⊤ := ENNReal.ofReal_ne_top
  have hBT : B ≠ ⊤ := ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (by rw [← ofReal_norm]; exact ENNReal.ofReal_ne_top)) he₀
  have hSide : Tendsto (fun L : Side => L.val) atTop atTop := by
    apply tendsto_atTop.mpr
    intro a
    let L₀ : Side := ⟨max (max 1 s⁻¹) a, le_max_left _ _⟩
    exact (eventually_ge_atTop L₀).mono fun _ h => (le_max_right _ _).trans h
  let : Nonempty Side := ⟨⟨_,le_rfl⟩⟩
  have : IsDirectedOrder Side := ⟨fun a b =>
    ⟨⟨max a.val b.val,a.property.trans (le_max_left _ _)⟩,le_max_left _ _,le_max_right _ _⟩⟩
  let : l.NeBot := by
    apply Filter.neBot_iff.2
    intro h
    have hh : ∀ᶠ _ : Side × ℕ in l, False := by rw [h]; simp
    exact (eventually_curry_iff.mp hh).exists.choose_spec.exists.choose_spec
  have hBudget : ∀ᶠ p in l, (∫⁻ x, ENNReal.ofReal (d x)^2 ∂(μ p).variation) ≤ B := by
    refine eventually_curry_iff.mpr ?_
    filter_upwards [hSide.eventually (hMass D (mem_singleton s))] with L hL
    filter_upwards [hL (w (L,0)).pos] with N hN
    have h := hN r f hr hf he β o i j
    simp only [one_pow, one_mul, ENNReal.ofReal_pow (norm_nonneg _)] at h
    exact (ENNReal.le_div_iff_mul_le (Or.inl he₀) (Or.inl heT)).mpr (by
      rw [mul_comm]
      exact h)
  have hconv : Tendsto (fun p => VectorMeasure.etvDist (μ p) ν) l (𝓝 0) := H o
  have hν := displacementSq_lintegral_le_of_etvDist μ ν d hd B hconv hBudget
  have hWeighted : Tendsto (fun p => ∫⁻ x, ENNReal.ofReal (d x) ∂(μ p - ν).variation) l (𝓝 0) := by
    apply packet7C3_weightedVariation_tendsto_of_secondMoment
      (fun p => (μ p - ν).variation) d hd (fun _ => norm_nonneg _) (B+B)
      (ENNReal.add_ne_top.mpr ⟨hBT,hBT⟩) hconv
    filter_upwards [hBudget] with p hp
    exact (lintegral_mono' VectorMeasure.variation_sub_le le_rfl).trans
      ((lintegral_add_measure _ _ _).trans_le (add_le_add hp hν))
  exact hWeighted

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
