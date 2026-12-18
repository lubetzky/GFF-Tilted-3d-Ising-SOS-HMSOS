-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftVariationLimit
public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryDilation
import TiltedIsing.Impl.Reference.NativeUVInputC3TopPositiveIterated
import all TiltedIsing.Impl.Reference.NativeUVInputC3DisplacementLimit
import TiltedIsing.Impl.RG.ReferenceUVTorusProjectedPairing
import Mathlib.Order.Filter.Curry
import all TiltedIsing.Impl.RG.ReferenceUVTorusDilationMeasure

/-! # The cutoff-first ordinary seed coefficient limit -/

public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

private theorem etvDist_map_le_of_measurable {f : ℕ} (F : Pos f 0 → Pos f 0)
    (hF : Measurable F) (μ ν : VM f 0) :
    VectorMeasure.etvDist (μ.map F) (ν.map F) ≤ VectorMeasure.etvDist μ ν := by
  unfold VectorMeasure.etvDist
  have h : (μ-ν).map F = μ.map F - ν.map F := map_sub (VectorMeasure.mapGm F) _ _
  rw [← h]
  exact (VectorMeasure.variation_map_le (μ := μ-ν) (φ := F) univ).trans_eq
    (by rw [Measure.map_apply hF MeasurableSet.univ, preimage_univ])

/-- At each positive coupling order and positive even field degree, the
projected ordinary seed converges in variation in the cutoff-first
filter. The measure is in the physical position units of the fixed
finite-window lift. -/
theorem finiteWindow_ordinaryTorus_tendsto_etvDist
    (D : AdaptedInfraredCutoffData) (r f : ℕ) (hr : 0 < r) (hf : 2 ≤ f) (he : Even f)
    (β : Fin f → Bool × Bool) (o : Slots f 0) :
    let s := packet7InitialRadius D / 2
    let Side := {L : ℝ // max 1 s⁻¹ ≤ L}
    let l := (atTop : Filter Side).curry (atTop : Filter ℕ)
    let w (p : Side × ℕ) : Window :=
      ⟨D,p.1.val,zero_lt_one.trans_le ((le_max_left _ _).trans p.1.property),p.2⟩
    ∃ V : VM f 0, IsFiniteMeasure V.variation ∧
      Tendsto (fun p => VectorMeasure.etvDist (lift (w p) r Fin.elim0 β o).torus V) l (𝓝 0) := by
  classical
  intro s Side l w
  have hs : 0 < s := packet7InitialRadius_half_pos D
  let K : Set ℝ := {s}
  have hK : IsCompact K := isCompact_singleton
  have hpos : K ⊆ Ioi 0 := by exact singleton_subset_iff.mpr (Set.mem_Ioi.mpr hs)
  let u : K := ⟨s,mem_singleton _⟩
  let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  have hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
    unfold ε
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  obtain ⟨_, k, hk, top, htop⟩ := packet7C3_selectedTopCarrier D
  obtain ⟨κ,hκ,γ,hγ,H⟩ := nativeUVC3Top_positiveCoefficient_iterated_on_compact K hK hpos ε hε hsmall top
  obtain ⟨U,V,A,hA,hCut,hPeriod⟩ := H 0 0 f hf Fin.elim0 β o
  let T (L : Side) : {T : ℝ // 1 ≤ T} := ⟨s * L.val, by
    rw [mul_comm]
    apply (div_le_iff₀ hs).mp
    simpa only [one_div] using (le_max_right 1 s⁻¹).trans L.property⟩
  have hT : Tendsto T atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    let a : Side := ⟨max (max 1 s⁻¹) (b.val/s), le_max_left _ _⟩
    filter_upwards [eventually_ge_atTop a] with L hL
    change b.val ≤ s * L.val
    rw [mul_comm]
    exact (div_le_iff₀ hs).mp ((le_max_right _ _).trans hL)
  have hT' : Tendsto (fun p : Side × ℕ => T p.1) l atTop := by
    apply tendsto_atTop.mpr
    intro b
    exact (hT.eventually_ge_atTop b).mono (fun _ h => Filter.Eventually.of_forall (fun _ => h))
  let d : ℝ := (-(s / (packet7C3Parameters D).sqrtDisc)) ^ ((4*r-f)/2) *
    ((s^2)^r * (s⁻¹^2)^(2*r-1))
  let G : Pos f 0 → Pos f 0 := fun x => s⁻¹ • x
  let G' : Pos f 0 → Pos f 0 := fun x => s • x
  let C (p : Side × ℕ) := (lift (w p) r Fin.elim0 β o).torus
  let V₀ := V u r
  let V₁ : VM f 0 := (d • V₀).map G
  let a := (ENNReal.ofReal γ)^r
  have ha : a ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hγ).ne'
  have hat : a ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  let θ : ℝ≥0∞ := 3/4
  have hθ : θ < 1 := by
    apply (ENNReal.toReal_lt_toReal (ENNReal.div_ne_top (by norm_num) (by norm_num)) ENNReal.one_ne_top).mp
    norm_num [θ, ENNReal.toReal_div]
  let N (p : Side × ℕ) := ((p.2 : ℤ)-k-1).toNat
  have hNlarge : Tendsto N l atTop := by
    apply tendsto_atTop.mpr
    intro n
    apply eventually_curry_iff.mpr
    refine Filter.Eventually.of_forall fun L => ?_
    filter_upwards [eventually_ge_atTop ((n : ℤ)+k+1).toNat] with M hM
    have hM' : (n : ℤ)+k+1 ≤ (M : ℤ) := by omega
    change n ≤ ((M : ℤ)-k-1).toNat
    omega
  have hCutErr : ∀ᶠ p in l, VectorMeasure.etvDist ((C p).map G') (d • U u (T p.1) r) ≤
      ‖(d : ℂ)‖ₑ * (a⁻¹ * A * θ ^ (N p)) := by
    filter_upwards [hNlarge.eventually_ge_atTop 1] with p hp
    have hCutEq : ((w p).M : ℤ) = (N p : ℤ) + k + 1 := by
      change (p.2 : ℤ) = (((p.2 : ℤ)-k-1).toNat : ℤ)+k+1
      change 1 ≤ ((p.2 : ℤ)-k-1).toNat at hp
      omega
    let hT₀ : 0 < (T p.1).val := mul_pos hs (w p).pos
    let : Fact (0 < (T p.1).val) := ⟨hT₀⟩
    let Y := nativeUVC3TopCoefficient (T p.1) u hT₀ (hpos u.property) top 0 (N p)
      r Fin.elim0 β o
    have hTransport : (C p).map G' = d • Y :=
      finiteWindow_ordinaryTorus_map_smul (w p) r hr he β o k top (N p) hp
        ((le_max_left _ _).trans p.1.property) (T p.1).property hCutEq hk (by
          intro n
          rw [hCutEq]
          exact htop (w p).L (w p).pos (N p) n)
    have hC : a * VectorMeasure.etvDist (U u (T p.1) r) Y ≤ A * θ^(N p) := by
      have h := hCut u (T p.1) top (N p) (Nat.zero_le _)
      refine (mul_le_mul' le_rfl (show (U u (T p.1) r - Y).variation univ ≤ _ from ?_)).trans
        ((ENNReal.le_tsum r).trans (by simpa only [Nat.sub_zero, θ] using h))
      rw [← lintegral_one]
      exact lintegral_mono fun x => nativeUVWeight_one_le κ hκ.le _
    have hErr := mul_le_mul' (le_refl (a := a⁻¹)) hC
    rw [← mul_assoc, ENNReal.inv_mul_cancel ha hat, one_mul, ← mul_assoc] at hErr
    rw [hTransport, VectorMeasure.etvDist_comm]
    simp only [vreal_smul_eq, VectorMeasure.etvDist, ← smul_sub,
      VectorMeasure.variation_smul, Measure.smul_apply, ENNReal.smul_def,
      smul_eq_mul, ← enorm_eq_nnnorm]
    exact mul_le_mul' le_rfl hErr
  have hCutLim : Tendsto (fun p => VectorMeasure.etvDist ((C p).map G')
      (d • U u (T p.1) r)) l (𝓝 0) := by
    have hPow := (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hθ).comp hNlarge
    have hc : ‖(d : ℂ)‖ₑ * (a⁻¹ * A) ≠ ⊤ :=
      ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr ha) hA)
    have hh := ENNReal.Tendsto.const_mul hPow (Or.inr hc)
    rw [mul_zero] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (Eventually.of_forall fun _ => zero_le) (hCutErr.mono fun _ h => by
        simpa only [Function.comp_apply, mul_assoc] using h)
  have hVol : Tendsto (fun p : Side × ℕ => VectorMeasure.etvDist (U u (T p.1) r) V₀) l (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun a h => (not_lt_zero h).elim, fun a ha => ?_⟩
    let b := min 1 (a / 2)
    have hb : 0 < b := lt_min zero_lt_one (ENNReal.half_pos ha.ne')
    have hba : b < a := by
      by_cases ht : a = ⊤
      · exact (min_le_left _ _).trans_lt (ht ▸ ENNReal.one_lt_top)
      · exact (min_le_right _ _).trans_lt (ENNReal.half_lt_self ha.ne' ht)
    filter_upwards [hT'.eventually (hPeriod r b hb)] with p hp
    exact (hp u).trans_lt hba
  have hVol' : Tendsto (fun p : Side × ℕ =>
      VectorMeasure.etvDist (d • U u (T p.1) r) (d • V₀)) l (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul hVol (a := ‖(d : ℂ)‖ₑ) (Or.inr (by simp))
    rw [mul_zero] at h
    refine h.congr fun p => ?_
    simp only [vreal_smul_eq, VectorMeasure.etvDist, ← smul_sub, VectorMeasure.variation_smul,
      Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, ← enorm_eq_nnnorm]
  have hL' : Tendsto (fun p => VectorMeasure.etvDist ((C p).map G') (d • V₀)) l (𝓝 0) := by
    have h := hCutLim.add hVol'
    rw [zero_add] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => zero_le) (fun _ => VectorMeasure.etvDist_triangle _ _ _)
  have hLim : Tendsto (fun p => VectorMeasure.etvDist (C p) V₁) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL' (fun _ => zero_le) ?_
    intro p
    have h := etvDist_map_le_of_measurable G (measurable_const_smul _) ((C p).map G') (d • V₀)
    have hBack : ((C p).map G').map G = C p := by
      ext E hE
      rw [VectorMeasure.map_apply _ (measurable_const_smul _) hE,
        VectorMeasure.map_apply _ (measurable_const_smul _) (hE.preimage (measurable_const_smul _)),
        ← Set.preimage_comp, show G ∘ G' = id from funext
          (fun x => by simp [G,G',smul_smul,hs.ne']), Set.preimage_id]
    rw [hBack] at h
    exact h
  let : Nonempty Side := ⟨⟨max 1 s⁻¹, le_rfl⟩⟩
  have h0 : NeBot l := by
    refine Filter.neBot_iff.mpr fun h => ?_
    have hfalse : ∀ᶠ _ in l, False := h ▸ Filter.eventually_bot
    obtain ⟨_,hfalse'⟩ := (eventually_curry_iff.mp hfalse).exists
    exact hfalse'.exists.choose_spec
  obtain ⟨p,hp⟩ := (hLim.eventually_lt_const ENNReal.zero_lt_top).exists
  let : Fact (0 < (w p).L) := ⟨(w p).pos⟩
  have hFinite (γ : Fin 0 → Bool) (β : Fin f → Bool × Bool) (k : Slots f 0) :
      IsFiniteMeasure (referenceUV_wrappedCoefficientReanchor (w p).L k (ordered (w p) r γ β k)).variation := by
    let : IsFiniteMeasure (ordered (w p) r γ β k).variation := ordered_finiteVariation
      (w p) r γ β k ((le_max_left _ _).trans p.1.property)
    exact isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le (w p).L k _)
  let : IsFiniteMeasure (C p).variation := referenceUV_symmetrizeCoefficient_finiteVariation _ hFinite
    Fin.elim0 β o
  exact ⟨V₁,finiteVariation_of_etvDist_lt_top V₁ (C p) (by rwa [VectorMeasure.etvDist_comm]),hLim⟩

/-- The actual ordinary plane lift has a signed variation limit at each
positive even field degree and positive coupling order, with the UV
cutoff exhausted before the physical period. -/
theorem finiteWindow_ordinaryLift_tendsto_etvDist
    (D : AdaptedInfraredCutoffData) (r f : ℕ) (hr : 0 < r) (hf : 2 ≤ f) (he : Even f)
    (β : Fin f → Bool × Bool) :
    let s := packet7InitialRadius D / 2
    let Side := {L : ℝ // max 1 s⁻¹ ≤ L}
    let l := (atTop : Filter Side).curry (atTop : Filter ℕ)
    let w (p : Side × ℕ) : Window :=
      ⟨D,p.1.val,zero_lt_one.trans_le ((le_max_left _ _).trans p.1.property),p.2⟩
    ∃ V : Slots f 0 → VM f 0, (∀ o, IsFiniteMeasure (V o).variation) ∧ ∀ o,
      Tendsto (fun p => VectorMeasure.etvDist (lift (w p) r Fin.elim0 β o).plane
        (((f : ℕ) : ℂ)⁻¹ • ∑ k, (V k).map (referenceUV_reanchor o))) l (𝓝 0) := by
  classical
  intro s Side l w
  have h (o : Slots f 0) : ∃ V : VM f 0, IsFiniteMeasure V.variation ∧
      Tendsto (fun p => VectorMeasure.etvDist (lift (w p) r Fin.elim0 β o).torus V) l (𝓝 0) :=
    finiteWindow_ordinaryTorus_tendsto_etvDist D r f hr hf he β o
  choose V hFin hV using h
  have hLarge : Tendsto (fun p => (w p).L) l atTop := by
    apply tendsto_atTop.mpr
    intro b
    let L : Side := ⟨max (max 1 s⁻¹) b, le_max_left _ _⟩
    apply eventually_curry_iff.mpr
    filter_upwards [eventually_ge_atTop L] with T hT
    exact Eventually.of_forall (fun _ => (le_max_right _ _).trans hT)
  refine ⟨V,hFin,fun o => ?_⟩
  let (o : Slots f 0) : IsFiniteMeasure (V o).variation := hFin o
  have hWindow (p : Side × ℕ) : 1 ≤ (w p).L := (le_max_left _ _).trans p.1.property
  simpa only [Nat.add_zero] using
    finiteWindowLift_plane_tendsto_etvDist_of_projectedLimits w r hWindow hLarge
      Fin.elim0 β o V hV

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
