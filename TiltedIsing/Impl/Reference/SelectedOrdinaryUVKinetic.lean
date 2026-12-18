-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryUVRestart
public import TiltedIsing.Impl.Reference.ReceivingInteraction
public import TiltedIsing.Impl.Reference.ContinuumSelectedParameters
import all TiltedIsing.Impl.Reference.SelectedUVStart
import all TiltedIsing.Impl.Reference.C3WardUVKineticVolume
import all TiltedIsing.Impl.Reference.GMT20UVKineticSeries
import all TiltedIsing.Impl.Reference.NativeUVInputC3DisplacementLimit
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import all TiltedIsing.Impl.RG.ReferenceUVSteinerWeight
import Mathlib.Tactic

/-! # The scale-zero kinetic ratio on the common C.3 disc -/

public section

open Filter MeasureTheory Set Metric
open scoped Topology ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.RG.Weak51

private theorem ordinaryDisplacementLimit_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ γ > 0, ∃ C > 0, ∀ β : Fin 2 → Bool × Bool,
      let Side := {L : ℝ // 1 ≤ L}
      let X := (Fin 2 ⊕ Fin 0) → ℝ × ℝ
      let D (x : X) := x (.inl 1) - x (.inl 0)
      ∃ (U : K → Side → ℕ → VectorMeasure X ℂ)
        (V : K → ℕ → VectorMeasure X ℂ),
        (∀ (w : K) (L : Side) (top : NativeUVC3TopDilation) (r : ℕ),
          let hL := zero_lt_one.trans_le L.property
          let _ : Fact (0 < L.val) := ⟨hL⟩
          Tendsto (fun M : ℕ => VectorMeasure.etvDist (U w L r)
            (nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r Fin.elim0 β (.inl 0)))
            atTop (𝓝 0)) ∧
        (∀ (w : K) (r : ℕ), Tendsto (fun L : Side => VectorMeasure.etvDist (V w r) (U w L r))
          atTop (𝓝 0)) ∧
        (∀ (w : K) (r : ℕ), 0 < r →
          (∀ L : Side, IsFiniteMeasure (U w L r).variation ∧
            (∫⁻ z, 1 + ENNReal.ofReal (‖z‖^2) ∂((U w L r).map D).variation) ≤
              ENNReal.ofReal (C/γ^r)) ∧
          IsFiniteMeasure (V w r).variation ∧
          (∫⁻ z, 1 + ENNReal.ofReal (‖z‖^2) ∂((V w r).map D).variation) ≤ ENNReal.ofReal (C/γ^r)) := by
  obtain ⟨γ, hγ, C, hC, H⟩ := nativeUVC3Top_ordinaryDisplacementMoment_on_compact K hK hpos
  let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hsmall : Real.sqrt 1000 * ε ≤ 1/64 := by
    unfold ε
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  let top : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  obtain ⟨κ,hκ,η,hη,Hlim⟩ := nativeUVC3Top_planeDiagonal_on_compact K hK hpos ε hε hsmall top
  refine ⟨γ,hγ,C,hC,?_⟩
  intro β Side X D
  have hD : Measurable D := (measurable_pi_apply _).sub (measurable_pi_apply _)
  obtain ⟨U,V,A,hA,hCut,hSide,hDiag⟩ := Hlim 2 0 (by omega) Fin.elim0 β (.inl 0)
  have hUV (w : K) (L : Side) (top : NativeUVC3TopDilation) (r : ℕ) :
      let hL := zero_lt_one.trans_le L.property
      let _ : Fact (0 < L.val) := ⟨hL⟩
      Tendsto (fun M : ℕ => VectorMeasure.etvDist (U w L r)
        (nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r Fin.elim0 β (.inl 0)))
        atTop (𝓝 0) := by
    intro hL
    let _ : Fact (0 < L.val) := ⟨hL⟩
    let d := ENNReal.ofReal η ^ r
    let θ : ℝ≥0∞ := 3/4
    let W M := nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r Fin.elim0 β (.inl 0)
    have hd : d ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hη).ne'
    have hd' : d ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    have hbound (M : ℕ) : VectorMeasure.etvDist (U w L r) (W M) ≤ (d⁻¹*A) * θ^M := by
      have hTerm := (ENNReal.le_tsum r).trans (hCut w L top M)
      have hVar : (U w L r - W M).variation univ ≤ ∫⁻ x,
          nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x) ∂(U w L r - W M).variation := by
        rw [← lintegral_one]
        exact lintegral_mono fun x => nativeUVWeight_one_le κ hκ.le _
      have h := mul_le_mul' (le_refl (a := d⁻¹)) ((mul_le_mul' (le_refl (a := d)) hVar).trans hTerm)
      rwa [← mul_assoc, ENNReal.inv_mul_cancel hd hd', one_mul, ← mul_assoc] at h
    have ht : θ < 1 := by norm_num [θ, ENNReal.div_lt_iff]
    have hc : d⁻¹ * A ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hd) hA
    have hm := ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ht) (Or.inr hc)
    rw [mul_zero] at hm
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm
      (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall hbound)
  have hVolume (w : K) (r : ℕ) :
      Tendsto (fun L : Side => VectorMeasure.etvDist (V w r) (U w L r)) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun _ h => (not_lt_zero h).elim, fun a ha => ?_⟩
    have hmin : min 1 (a / 2) < a := by
      by_cases h : a = ⊤
      · exact (min_le_left _ _).trans_lt (h ▸ ENNReal.one_lt_top)
      · exact (min_le_right _ _).trans_lt (ENNReal.half_lt_self ha.ne' h)
    filter_upwards [hSide r (min 1 (a/2)) (lt_min zero_lt_one (ENNReal.half_pos ha.ne'))] with L hL
    rw [VectorMeasure.etvDist_comm]
    exact (hL w).trans_lt hmin
  refine ⟨U,V,hUV,hVolume,?_⟩
  intro w r hr
  have hU (L : Side) :
      (∫⁻ z, 1 + ENNReal.ofReal (‖z‖^2) ∂((U w L r).map D).variation) ≤ ENNReal.ofReal (C/γ^r) := by
    let hL := zero_lt_one.trans_le L.property
    let _ : Fact (0 < L.val) := ⟨hL⟩
    let W M := nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r Fin.elim0 β (.inl 0)
    apply secondMoment_le_of_etvDist_tendsto (fun M => (W M).map D)
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hUV w L top r)
        (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun M => ?_)
      exact displacement_etvDist_le D hD (U w L r) (W M)
    · exact Eventually.of_forall fun M => H w L hL L.property top M r hr β
  have hUf (L : Side) : IsFiniteMeasure (U w L r).variation := by
    let hL := zero_lt_one.trans_le L.property
    let _ : Fact (0 < L.val) := ⟨hL⟩
    let couplingNonempty : Nonempty (Fin (r+0)) := ⟨⟨0, by omega⟩⟩
    obtain ⟨M, hM⟩ := ((hUV w L top r).eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
    let W := nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r Fin.elim0 β (.inl 0)
    obtain ⟨_, _, _, _, _, _, Hpot⟩ := nativeUVTorusPotential_uniformBounds w.val 0 (hpos w.property) le_rfl
    have hW : IsFiniteMeasure W.variation :=
      topCoefficient_finiteVariation (r := r) L hL w (hpos w.property)
        (Hpot L hL L.property).continuous top 0 M Fin.elim0 β (.inl 0)
    exact finiteVariation_of_etvDist_lt_top _ W hM
  have hVf : IsFiniteMeasure (V w r).variation := by
    obtain ⟨L, hL⟩ := ((hVolume w r).eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
    have := hUf L
    exact finiteVariation_of_etvDist_lt_top _ (U w L r) hL
  refine ⟨fun L => ⟨hUf L, hU L⟩,hVf,?_⟩
  let L (n : ℕ) : Side := ⟨(1 : ℝ)+n, le_add_of_nonneg_right (Nat.cast_nonneg _)⟩
  have hL : Tendsto L atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro s
    have ht := tendsto_natCast_atTop_atTop (R := ℝ)
    filter_upwards [ht.eventually_ge_atTop s.val] with n hn
    exact hn.trans (le_add_of_nonneg_left zero_le_one)
  apply secondMoment_le_of_etvDist_tendsto (fun n => (U w (L n) r).map D)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ((hVolume w r).comp hL)
      (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun n => ?_)
    exact displacement_etvDist_le D hD (V w r) (U w (L n) r)
  · exact Eventually.of_forall fun n => hU (L n)

private theorem ordinaryUVRestart_gradTwo_hasSum_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ γ > 0, ∀ (G : AdaptedInfraredCutoffData),
      packet7InitialRadius G / 2 ∈ K →
    let s := packet7InitialRadius G / 2
    let c := packet7InitialRadius G
    let P := packet7C3Parameters G
    ∀ (L : ℝ) (hL : 0 < L) (hs : 0 < s) [Fact (0 < s*L)],
      1 ≤ s*L →
      ∀ (k : ℤ), (2 : ℝ)^k ≤ s → ∀ (top : NativeUVC3TopDilation),
      (∀ M : ℕ, ∀ n, P.uvCutoff L ((M : ℤ)+k+1) n = nativeUVC3TopCutoff (s*L) top M n) →
      (∀ n ∈ ({(0, 0), (0, -1), (-1, 0), (-1, -1)} : Finset (ℤ × ℤ)), n ∈ irModes c L) →
      let X := (Fin 2 ⊕ Fin 0) → ℝ × ℝ
      let D (x : X) := x (.inl 1) - x (.inl 0)
      ∀ (U : (Fin 2 → Bool × Bool) → ℕ → VectorMeasure X ℂ),
        (∀ β r, IsFiniteMeasure (U β r).variation) →
        (∀ β r, Tendsto (fun M : ℕ => VectorMeasure.etvDist (U β r)
          (nativeUVC3TopCoefficient (s*L) s (mul_pos hs hL) hs top 0 M (r+1) Fin.elim0 β (.inl 0)))
          atTop (𝓝 0)) →
        ∀ g : ℂ, ‖g / (P.discriminant : ℂ)‖ < γ →
          HasSum (fun r => ((g / (P.discriminant : ℂ))^(r+1) * (P.sqrtDisc : ℂ)) *
            ∑ β : Fin 2 → Bool × Bool,
              if (β 0 = (true, true) ∧ β 1 = (true, false)) ∨
                  (β 0 = (true, false) ∧ β 1 = (true, true)) then
                twoPointFourierMeshTwo (s*L) ((U β r).map D)
              else 0)
            ((finiteLocalValues c L (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L)).grad 1).2 := by
  obtain ⟨γ, hγ, H⟩ := nativeOrdinaryUVRestart_coord_hasSum_on_compact K hK hpos
  refine ⟨γ,hγ,?_⟩
  intro G hG s c P L hL hs _ hSide k hk top hTop hMode X D U hU hLim g hg
  let T := s*L
  let hT : 0 < T := mul_pos hs hL
  let R := gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L
  let E : Finset (ℤ × ℤ) := {(0, 0), (0, -1), (-1, 0), (-1, -1)}
  have hOrder (n : ℤ × ℤ) (hn : n ∈ E) :
      let j := irEquiv c L (⟨n, hMode n hn⟩, (1 : ℤˣ))
      let Q := ({phiIdx j false, phiIdx j true} : Finset (Fin (4*irDim c L)))
      ∃ A : ℕ → ℂ,
        (∀ r, Tendsto (fun N : ℤ => (-((L : ℂ)^2)) *
          packet7C3WardUVOrder G g L N (r+1) Fin.elim0 Fin.elim0 Q)
          atTop (𝓝 (A r))) ∧ HasSum A (twoPointKernel c L R n 1) := by
    intro j Q
    have hQ : Q.card = 2 := Finset.card_pair (phiIdx_false_lt_true j).ne
    obtain ⟨A,hA,hSum⟩ := H G hG L hL hSide g hg Q (by omega)
    refine ⟨fun r => (-((L : ℂ)^2)) * A r, fun r => (hA r).const_mul _, ?_⟩
    have hRead : twoPointKernel c L R n 1 = (-((L : ℂ)^2)) * (basis _).coord Q R := by
      rw [twoPointKernel, dite_eq_left (hMode n hn), pairCoeff, mul_neg, neg_mul]
      rfl
    exact hRead.symm ▸ hSum.mul_left _
  obtain ⟨A₀,hA₀,h₀⟩ := hOrder (0,0) (by simp [E])
  obtain ⟨A₁,hA₁,h₁⟩ := hOrder (0,-1) (by simp [E])
  obtain ⟨A₂,hA₂,h₂⟩ := hOrder (-1,0) (by simp [E])
  obtain ⟨A₃,hA₃,h₃⟩ := hOrder (-1,-1) (by simp [E])
  let scale := (L : ℂ) / (4 * Real.pi)
  let a r := scale * (A₀ r - A₁ r + A₂ r - A₃ r)
  have hSum : HasSum a ((finiteLocalValues c L R).grad 1).2 :=
    (((h₀.sub h₁).add h₂).sub h₃).mul_left scale
  let indicator (β : Fin 2 → Bool × Bool) :=
    (β 0 = (true, true) ∧ β 1 = (true, false)) ∨ (β 0 = (true, false) ∧ β 1 = (true, true))
  classical
  let W (β : Fin 2 → Bool × Bool) (M r : ℕ) := nativeUVC3TopCoefficient T s hT hs top 0 M (r+1) Fin.elim0 β (.inl 0)
  let b r := ((g / (P.discriminant : ℂ))^(r+1) * (P.sqrtDisc : ℂ)) *
    ∑ β : Fin 2 → Bool × Bool,
      if indicator β then twoPointFourierMeshTwo T ((U β r).map D) else 0
  have hcofinal : Tendsto (fun M : ℕ => (M : ℤ)+k+1) atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro N
    filter_upwards [eventually_ge_atTop ((N-k-1).toNat)] with M hM
    omega
  obtain ⟨_,_,_,_,_,_,Hpot⟩ := nativeUVTorusPotential_uniformBounds s 0 hs le_rfl
  have hv := (Hpot T hT hSide).continuous
  have hF (r : ℕ) (β : Fin 2 → Bool × Bool) :
      Tendsto (fun M : ℕ => twoPointFourierMeshTwo T ((W β M r).map D))
        atTop (𝓝 (twoPointFourierMeshTwo T ((U β r).map D))) := by
    have := hU β r
    let couplingNonempty : Nonempty (Fin ((r+1)+0)) := ⟨⟨0, by omega⟩⟩
    have hfin (M : ℕ) : IsFiniteMeasure (W β M r).variation :=
      topCoefficient_finiteVariation (r := r+1) T hT s hs hv top 0 M Fin.elim0 β (.inl 0)
    have hD : Measurable D := (measurable_pi_apply _).sub (measurable_pi_apply _)
    have hq (n : ℤ × ℤ) :=
      twoPointFourier_tendsto_of_variation D hD (fun M => W β M r) (U β r) hfin (hLim β r)
        (adaptedMode T n)
    exact ((((hq (0,0)).sub (hq (0,-1))).add (hq (-1,0))).sub (hq (-1,-1))).const_smul _
  have hab (r : ℕ) : a r = b r := by
    have ha := (((((hA₀ r).comp hcofinal).sub ((hA₁ r).comp hcofinal)).add
      ((hA₂ r).comp hcofinal)).sub ((hA₃ r).comp hcofinal)).const_mul scale
    have hEach (β : Fin 2 → Bool × Bool) :
        Tendsto (fun M : ℕ => if indicator β then twoPointFourierMeshTwo T ((W β M r).map D) else 0)
          atTop (𝓝 (if indicator β then twoPointFourierMeshTwo T ((U β r).map D) else 0)) := by
      by_cases h : indicator β
      · simpa only [ite_eq_left h] using hF r β
      · simpa only [ite_eq_right h] using
          (tendsto_const_nhds (x := (0 : ℂ)) (f := (atTop : Filter ℕ)))
    have hb := (tendsto_finsetSum Finset.univ fun β _ => hEach β).const_mul
      ((g / (P.discriminant : ℂ))^(r+1) * (P.sqrtDisc : ℂ))
    refine tendsto_nhds_unique ha (hb.congr' ?_)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
    exact (packet7C3WardUVOrder_gradTwo_eq_pinned (r := r+1) (by omega) G g L hL k hs hk
      top M hM (hTop M) hMode hSide).symm
  change HasSum b _
  rw [← funext hab]
  exact hSum

/-- The actual initial kinetic ratio on compact C.3 widths has a
linear small-coupling bound and the signed gradient has a plane limit.
The radius here is in the C.3 coupling units `g / Δ`. -/
theorem nativeOrdinaryUVRestart_kinetic_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
      ∀ (G : AdaptedInfraredCutoffData), packet7InitialRadius G / 2 ∈ K →
      let P := packet7C3Parameters G
      let c := packet7InitialRadius G
      let V (g : ℂ) := gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g
      ∃ J : ℂ → ℂ, J 0 = 0 ∧
        (∀ g : ℂ, ‖g / (P.discriminant : ℂ)‖ < d →
          Tendsto (fun L : ℝ => ((finiteLocalValues c L (V g L)).grad 1).2) atTop (𝓝 (J g)) ∧
          ‖nativeStepRatio G g 0‖ ≤ C * ‖g / (P.discriminant : ℂ)‖ ∧
          ‖nativeStepRatio G g 0‖ ≤ 1/2) := by
  obtain ⟨γ,hγ,C,hC,H⟩ := ordinaryDisplacementLimit_on_compact K hK hpos
  obtain ⟨ε,hε,HRestart⟩ := ordinaryUVRestart_gradTwo_hasSum_on_compact K hK hpos
  dsimp only at H
  choose U W hCut hVol hB using H
  let A : ℝ := Fintype.card (Fin 2 → Bool × Bool) * C
  have hA : 0 < A := by dsimp only [A]; positivity
  let B := 2 * A / γ
  have hB₀ : 0 < B := by dsimp [B]; positivity
  let d := min (γ / 2) (min ε (1 / (2*B)))
  have hd : 0 < d := lt_min (by positivity) (lt_min hε (by positivity))
  refine ⟨d, B, hd, hB₀, ?_⟩
  intro G hG P c V
  obtain ⟨hs,k,hk,top,hTop⟩ := packet7C3_selectedTopCarrier G
  let s := c/2
  let w : K := ⟨s,hG⟩
  let Side := {T : ℝ // 1 ≤ T}
  let T (L : ℝ) : Side := ⟨max 1 (s*L), le_max_left _ _⟩
  have hT : Tendsto T atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro a
    filter_upwards [eventually_ge_atTop (a.val/s)] with L hL
    exact (by simpa only [mul_comm] using (div_le_iff₀ hs).mp hL : a.val ≤ s*L)
      |>.trans (le_max_right _ _)
  have hTl : Tendsto (fun a : Side => a.val) atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro t
    filter_upwards [eventually_ge_atTop (⟨max 1 t, le_max_left _ _⟩ : Side)] with a ha
    exact (le_max_right _ _).trans ha
  have hTeq : ∀ᶠ L : ℝ in atTop, (T L).val = s*L ∧ 1 ≤ s*L := by
    filter_upwards [eventually_ge_atTop (1/s)] with L hL
    have hside : 1 ≤ s*L := by simpa only [mul_comm] using (div_le_iff₀ hs).mp hL
    exact ⟨max_eq_right hside,hside⟩
  let D (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) := x (.inl 1) - x (.inl 0)
  have hD : Measurable D := (measurable_pi_apply _).sub (measurable_pi_apply _)
  let keep (β : Fin 2 → Bool × Bool) :=
    (β 0 = (true, true) ∧ β 1 = (true, false)) ∨ (β 0 = (true, false) ∧ β 1 = (true, true))
  classical
  let U' β (t : Side) r := ((U β w t (r+1)).map D)
  let W' β r := ((W β w (r+1)).map D)
  let b (r : ℕ) := ∑ β : Fin 2 → Bool × Bool,
    if keep β then twoPointFourierFirstMomentTwo (W' β r) else 0
  let bT (t : Side) r := ∑ β : Fin 2 → Bool × Bool,
    if keep β then twoPointFourierMeshTwo t.val (U' β t r) else 0
  have hU' (β : Fin 2 → Bool × Bool) (t : Side) (r : ℕ) :
      IsFiniteMeasure (U' β t r).variation ∧
        (∫⁻ x, 1 + ENNReal.ofReal (‖x‖^2) ∂(U' β t r).variation) ≤ ENNReal.ofReal (C/γ^(r+1)) := by
    have h := (hB β w (r+1) (by omega)).1 t
    have := h.1
    exact ⟨inferInstanceAs (IsFiniteMeasure ((U β w t (r+1)).map D).variation),h.2⟩
  have hW' (β : Fin 2 → Bool × Bool) (r : ℕ) :
      IsFiniteMeasure (W' β r).variation ∧
        (∫⁻ x, 1 + ENNReal.ofReal (‖x‖^2) ∂(W' β r).variation) ≤ ENNReal.ofReal (C/γ^(r+1)) := by
    have h := (hB β w (r+1) (by omega)).2
    have := h.1
    exact ⟨inferInstanceAs (IsFiniteMeasure ((W β w (r+1)).map D).variation),h.2⟩
  have hLimitOrder (r : ℕ) : Tendsto (fun t : Side => bT t r) atTop (𝓝 (b r)) := by
    apply tendsto_finsetSum
    intro β _
    by_cases h : keep β
    · simp only [ite_eq_left h]
      have := (hW' β r).1
      refine wardKinetic_mesh_tendsto Subtype.val (fun t : Side => U' β t r) (W' β r)
        (C/γ^(r+1)) (by positivity) hTl (hW' β r).2
        (Eventually.of_forall fun t => hU' β t r) ?_
      have hVolr := hVol β w (r+1)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hVolr
        (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun t => ?_)
      rw [VectorMeasure.etvDist_comm]
      exact displacement_etvDist_le D hD _ _
    · simp only [ite_eq_right h]
      exact tendsto_const_nhds
  have hb (r : ℕ) : ‖b r‖ ≤ A/γ^(r+1) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _β : Fin 2 → Bool × Bool, C/γ^(r+1) := Finset.sum_le_sum fun β _ => by
        split_ifs
        · exact wardKinetic_firstMoment_bound (W' β r) (by positivity) (hW' β r).2
        · simp only [norm_zero]; positivity
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, A, mul_div_assoc]
  have hbT (t : Side) (r : ℕ) : ‖bT t r‖ ≤ A/γ^(r+1) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _β : Fin 2 → Bool × Bool, C/γ^(r+1) := Finset.sum_le_sum fun β _ => by
        split_ifs
        · have := (hU' β t r).1
          obtain ⟨hi,hBound⟩ := wardKinetic_weight_bound (U' β t r) (by positivity) (hU' β t r).2
          exact (norm_mesh_le (U' β t r) hi (zero_lt_one.trans_le t.property)).trans hBound
        · simp only [norm_zero]; positivity
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, A, mul_div_assoc]
  let Δ : ℂ := P.discriminant
  let J (g : ℂ) := ∑' r, ((g / Δ)^(r+1) * (P.sqrtDisc : ℂ)) * b r
  have hΔ : 0 < ‖Δ‖ := norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr P.discriminant_pos.ne')
  let R₀ := d * ‖Δ‖
  let majorant (r : ℕ) := P.sqrtDisc * A * (1/2 : ℝ)^(r+1)
  have hMajorant : Summable majorant := by
    exact (((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num))).mul_left _)
  have hMin (g : ℂ) (hg : g ∈ ball 0 R₀) : ‖g / Δ‖ < d := by
    rw [norm_div, div_lt_iff₀ hΔ]
    exact mem_ball_zero_iff.mp hg
  have hDom (g : ℂ) (hg : g ∈ ball 0 R₀) (r : ℕ) (x : ℂ) (hx : ‖x‖ ≤ A/γ^(r+1)) :
      ‖((g / Δ)^(r+1) * (P.sqrtDisc : ℂ)) * x‖ ≤ majorant r := by
    have hs' : ‖g / Δ‖ / γ ≤ 1/2 :=
      (div_le_iff₀ hγ).mpr ((hMin g hg).le.trans
        ((min_le_left _ _).trans_eq (by ring : γ/2 = (1/2)*γ)))
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg P.sqrtDisc_pos.le]
    calc
      _ ≤ (‖g / Δ‖^(r+1) * P.sqrtDisc) * (A/γ^(r+1)) :=
        mul_le_mul_of_nonneg_left hx (by positivity [P.sqrtDisc_pos])
      _ = P.sqrtDisc * A * (‖g / Δ‖/γ)^(r+1) := by rw [div_pow]; ring
      _ ≤ majorant r := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hs' _) (mul_nonneg P.sqrtDisc_pos.le hA.le)
  have hJ0 : J 0 = 0 := by simp [J]
  have hJV (g : ℂ) (hg : g ∈ ball 0 R₀) :
      Tendsto (fun L : ℝ => ((finiteLocalValues c L (V g L)).grad 1).2) atTop (𝓝 (J g)) := by
    have hSeries := tendsto_tsum_of_dominated_convergence hMajorant (fun r =>
      ((hLimitOrder r).comp hT).const_mul ((g / Δ)^(r+1) * (P.sqrtDisc : ℂ)))
      (Eventually.of_forall fun L r => hDom g hg r _ (hbT (T L) r))
    refine hSeries.congr' ?_
    let N : Finset (ℤ × ℤ) := {(0,0),(0,-1),(-1,0),(-1,-1)}
    have hMode : ∀ᶠ L : ℝ in atTop, ∀ n ∈ N, n ∈ irModes c L :=
      (N.eventually_all).mpr fun n _ => wardKinetic_mode_eventually c (by linarith) n
    filter_upwards [hTeq,hMode,eventually_gt_atTop (0 : ℝ)] with L hTL hML hL
    let periodPositive : Fact (0 < s*L) := ⟨mul_pos hs hL⟩
    let t : Side := ⟨s*L, hTL.2⟩
    have ht : T L = t := Subtype.ext hTL.1
    have h := HRestart G hG L hL hs hTL.2 k hk top (hTop L hL) hML
      (fun β r => U β w t (r+1)) (fun β r => ((hB β w (r+1) (by omega)).1 t).1)
      (fun β r => hCut β w t top (r+1)) g ((hMin g hg).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    simp only [Function.comp_apply, ht]
    exact h.tsum_eq
  refine ⟨J, hJ0, ?_⟩
  intro g hg
  have hg' : g ∈ ball (0 : ℂ) R₀ := by
    apply mem_ball_zero_iff.mpr
    exact (div_lt_iff₀ hΔ).mp (by simpa only [norm_div] using hg)
  have hv := hJV g hg'
  refine ⟨hv, ?_⟩
  let p := ‖g / Δ‖ / γ
  have hp₀ : 0 ≤ p := by positivity
  have hp : p ≤ 1/2 := (div_le_iff₀ hγ).mpr (by
    have hh := hg.le.trans (min_le_left (γ / 2) (min ε (1 / (2*B))))
    linarith)
  have hRatio : nativeStepRatio G g 0 = -J g / (P.sqrtDisc : ℂ) := by
    change -(limUnder atTop (fun L : ℝ => ((finiteLocalValues c L (V g L)).grad 1).2)) /
      (P.sqrtDisc : ℂ) = _
    rw [hv.limUnder_eq]
  have hcol (r : ℕ) : ‖((g / Δ)^(r+1) * (P.sqrtDisc : ℂ)) * b r‖ ≤
      (P.sqrtDisc * A) * p^(r+1) := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg P.sqrtDisc_pos.le]
    refine (mul_le_mul_of_nonneg_left (hb r) (by positivity [P.sqrtDisc_pos])).trans_eq ?_
    rw [show p = ‖g / Δ‖ / γ from rfl, div_pow]
    ring
  have hgeom : Summable (fun r : ℕ => p^(r+1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hp₀ (by linarith))
  have hbound : ‖J g‖ ≤ P.sqrtDisc * A * (p / (1-p)) := by
    have hh := tsum_of_norm_bounded
      (f := fun r => ((g / Δ)^(r+1) * (P.sqrtDisc : ℂ)) * b r)
      ((hgeom.mul_left (P.sqrtDisc * A)).hasSum) hcol
    have he : (∑' r : ℕ, p^(r+1)) = p / (1-p) := by
      simp_rw [pow_succ]
      rw [tsum_mul_right, tsum_geometric_of_lt_one hp₀ (by linarith)]
      ring
    simpa only [J, tsum_mul_left, he] using hh
  have hnorm : ‖nativeStepRatio G g 0‖ ≤ B * ‖g / Δ‖ := by
    rw [hRatio, norm_div, norm_neg, Complex.norm_of_nonneg P.sqrtDisc_pos.le,
      div_le_iff₀ P.sqrtDisc_pos]
    refine hbound.trans ?_
    have hfrac : p / (1-p) ≤ 2*p :=
      (div_le_iff₀ (by linarith)).mpr (by nlinarith [mul_nonneg hp₀ (sub_nonneg.mpr hp)])
    refine (mul_le_mul_of_nonneg_left hfrac (by positivity [P.sqrtDisc_pos])).trans_eq ?_
    dsimp [B, p]
    ring
  refine ⟨hnorm, hnorm.trans ?_⟩
  have hgB := hg.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  exact (mul_le_mul_of_nonneg_left hgB hB₀.le).trans_eq (by field_simp [hB₀.ne'])

/-- The initial native shell has a common small kinetic ratio on the
selected member. The bound is in the original bare coupling, with the
radius and constant chosen before the chart. -/
theorem selectedNativeUV_kinetic_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
        let D := packet7C3SelectedChart P i
        ‖nativeStepRatio D g 0‖ ≤ C * ‖g‖ ∧ ‖nativeStepRatio D g 0‖ ≤ 1/2 ∧
          nativeDivisor D g 0 ≠ 0 := by
  let l := s.val / (4 * (1 + b * s.val))
  let K := Icc l (1/2)
  have hl : 0 < l := div_pos s.property (mul_pos (by norm_num)
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.hb.le s.property.le)))
  have hpos : K ⊆ Ioi 0 := fun _ hw => hl.trans_le hw.1
  obtain ⟨d, C, hd, hC, H⟩ := nativeOrdinaryUVRestart_kinetic_on_compact K isCompact_Icc hpos
  have hs : 0 < s.val ^ 2 := pow_pos s.property 2
  refine ⟨d * s.val^2, C / s.val^2, mul_pos hd hs, div_pos hC hs, ?_⟩
  intro i g hg D
  obtain ⟨J, _, hJ⟩ := H D (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  have hu := norm_selected_div_discriminant_le P i g
  obtain ⟨_, hz, hhalf⟩ := hJ g (hu.trans_lt ((div_lt_iff₀ hs).mpr hg))
  refine ⟨hz.trans ((mul_le_mul_of_nonneg_left hu hC.le).trans_eq (by ring)), hhalf, ?_⟩
  change 1 + nativeStepRatio D g 0 ≠ 0
  intro h
  have he : nativeStepRatio D g 0 = -1 := by linear_combination h
  norm_num [he] at hhalf

end TiltedIsing.Impl.Reference.Packet7R1
