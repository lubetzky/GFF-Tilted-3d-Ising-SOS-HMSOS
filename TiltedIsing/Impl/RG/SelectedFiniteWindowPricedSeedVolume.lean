-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowSeedVolumePassage
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliarySteinerSeedEnvelope
import TiltedIsing.Impl.RG.SelectedFiniteWindowPlanePriceLimit
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryRatioCutoff
import TiltedIsing.Impl.RG.CoefficientRgSourceFlowGrowth
import TiltedIsing.Impl.RG.SelectedFiniteWindowSeedSteinerInterpolation

/-! # Transfer of the ordinary seed price through the physical period -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock TwoRun.PlaneContract

private theorem seedPlanarPrice_le_of_etvDist
    {I α : Type*} [Fintype I] [Nonempty I] {l : Filter α} [l.NeBot] [l.IsCountablyGenerated]
    (T : α → Ioi (0 : ℝ)) (hT : Tendsto (fun t => (T t).val) l atTop)
    {κ : ℝ} (hκ : 0 ≤ κ) (U : α → VectorMeasure (I → ℝ × ℝ) ℂ)
    (V : VectorMeasure (I → ℝ × ℝ) ℂ) (M : ℝ≥0∞)
    (hLim : Tendsto (fun t => VectorMeasure.etvDist (U t) V) l (𝓝 0))
    (hU : ∀ᶠ t in l, ∫⁻ x, referencePlanar_steinerWeight κ x ∂(U t).variation ≤ M) :
    ∫⁻ x, referencePlanar_steinerWeight κ x ∂V.variation ≤ M := by
  have hRev : Tendsto (fun t => (V - U t).variation univ) l (𝓝 0) :=
    hLim.congr fun t => VectorMeasure.etvDist_comm (U t) V
  have h := finiteWindowPlaneSteiner_mass_le_of_periodVariation T hT 1 κ one_pos hκ U V hRev M
  simp only [one_mul, one_smul] at h
  apply h
  filter_upwards [hU] with t ht
  letI : Fact (0 < (T t).val) := ⟨(T t).property⟩
  exact (lintegral_mono (referencePlanar_torusSteinerWeight_le_planar _ _ hκ)).trans ht

private theorem seedPlanarPrice_le_of_auxiliaryVariation
    {I : Type*} [Fintype I] [Nonempty I] {s κ : ℝ} (hs : 0 < s) (hκ : 0 ≤ κ)
    (A : ℝ → VectorMeasure (I → ℝ × ℝ) ℂ) (U : VectorMeasure (I → ℝ × ℝ) ℂ)
    (M : ℝ≥0∞)
    (hLim : Tendsto (fun B => VectorMeasure.etvDist (A B) U) atTop (𝓝 0))
    (hA : ∀ (T : ℝ) [Fact (0 < T)], ∫⁻ x, referenceUV_torusSteinerWeight T κ x
      ∂(A (T/s)).variation ≤ M) :
    ∫⁻ x, referencePlanar_steinerWeight κ x ∂U.variation ≤ M := by
  let T (B : ℝ) : Ioi (0 : ℝ) := ⟨s * max 1 B, mul_pos hs
    (zero_lt_one.trans_le (le_max_left _ _))⟩
  have hT : Tendsto (fun B => (T B).val) atTop atTop :=
    (tendsto_id.const_mul_atTop hs).congr'
      ((eventually_ge_atTop (1 : ℝ)).mono fun B hB => by simp only [T, id_eq, max_eq_right hB])
  have hRev : Tendsto (fun B => (U - A B).variation univ) atTop (𝓝 0) :=
    hLim.congr fun B => VectorMeasure.etvDist_comm (A B) U
  have h := finiteWindowPlaneSteiner_mass_le_of_periodVariation T hT 1 κ one_pos hκ A U hRev M
  simp only [one_mul, one_smul] at h
  refine h ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with B hB
  letI : Fact (0 < (T B).val) := ⟨(T B).property⟩
  have he : (T B).val / s = B := by
    simp only [T, max_eq_right hB, mul_comm s B, mul_div_cancel_right₀ _ hs.ne']
  simpa only [he] using hA (T B).val

/-- A common price on the calibrated seed, measured at every positive
auxiliary period, passes to the fixed-period cutoff-limit rows and to
their common plane rows. The comparison spends half the exponent. -/
theorem finiteWindow_seedRows_volume_tendsto_of_auxiliaryPrice
    {I : Type*} [Fintype I] [Nonempty I] {s κ : ℝ} (hs : 0 < s) (hκ : 0 < κ)
    {α : Type*} {l : Filter α} [l.NeBot] [l.IsCountablyGenerated]
    (T : α → Ioi (0 : ℝ)) (hT : Tendsto (fun L => (T L).val) l atTop)
    (A : α → ℕ → ℝ → VectorMeasure (I → ℝ × ℝ) ℂ)
    (U : α → ℕ → VectorMeasure (I → ℝ × ℝ) ℂ)
    (V : α → VectorMeasure (I → ℝ × ℝ) ℂ) (Y : VectorMeasure (I → ℝ × ℝ) ℂ)
    (M : ℝ≥0∞) (hM : M < ⊤)
    (hAux : ∀ᶠ L in l, ∀ N, Tendsto (fun B => VectorMeasure.etvDist (A L N (s*B)) (U L N))
      atTop (𝓝 0))
    (hCut : ∀ᶠ L in l, Tendsto (fun N => VectorMeasure.etvDist (U L N) (V L)) atTop (𝓝 0))
    (hVol : Tendsto (fun L => VectorMeasure.etvDist (V L) Y) l (𝓝 0))
    (hPrice : ∀ᶠ L in l, ∀ᶠ N in atTop, ∀ B : ℝ, ∀ [Fact (0 < B)],
      ∫⁻ x, referenceUV_torusSteinerWeight B κ x ∂(A L N B).variation ≤ M) :
    (∀ᶠ L in l, (∫⁻ x, referencePlanar_steinerWeight κ x ∂(V L).variation) ≤ M ∧
      (∀ᶠ N in atTop, ∫⁻ x, referencePlanar_steinerWeight κ x ∂(U L N).variation ≤ M) ∧
      Tendsto (fun N => ∫⁻ x, referencePlanar_steinerWeight (κ/2) x
        ∂(U L N - V L).variation) atTop (𝓝 0)) ∧
    (∫⁻ x, referencePlanar_steinerWeight κ x ∂Y.variation) ≤ M ∧
    Tendsto (fun L => ∫⁻ x, referencePlanar_steinerWeight (κ/2) x ∂(V L - Y).variation)
      l (𝓝 0) := by
  let t (N : ℕ) : Ioi (0 : ℝ) := ⟨(N : ℝ)+1, by change 0 < (N : ℝ)+1; positivity⟩
  have ht : Tendsto (fun N => (t N).val) atTop atTop := by
    have h : Tendsto (fun N : ℕ => ((N+1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    simpa only [t, Nat.cast_add, Nat.cast_one] using h
  have hU : ∀ᶠ L in l, ∀ᶠ N in atTop,
      ∫⁻ x, referencePlanar_steinerWeight κ x ∂(U L N).variation ≤ M := by
    filter_upwards [hAux, hPrice] with L hAL hPL
    filter_upwards [hPL] with N hPN
    apply seedPlanarPrice_le_of_auxiliaryVariation hs hκ.le _ _ M (hAL N)
    intro B hB
    simpa only [show s*(B/s) = B by field_simp] using hPN B
  have hV : ∀ᶠ L in l, ∫⁻ x, referencePlanar_steinerWeight κ x ∂(V L).variation ≤ M := by
    filter_upwards [hU, hCut] with L hUL hCL
    exact seedPlanarPrice_le_of_etvDist t ht hκ.le (U L) (V L) M hCL hUL
  have hY := seedPlanarPrice_le_of_etvDist T hT hκ.le V Y M hVol hV
  refine ⟨?_,hY,finiteWindow_seedPlanarVariation_tendsto_halfSpatialReserve hκ V Y M hM.ne
    hV hY hVol⟩
  filter_upwards [hU,hV,hCut] with L hUL hVL hCL
  exact ⟨hVL,hUL,finiteWindow_seedPlanarVariation_tendsto_halfSpatialReserve hκ (U L)
    (V L) M hM.ne hUL hVL hCL⟩

/-- The compact-width positive seed envelope survives the physical cutoff
and period limits with its original arity and coupling-order price. -/
theorem finiteWindow_positiveSeed_volume_passages_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) (A : ℝ) (hA : 0 < A) :
    ∃ κ δ C : ℝ, 0 < κ ∧ 0 < δ ∧ 0 < C ∧
      ∀ (D : AdaptedInfraredCutoffData), packet7InitialRadius D/2 ∈ K →
        ∀ g : ℝ, ‖(g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖ < δ →
        let s := packet7InitialRadius D/2
        let Side := {L : ℝ // max 1 s⁻¹ ≤ L}
        let l : Filter Side := atTop
        let w (L : Side) (N : ℕ) : Window :=
          ⟨D,L.val,zero_lt_one.trans_le ((le_max_left _ _).trans L.property),N⟩
        let a (L : Side) (N : ℕ) := zAt (w L N) g 0
        let P := Σ k : ℕ, ℕ × (Fin (2*(k+1)) → Bool × Bool)
        let o (k : ℕ) : Slots (2*(k+1)) 0 := .inl ⟨0, by omega⟩
        let X (L : Side) (N k n : ℕ) (β : Fin (2*(k+1)) → Bool × Bool) :=
          ((lift (w L N) (n+1) Fin.elim0 β (o k)).plane).map (fun x => s • x)
        let U (L : Side) (N : ℕ) (q : P) : VM (2*(q.1+1)) 0 :=
          auxiliaryCompensatedPlaneSeed D g (a L N) (X L N) (.inl q)
        ‖nativeStepRatio D (g : ℂ) 0‖ ≤ 1/4 →
          ∃ (E : ℕ → ℕ → ℝ≥0∞)
            (V : Side → (q : P) → VM (2*(q.1+1)) 0) (Y : (q : P) → VM (2*(q.1+1)) 0),
            (∑' k : ℕ, (16 : ℝ≥0∞)^(k+1) * ∑' n, E k n) ≤
              ENNReal.ofReal (C * ‖(g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖) ∧
            ∀ q : P,
              let W := referencePlanar_steinerWeight (κ/2) (I := Slots (2*(q.1+1)) 0)
              let F := referencePlanar_steinerWeight κ (I := Slots (2*(q.1+1)) 0)
              let b := ENNReal.ofReal (A^(2*(q.1+1)))
              (∀ᶠ L in l, b * (∫⁻ x, F x ∂(V L q).variation) ≤ E q.1 q.2.1 ∧
                Tendsto (fun N => ∫⁻ x, W x ∂(U L N q - V L q).variation) atTop (𝓝 0)) ∧
              b * (∫⁻ x, F x ∂(Y q).variation) ≤ E q.1 q.2.1 ∧
              Tendsto (fun L => ∫⁻ x, W x ∂(V L q - Y q).variation) l (𝓝 0) := by
  obtain ⟨κ,δ,C,hκ,hδ,hC,H⟩ := finiteWindow_auxiliaryPositiveWord_steinerEnvelope_on_compact
    K hK hpos A hA
  obtain ⟨δr,hδr,HR⟩ := finiteWindow_zAt_zero_iteratedRatio_on_compact K hK hpos
  obtain ⟨δc,hδc,HC⟩ := finiteWindow_zAt_zero_cutoff_then_period_on_compact K hK hpos
  refine ⟨κ,min δ (min δr δc),C,hκ,lt_min hδ (lt_min hδr hδc),hC,?_⟩
  intro D hWidth g hg s Side l w a P o X U hz
  let z := nativeStepRatio D (g : ℂ) 0
  let base := max 1 s⁻¹
  have hs := packet7InitialRadius_half_pos D
  have hSide : l = comap (Subtype.val : Side → ℝ) atTop := atTop_Ici_eq base
  letI : l.IsCountablyGenerated := hSide ▸ inferInstance
  letI : l.NeBot := hSide ▸ comap_neBot_iff_frequently.2
    ((frequently_atTop.2 fun B => ⟨max base B, le_max_right _ _, ⟨⟨_,le_max_left _ _⟩,rfl⟩⟩))
  have hL : Tendsto (Subtype.val : Side → ℝ) l atTop := by
    rw [hSide]
    exact tendsto_comap
  let T (L : Side) : Ioi (0 : ℝ) := ⟨s*L.val, mul_pos hs (w L 0).pos⟩
  have hT : Tendsto (fun L => (T L).val) l atTop := hL.const_mul_atTop hs
  have hz₀ : 1 + z ≠ 0 := by
    intro h
    have he := congrArg norm (eq_neg_of_add_eq_zero_right h)
    rw [norm_neg, norm_one] at he
    linarith
  have hR : Tendsto (fun p : Side × ℕ => a p.1 p.2) (l.curry atTop) (𝓝 z) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => eventually_curry_iff.mpr ?_
    have h := HR D hWidth g (hg.trans_le ((min_le_right _ _).trans (min_le_left _ _))) ε hε
    filter_upwards [hL.eventually h] with L hL
    simpa only [dist_eq_norm] using hL (w L 0).pos
  obtain ⟨Z,hZ,hZVolume⟩ := HC D hWidth g
    (hg.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hCutRatio : ∀ᶠ L in l, 1 + Z L.val ≠ 0 ∧ Tendsto (a L) atTop (𝓝 (Z L.val)) := by
    filter_upwards [hL.eventually hZ,
      Metric.tendsto_nhds.mp (hZVolume.comp hL) (1/4) (by norm_num)] with L hCL hZL
    refine ⟨?_,hCL (w L 0).pos⟩
    change dist (Z L.val) z < 1/4 at hZL
    rw [dist_eq_norm] at hZL
    have hN := norm_add_le (Z L.val - z) z
    rw [sub_add_cancel] at hN
    intro h
    have he := congrArg norm (eq_neg_of_add_eq_zero_right h)
    rw [norm_neg, norm_one] at he
    linarith
  obtain ⟨E,hE,hPrice⟩ := H D hWidth g (hg.trans_le (min_le_left _ _))
  obtain ⟨V,Y,hCut,hVol⟩ := finiteWindow_auxiliaryCompensatedSeed_volume_passages D g
    (fun L : Side => Z L.val) z hz₀ hR hCutRatio
  have hGuard : ∀ᶠ p : Side × ℕ in l.curry atTop, ‖(1 + a p.1 p.2)⁻¹‖ ≤ 2 := by
    filter_upwards [Metric.tendsto_nhds.mp hR (1/4) (by norm_num)] with p hp
    rw [dist_eq_norm] at hp
    have hn := (norm_add_le (a p.1 p.2 - z) z)
    rw [sub_add_cancel] at hn
    have hn' : ‖a p.1 p.2‖ ≤ 1/2 := by linarith
    exact (norm_inv_one_add_le _ hn').trans (by linarith)
  refine ⟨E,fun L q => V L (.inl q),fun q => Y (.inl q),hE,?_⟩
  intro q W F b
  letI : Nonempty (Slots (2*(q.1+1)) 0) := ⟨o q.1⟩
  letI : Nonempty (Slots (auxiliaryCompensatedDegree (.inl q)) 0) := ⟨o q.1⟩
  let e := E q.1 q.2.1 / b
  have hb : b ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hA _)).ne'
  have hbt : b ≠ ⊤ := ENNReal.ofReal_ne_top
  have he : E q.1 q.2.1 < ⊤ := by
    have hk := (ENNReal.le_tsum (f := fun k => (16 : ℝ≥0∞)^(k+1) * ∑' n, E k n) q.1).trans hE
    refine (ENNReal.le_tsum (f := E q.1) q.2.1).trans_lt ?_
    exact ENNReal.lt_top_of_mul_ne_top_right (hk.trans_lt ENNReal.ofReal_lt_top).ne
      (pow_ne_zero _ (by norm_num))
  have he' : e < ⊤ := (ENNReal.div_ne_top he.ne hb).lt_top
  have mass : ∀ᶠ L in l, ∀ᶠ N in atTop, ∀ B : ℝ, ∀ [Fact (0 < B)],
      ∫⁻ x, referenceUV_torusSteinerWeight B κ x
        ∂(auxiliaryCompensatedMeasure (w L N) g B (a L N) (.inl q)).variation ≤ e := by
    filter_upwards [hL.eventually hPrice, eventually_curry_iff.mp hGuard] with L hPL hGL
    filter_upwards [hPL (w L 0).pos, hGL] with N hPN hGN
    intro B hB
    refine (ENNReal.le_div_iff_mul_le (Or.inl hb) (Or.inl hbt)).mpr ?_
    rw [mul_comm]
    exact hPN B (a L N) hGN q
  have hAuxLim : ∀ᶠ L in l, ∀ N, Tendsto (fun B : ℝ => VectorMeasure.etvDist
      (auxiliaryCompensatedMeasure (w L N) g (s*B) (a L N) (.inl q)) (U L N q)) atTop (𝓝 0) := by
    filter_upwards [hCut] with L hL
    obtain ⟨κ',hκ',hK'⟩ := hL
    intro N
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ((hK' (.inl q)).1 N)
      (fun _ => bot_le) fun B => ?_
    unfold VectorMeasure.etvDist
    rw [← lintegral_one]
    exact lintegral_mono (referencePlanar_steinerWeight_one_le κ' hκ'.le)
  have hCutLim : ∀ᶠ L in l, Tendsto (fun N => VectorMeasure.etvDist
      (U L N q) (V L (.inl q))) atTop (𝓝 0) := by
    filter_upwards [hCut] with L hL
    obtain ⟨κ',hκ',hK'⟩ := hL
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hK' (.inl q)).2
      (fun _ => bot_le) fun N => ?_
    unfold VectorMeasure.etvDist
    rw [← lintegral_one]
    exact lintegral_mono (referencePlanar_steinerWeight_one_le κ' hκ'.le)
  obtain ⟨hVL,hY,hLim⟩ := finiteWindow_seedRows_volume_tendsto_of_auxiliaryPrice hs hκ T hT
    (fun L N B => auxiliaryCompensatedMeasure (w L N) g B (a L N) (.inl q))
    (fun L N => U L N q) (fun L => V L (.inl q)) (Y (.inl q)) e he' hAuxLim hCutLim
    (hVol (.inl q)).2 mass
  have unscale {x : ℝ≥0∞} (hx : x ≤ e) : b*x ≤ E q.1 q.2.1 := by
    rw [mul_comm]
    exact (ENNReal.le_div_iff_mul_le (Or.inl hb) (Or.inl hbt)).mp hx
  exact ⟨hVL.mono fun _ h => ⟨unscale h.1,h.2.2⟩, unscale hY,hLim⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
