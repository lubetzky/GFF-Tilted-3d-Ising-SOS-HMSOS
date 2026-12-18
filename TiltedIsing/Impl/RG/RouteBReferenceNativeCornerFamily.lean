-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeCornerWordLimit
public import TiltedIsing.Impl.Reference.PositionPlaneComparison
import TiltedIsing.Impl.RG.RouteBReferenceNativeProbeRows
import TiltedIsing.Impl.Reference.NativeSuccessorTrimWords
import TiltedIsing.Impl.Reference.PositionShellSectorReadout
import TiltedIsing.Impl.RG.ReferenceUVTorusShellMixedVariation
import TiltedIsing.Impl.RG.ReferencePlanarQuotientSteiner
import TiltedIsing.Impl.Reference.LabelledRetainedTranslation

/-! # Summing the corner comparison on the matched marked words -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem cornerWord_sub {f : ℕ} (c L T : ℝ) [Fact (0 < T)]
    (a : ℂ) (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (U V : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation] :
    nativeSuccessorPairedJetWord c L T a β dirs (U-V) =
      nativeSuccessorPairedJetWord c L T a β dirs U -
        nativeSuccessorPairedJetWord c L T a β dirs V := by
  apply (basis _).ext_elem_iff.mpr
  intro u
  change (basis _).coord u (nativeSuccessorPairedJetWord c L T a β dirs (U-V)) =
    (basis _).coord u (nativeSuccessorPairedJetWord c L T a β dirs U -
      nativeSuccessorPairedJetWord c L T a β dirs V)
  simp only [map_sub, coord_nativeSuccessorPairedJetWord, nativeSuccessorPairedJetCoord,
    referenceUV_restoreCoefficient_sub]
  let F := nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord u) β
    (fun i => (dirs i).map ![(1,0),(0,1)])
  obtain ⟨hm, M, hM⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded c L T a
    ((basis _).coord u) β (fun i => (dirs i).map ![(1,0),(0,1)])
  have hF : Measurable (fun y : (Fin f ⊕ Fin 1) → ℝ × ℝ => F (y ∘ Sum.inl)) :=
    hm.comp (Measurable.of_eval fun l => measurable_pi_apply (Sum.inl l : Fin f ⊕ Fin 1))
  have hInt (W : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ)
      [IsFiniteMeasure W.variation] :
      (referenceUV_restoreCoefficient T W).Integrable
        (fun y : (Fin f ⊕ Fin 1) → ℝ × ℝ => F (y ∘ Sum.inl)) := by
    letI : IsFiniteMeasure (referenceUV_restoreCoefficient T W).variation :=
      isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T W)
    exact Integrable.of_bound hF.aestronglyMeasurable M (Eventually.of_forall fun y => hM (y ∘ Sum.inl))
  exact VectorMeasure.integral_sub_vectorMeasure (B := ContinuousLinearMap.mul ℝ ℂ) (hInt U) (hInt V)

private theorem cornerWord_difference_tendsto
    (D : AdaptedInfraredCutoffData) (w : ℤˣ) (a : ℂ) (n m : ℤ × ℤ)
    (hn₁ : n.1 = -1 ∨ n.1 = 0) (hn₂ : n.2 = -1 ∨ n.2 = 0)
    (hm₁ : m.1 = -1 ∨ m.1 = 0) (hm₂ : m.2 = -1 ∨ m.2 = 0)
    {l : Filter (Ioi (0 : ℝ))} [l.IsCountablyGenerated]
    (hIndex : Tendsto (Subtype.val : Ioi (0 : ℝ) → ℝ) l atTop)
    (hCorner : ∀ᶠ L in l, n ∈ irModes (packet7InitialRadius D) L.val ∧
      m ∈ irModes (packet7InitialRadius D) L.val)
    {f : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (V : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure V.variation] :
    let c := packet7InitialRadius D
    let row (k : ℤ × ℤ) (L : Ioi (0 : ℝ)) :=
      let T := c/2 * L.val
      letI : Fact (0 < T) := ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) L.property⟩
      nativeSourceProbe c L.val k w w (nativeSuccessorPairedJetWord c L.val T a β dirs V)
    Tendsto (fun L => row n L - row m L) l (𝓝 0) := by
  by_cases hf : f = 2
  · subst f
    have hnLim := routeB_nativeCornerPairWord_tendsto (fun L : Ioi (0 : ℝ) => L) hIndex
      D w a n hn₁ hn₂ (hCorner.mono fun _ h => h.1) β dirs V
    have hmLim := routeB_nativeCornerPairWord_tendsto (fun L : Ioi (0 : ℝ) => L) hIndex
      D w a m hm₁ hm₂ (hCorner.mono fun _ h => h.2) β dirs V
    simpa only [sub_self] using hnLim.sub hmLim
  · intro c row
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hCorner] with L hL
    let T := c/2*L.val
    let : Fact (0 < T) := ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) L.property⟩
    have hz (k : ℤ × ℤ) (hk : k ∈ irModes c L.val) : row k L = 0 := by
      obtain ⟨_, _, he⟩ := routeB_nativeDiagonalProbe_eq_neutralCoord c L.val T k w hk
      let p := irEquiv c L.val (⟨k, hk⟩, w)
      have hCard : ({phiIdx p true, phiIdx p false} : Finset (Fin (4*irDim c L.val))).card = 2 :=
        Finset.card_pair (phiIdx_false_lt_true p).ne.symm
      unfold row
      rw [he, LinearMap.smul_apply, smul_eq_mul]
      rw [nativeSuccessorPairedJetWord_coord_eq_zero_of_card_ne c L.val T a β dirs V
        (by change ({phiIdx p true, phiIdx p false} : Finset _).card ≠ f
            rw [hCard]
            exact Ne.symm hf), mul_zero]
    rw [hz n hL.1, hz m hL.2, sub_zero]

/-- Two retained corner probes of the same moving marked words have
vanishing difference. A single finite plane mass controls both fixed
tests and a common torus comparison mass controls the change of words. -/
theorem routeB_nativeCornerDifference_tendsto_of_matchedWords
    {I : Type*} (D : AdaptedInfraredCutoffData) (w : ℤˣ) (a : ℂ)
    (n m : ℤ × ℤ)
    (hn₁ : n.1 = -1 ∨ n.1 = 0) (hn₂ : n.2 = -1 ∨ n.2 = 0)
    (hm₁ : m.1 = -1 ∨ m.1 = 0) (hm₂ : m.2 = -1 ∨ m.2 = 0)
    (f : I → ℕ) (β : ∀ t, Fin (f t) → Bool × Bool) (dirs : ∀ t, Fin (f t) → List (Fin 2))
    (κ ρ r : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hr : 0 < r)
    (U : (L : ℝ) → ∀ t, VectorMeasure ((Fin (f t) ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (V : ∀ t, VectorMeasure ((Fin (f t) ⊕ Fin 1) → ℝ × ℝ) ℂ)
    [∀ t, IsFiniteMeasure (V t).variation]
    (S : (L : ℝ) → Alg (irDim (packet7InitialRadius D) L)) :
    let c := packet7InitialRadius D
    let T (L : ℝ) := c/2*L
    nativeJetPlaneFamilyMass f κ ρ r r dirs V < ⊤ →
    Tendsto (fun L => nativeJetFamilyMassAt f (T L) κ ρ r r dirs (U L - V)) atTop (𝓝 0) →
    (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      letI : Fact (0 < T L) := ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) hL⟩
      n ∈ irModes c L ∧ m ∈ irModes c L ∧
      (∀ t, IsFiniteMeasure (U L t).variation) ∧
      ∀ k ∈ ({n,m} : Finset (ℤ × ℤ)),
        HasSum (fun t => nativeSourceProbe c L k w w
          (nativeSuccessorPairedJetWord c L (T L) a (β t) (dirs t) (U L t)))
          (nativeSourceProbe c L k w w (S L))) →
    Tendsto (fun L : ℝ => nativeSourceProbe c L n w w (S L) -
      nativeSourceProbe c L m w w (S L)) atTop (𝓝 0) := by
  classical
  intro c T hPlane hCmp hRead
  let l := comap (Subtype.val : Ioi (0 : ℝ) → ℝ) atTop
  have hIndex : Tendsto (Subtype.val : Ioi (0 : ℝ) → ℝ) l atTop := tendsto_comap
  have hs : 0 < c/2 := half_pos (packet7InitialRadius_pos D)
  have hT : Tendsto T atTop atTop := Tendsto.const_mul_atTop hs tendsto_id
  let row (k : ℤ × ℤ) (L : Ioi (0 : ℝ)) (t : I)
      (W : VectorMeasure ((Fin (f t) ⊕ Fin 1) → ℝ × ℝ) ℂ) :=
    haveI : Fact (0 < T L.val) := ⟨mul_pos hs L.property⟩
    nativeSourceProbe c L.val k w w
      (nativeSuccessorPairedJetWord c L.val (T L.val) a (β t) (dirs t) W)
  let C := ENNReal.ofReal (2 * ((c/2)⁻¹)^2 * ‖a‖⁻¹^2 / ρ^2)
  let E (t : I) := ENNReal.ofReal (ρ^(f t) * (Real.sqrt r)^(f t) *
    r^(ordinaryJetOrder (dirs t) + 1) / r^2) *
      ∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂(V t).variation
  have hMesh : ∀ᶠ L in l, Real.pi / T L.val ≤ r :=
    (tendsto_const_nhds.div_atTop (hT.comp hIndex)).eventually_le_const hr
  have hCorner : ∀ᶠ L in l, n ∈ irModes c L.val ∧ m ∈ irModes c L.val :=
    (hIndex.eventually hRead).mono fun L hL => ⟨(hL L.property).1, (hL L.property).2.1⟩
  have hBound (L : Ioi (0 : ℝ)) (hM : Real.pi / T L.val ≤ r)
      (k : ℤ × ℤ) (hk : k ∈ irModes c L.val) (hk₁ : k.1 = -1 ∨ k.1 = 0)
      (hk₂ : k.2 = -1 ∨ k.2 = 0) (t : I)
      (W : VectorMeasure ((Fin (f t) ⊕ Fin 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure W.variation] :
      letI : Fact (0 < r*T L.val) := ⟨mul_pos hr (mul_pos hs L.property)⟩
      ‖row k L t W‖ₑ ≤ C * nativeJetMass (T L.val) κ ρ r r (dirs t) W := by
    let : Fact (0 < T L.val) := ⟨mul_pos hs L.property⟩
    let : Fact (0 < r*T L.val) := ⟨mul_pos hr (mul_pos hs L.property)⟩
    have hRatio : L.val / T L.val = (c/2)⁻¹ := by
      dsimp only [T]
      rw [div_mul_eq_div_div_swap, div_self L.property.ne', one_div]
    simpa only [row, C, hRatio] using routeB_nativeCornerProbe_pairedJetWord_enorm_le_mass
      c L.val (T L.val) k w hk hk₁ hk₂ a (β t) (dirs t) W κ ρ r hκ hρ hr hM
  have hFixedBound (L : Ioi (0 : ℝ)) (hM : Real.pi / T L.val ≤ r)
      (k : ℤ × ℤ) (hk : k ∈ irModes c L.val) (hk₁ : k.1 = -1 ∨ k.1 = 0)
      (hk₂ : k.2 = -1 ∨ k.2 = 0) (t : I) :
      ‖row k L t (V t)‖ₑ ≤ C * E t := by
    let : Fact (0 < r*T L.val) := ⟨mul_pos hr (mul_pos hs L.property)⟩
    refine (hBound L hM k hk hk₁ hk₂ t (V t)).trans (mul_le_mul' le_rfl ?_)
    unfold nativeJetMass E
    apply mul_le_mul' le_rfl
    let : Nonempty (Fin (f t) ⊕ Fin 1) := ⟨.inr 0⟩
    exact lintegral_mono fun x => referencePlanar_torusSteinerWeight_le_planar _ κ hκ (r • x)
  have hE : (∑' t, C * E t) < ⊤ := by
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hPlane
  have hPoint (t : I) : Tendsto (fun L => row n L t (V t) - row m L t (V t)) l (𝓝 0) :=
    cornerWord_difference_tendsto D w a n m hn₁ hn₂ hm₁ hm₂ hIndex hCorner (β t) (dirs t) (V t)
  have hFixed : Tendsto (fun L => ∑' t, (row n L t (V t) - row m L t (V t))) l (𝓝 0) := by
    have h2 : (∑' t, (2 : ℝ≥0∞) * (C * E t)) < ⊤ := by
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_lt_top (by norm_num) hE
    simpa only [tsum_zero] using (tendsto_tsum_of_dominated_convergence
      (bound := fun t => ((2 : ℝ≥0∞) * (C * E t)).toReal)
      (ENNReal.summable_toReal h2.ne) hPoint (by
        filter_upwards [hCorner, hMesh] with L hL hM t
        rw [← toReal_enorm]
        apply ENNReal.toReal_mono (ne_top_of_le_ne_top h2.ne (ENNReal.le_tsum t))
        exact enorm_sub_le.trans ((add_le_add
          (hFixedBound L hM n hL.1 hn₁ hn₂ t) (hFixedBound L hM m hL.2 hm₁ hm₂ t)).trans_eq
            (two_mul _).symm)))
  have hMove : Tendsto (fun L => ∑' t, (row n L t ((U L.val - V) t) -
      row m L t ((U L.val - V) t))) l (𝓝 0) := by
    rw [tendsto_zero_iff_enorm_tendsto_zero]
    have hSmall : Tendsto (fun L => (C+C) * nativeJetFamilyMassAt f (T L.val)
        κ ρ r r dirs (U L.val - V)) l (𝓝 0) := by
      have hC : C + C ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
      simpa only [mul_zero, Function.comp_apply] using ENNReal.Tendsto.const_mul
        (a := C+C) (hCmp.comp hIndex) (Or.inr hC)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSmall
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hIndex.eventually hRead, hMesh] with L hL hM
    obtain ⟨hN, hM', hFin, _⟩ := hL L.property
    letI : ∀ t, IsFiniteMeasure (U L.val t).variation := hFin
    letI : ∀ t, IsFiniteMeasure ((U L.val - V) t).variation := fun t =>
      isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
    have hTR : 0 < r*T L.val := mul_pos hr (mul_pos hs L.property)
    let : Fact (0 < r*T L.val) := ⟨hTR⟩
    simp only [nativeJetFamilyMassAt, dif_pos hTR, nativeJetFamilyMass, ← ENNReal.tsum_mul_left]
    refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun t => ?_)
    exact enorm_sub_le.trans ((add_le_add
      (hBound L hM n hN hn₁ hn₂ t ((U L.val - V) t))
      (hBound L hM m hM' hm₁ hm₂ t ((U L.val - V) t))).trans_eq (add_mul _ _ _).symm)
  have hRange : range (Subtype.val : Ioi (0 : ℝ) → ℝ) ∈ (atTop : Filter ℝ) := by
    rw [Subtype.range_val]
    exact (eventually_ge_atTop (1 : ℝ)).mono fun x hx => Set.mem_Ioi.mpr (zero_lt_one.trans_le hx)
  apply (tendsto_comap'_iff hRange).mp
  rw [← zero_add (0 : ℂ)]
  refine (hMove.add hFixed).congr' ?_
  filter_upwards [hIndex.eventually hRead, hMesh] with L hL hM
  obtain ⟨hN, hM', hFin, hSum⟩ := hL L.property
  let : Fact (0 < T L.val) := ⟨mul_pos hs L.property⟩
  letI : ∀ t, IsFiniteMeasure (U L.val t).variation := hFin
  have hActual := (hSum n (by simp)).sub (hSum m (by simp))
  have hSummable (k : ℤ × ℤ) (hk : k ∈ irModes c L.val)
      (hk₁ : k.1 = -1 ∨ k.1 = 0) (hk₂ : k.2 = -1 ∨ k.2 = 0) :
      Summable (fun t => row k L t (V t)) :=
    Summable.of_enorm ((ENNReal.tsum_le_tsum
      (hFixedBound L hM k hk hk₁ hk₂)).trans_lt hE).ne
  have hFixSum := (hSummable n hN hn₁ hn₂).sub (hSummable m hM' hm₁ hm₂)
  have hSub (t : I) : row n L t ((U L.val - V) t) - row m L t ((U L.val - V) t) =
      (row n L t (U L.val t) - row m L t (U L.val t)) -
        (row n L t (V t) - row m L t (V t)) := by
    simp only [row, Pi.sub_apply, cornerWord_sub, map_sub]
    abel
  simp_rw [hSub]
  have hActual' : HasSum (fun t => row n L t (U L.val t) - row m L t (U L.val t))
      (nativeSourceProbe c L.val n w w (S L.val) - nativeSourceProbe c L.val m w w (S L.val)) := hActual
  rw [hActual'.summable.tsum_sub hFixSum, sub_add_cancel]
  exact hActual'.tsum_eq

end TiltedIsing.Impl.Reference.Packet7R1
