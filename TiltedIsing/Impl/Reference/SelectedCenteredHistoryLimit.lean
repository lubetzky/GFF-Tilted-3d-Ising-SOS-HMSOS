-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredCentralHistory
public import TiltedIsing.Impl.Reference.SelectedCenteredHistoryPointwise
import all TiltedIsing.Impl.Reference.SelectedCenteredPinnedHistory
import all TiltedIsing.Impl.Reference.FreeRun
import all TiltedIsing.Impl.Reference.C3WardVacuumDilation
import TiltedIsing.Impl.Reference.SelectedCenteredCentralDecay
import TiltedIsing.Impl.RG.ReferenceUVShellMass
import TiltedIsing.Impl.RG.ReferencePlanarSteinerComparison
import TiltedIsing.Impl.RG.ReferencePlanarCentralTreeChart
import TiltedIsing.Impl.RG.ReferenceUVTorusShellHaarMass
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! # Fixed-history convergence after pinning the centered pair -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem centered_row_integral_limit {Y Z : Type*}
    [MeasurableSpace Y] [MeasurableSpace Z] (ν : Measure Z)
    (D : Y → Z → Z) (hD : ∀ y, MeasurePreserving (D y) ν ν)
    (W : Z → ℝ) (hW : Integrable W ν)
    (F : ℝ → Y × Z → ℂ) (hF : ∀ L, Measurable (F L))
    (hdom : ∀ᶠ L in atTop, ∀ y z, ‖F L (y,z)‖ ≤ W (D y z))
    (hpt : ∀ y z, ∃ v, Tendsto (fun L => F L (y,z)) atTop (𝓝 v)) :
    let J (L : ℝ) (y : Y) := ∫ z, F L (y,z) ∂ν
    (∃ B : ℝ, ∀ᶠ L in atTop, ∀ y, ‖J L y‖ ≤ B) ∧
      ∃ Jplane : Y → ℂ, ∀ y, Tendsto (fun L => J L y) atTop (𝓝 (Jplane y)) := by
  intro J
  have hi (y : Y) : Integrable (fun z => W (D y z)) ν :=
    (hD y).integrable_comp_of_integrable hW
  refine ⟨⟨∫ z, W z ∂ν, ?_⟩, ?_⟩
  · filter_upwards [hdom] with L hL y
    refine (norm_integral_le_of_norm_le (hi y) (Filter.Eventually.of_forall fun z => hL y z)).trans_eq ?_
    have hm : AEStronglyMeasurable W (ν.map (D y)) := by
      rw [(hD y).map_eq]
      exact hW.aestronglyMeasurable
    exact ((hD y).map_eq ▸ integral_map (hD y).measurable.aemeasurable hm).symm
  choose v hv using hpt
  refine ⟨fun y => ∫ z, v y z ∂ν, fun y => ?_⟩
  exact tendsto_integral_filter_of_dominated_convergence (fun z => W (D y z))
    (Filter.Eventually.of_forall fun L =>
      ((hF L).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (hdom.mono fun L hL => Filter.Eventually.of_forall fun z => hL y z) (hi y)
    (Filter.Eventually.of_forall (hv y))

private theorem occupiedResidualIntegral_bounded {n m : ℕ}
    (S : Finset (ForestPair (Fin (n+1)))) (hS : S ∈ wickSpanningTrees)
    (bv wv : Fin m → Fin (n+1)) (H : ContractionHistory m S.toList.length) (B : ℝ) (hB : 0 ≤ B) :
    let R (M : Fin m → Fin m → ℂ) := ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S bv wv (Matrix.of M) t H).det
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M, (∀ i l, ‖M i l‖ ≤ B) → ‖R M‖ ≤ C := by
  intro R
  have hR : Continuous R := by
    apply continuous_parametric_integral_of_continuous _ isCompact_Icc
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i l
    unfold wickResidualMatrix
    exact (Complex.continuous_ofReal.comp
      (((continuous_forestInterpolation (wickSpanningTrees_isTree hS).isAcyclic _ _).comp
        (continuous_forestEdgeParameters _ _ S)).comp continuous_snd)).mul
        ((continuous_apply_apply (ρ := fun (_ _ : Fin m) => ℂ)
          (contractionResidualBlack H i) (contractionResidualWhite H l)).comp continuous_fst)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin m → Fin m → ℂ) B).bddAbove_image
    hR.norm.continuousOn
  refine ⟨max 0 C, le_max_left _ _, fun M hM => (hC ⟨M, ?_, rfl⟩).trans (le_max_right _ _)⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg hB).mpr fun i => (pi_norm_le_iff_of_nonneg hB).mpr (hM i)

/-- After pinning one vertex, the actual area-normalized occupied history
has a plane limit for every fixed incoming tuple. The integrated
history is bounded uniformly in that tuple and all large periods. -/
theorem nativeCenteredOccupiedHistory_centralIntegral_limit
    {n m : ℕ} {f : Fin (n+1) → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ)
    (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ)
    (pick : Fin m ⊕ (Fin m ⊕ Fin 2) ≃ Σ i, Fin (f i))
    (χ ψ : Fin m → Bool) (β : Fin 2 → Bool × Bool)
    (H : JetKernelOneStepWickHistories (fun p => (pick (.inl p)).1)
      (fun q => (pick (.inr (.inl q))).1)) (root : Fin (n+1)) :
    let Y := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
    let s := packet7InitialRadius D/2
    let S := H.1.val
    let A := forestEdgeSetGraph (fun e : ForestPair (Fin (n+1)) => e.1.1) (fun e => e.1.2) S
    let C := (wickSpanningTrees_isTree H.1.property).connected
    let I := {i : Fin (n+1) // i ≠ root}
    let p := renormalizedAnchorParent A C root
    let k := jetKernelOneStepParentLineIndex S H.1.property root
    let b (i : I) := pick (.inl (jetKernelOneStepHistoryBlackEmbedding H.2.val (k i)))
    let a (i : I) := pick (.inr (.inl (jetKernelOneStepHistoryWhiteEmbedding H.2.val (k i))))
    let off (y : Y) (i : I) := y (b i).1 (.inl (b i).2) - y (a i).1 (.inl (a i).2)
    let fwd (i : I) : Bool := decide ((b i).1 = i.val)
    let P (z : I → ℝ × ℝ) (v : Fin (n+1)) := if hv : v ≠ root then z ⟨v, hv⟩ else 0
    let edge (y : Y) (z : I → ℝ × ℝ) (i : I) :=
      if fwd i then z i + (off y i - P z (p i)) else P z (p i) + (off y i - z i)
    let central (L : ℝ) (y : Y) := {z : I → ℝ × ℝ | ∀ i, ‖edge y z i‖ ≤ (s*L)/2}
    let J (L : ℝ) (y : Y) := ∫ z : I → ℝ × ℝ in central L y,
      ((s*L : ℝ) : ℂ)^2 * nativeCenteredOccupiedHistoryTest D g w L j x τ S H.2.val pick χ ψ β
        (fun i l => y i l + P z i) ∂Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ)))
    (∀ L, Measurable (J L)) ∧
      (∃ B : ℝ, ∀ᶠ L in atTop, ∀ y, ‖J L y‖ ≤ B) ∧
      ∃ Jplane : Y → ℂ, ∀ y, Tendsto (fun L => J L y) atTop (𝓝 (Jplane y)) := by
  classical
  intro Y s S A C I p k b a off fwd P edge central J
  let Q := packet7C3Parameters D
  let c := packet7InitialRadius D
  let amp : ℂ := (Real.sqrt (s^3 * Q.sqrtDisc) : ℂ)⁻¹
  let Z := I → ℝ × ℝ
  let ν := Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ)))
  let shift (y : Y) (z : Z) : Y := fun i l => y i l + P z i
  let F (L : ℝ) (y : Y) (z : Z) :=
    ((s*L : ℝ) : ℂ)^2 * nativeCenteredOccupiedHistoryTest D g w L j x τ S H.2.val pick χ ψ β (shift y z)
  have hP (v : Fin (n+1)) : Continuous (fun z : Z => P z v) := by
    by_cases hv : v ≠ root
    · simpa only [P, dite_eq_left hv] using (continuous_apply (⟨v, hv⟩ : I))
    · simp only [P, dite_eq_right hv]
      exact continuous_const
  have hshift : Continuous (fun p : Y × Z => shift p.1 p.2) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro l
    have h₁ : Continuous (fun y : Y => y i) := continuous_apply i
    have h₂ : Continuous (fun z : Fin (f i) ⊕ Fin 0 → ℝ × ℝ => z l) := continuous_apply l
    have hleft : Continuous (fun q : Y × Z => q.1 i l) :=
      h₂.comp (h₁.comp continuous_fst)
    change Continuous (fun q : Y × Z => q.1 i l + P q.2 i)
    exact hleft.add ((hP i).comp continuous_snd)
  have hedge (i : I) : Continuous (fun q : Y × Z => edge q.1 q.2 i) := by
    have hoff : Continuous (fun q : Y × Z => off q.1 i) := by unfold off; fun_prop
    have hz : Continuous (fun q : Y × Z => q.2 i) :=
      (show Continuous (fun z : Z => z i) from continuous_apply i).comp continuous_snd
    have hp : Continuous (fun q : Y × Z => P q.2 (p i)) := (hP (p i)).comp continuous_snd
    by_cases hi : fwd i
    · simp only [edge, ite_eq_left hi]
      exact hz.add (hoff.sub hp)
    · simp only [edge, ite_eq_right hi]
      exact hp.add (hoff.sub hz)
  let E (L : ℝ) := {q : Y × Z | ∀ i, ‖edge q.1 q.2 i‖ ≤ (s*L)/2}
  have hE (L : ℝ) : MeasurableSet (E L) := by
    rw [show E L = ⋂ i : I, {q : Y × Z | ‖edge q.1 q.2 i‖ ≤ (s*L)/2} by
      ext q
      simp [E]]
    exact MeasurableSet.iInter fun i => measurableSet_le (hedge i).norm.measurable measurable_const
  let F' (L : ℝ) := (E L).indicator (fun q : Y × Z => F L q.1 q.2)
  have hF (L : ℝ) : Measurable (F' L) :=
    ((((occupiedHistory_continuous D g w L j x τ S H.1.property H.2.val pick χ ψ β).comp
      hshift).const_mul _).measurable).indicator (hE L)
  have hEq (L : ℝ) (y : Y) : J L y = ∫ z, F' L (y,z) ∂ν := by
    have hS : MeasurableSet (central L y) := (hE L).preimage (measurable_const.prodMk measurable_id)
    change (∫ z in central L y, F L y z ∂ν) = _
    rw [← integral_indicator hS]
    rfl
  refine ⟨fun L => ?_, ?_⟩
  · rw [show J L = fun y => ∫ z, F' L (y,z) ∂ν from funext (hEq L)]
    exact ((hF L).stronglyMeasurable.integral_prod_right').measurable
  obtain ⟨B, d, hB, hd, hline⟩ := nativeCenteredRetainedProbe_contract_torus_decay D g w j hz x τ
  have hs : 0 < s := half_pos (packet7Radius_pos D)
  have hL : ∀ᶠ L : ℝ in atTop, 0 < L := eventually_gt_atTop 0
  have hn := eventually_zeroMode_mem D
  let G (t : ℝ × ℝ) := Real.exp (-d * √‖t‖)
  let U (z : Z) := ∏ i, G (z i)
  have hG (t : ℝ × ℝ) : 0 ≤ G t := Real.exp_nonneg _
  have hGi : Integrable G := by
    refine (referenceUV_planar_weight_integrable d hd).mono'
      (by unfold G; fun_prop) (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (hG z)]
    refine le_mul_of_one_le_left (hG z) ?_
    exact one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
  have hU : Integrable U ν := Integrable.fintype_prod fun _ => hGi
  have hvol : (volume : Measure (ℝ × ℝ)).IsNegInvariant := by
    constructor
    exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))).map_eq
  letI := hvol
  have hD (y : Y) : MeasurePreserving (edge y) ν ν := by
    refine referencePlanar_measurePreserving_orientedTreeCoordinates (volume : Measure (ℝ × ℝ))
      root 0 (fun i => A.dist i root) ?_ p (renormalizedAnchorParent_decreases A C root) (off y) fwd
    intro i hi
    rw [SimpleGraph.dist_self]
    exact C.pos_dist_of_ne hi
  let bv (p : Fin m) := (pick (.inl p)).1
  let wv (q : Fin m) := (pick (.inr (.inl q))).1
  let R (M : Fin m → Fin m → ℂ) :=
    ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S bv wv (Matrix.of M) t H.2.val).det
  obtain ⟨C₀, hC₀, hResBound⟩ := occupiedResidualIntegral_bounded S H.1.property bv wv H.2.val B hB.le
  let C' := ‖nativeCarry D j g‖ * (s*Q.sqrtDisc) * C₀ * B^S.toList.length
  have hC' : 0 ≤ C' := by positivity [Q.sqrtDisc_pos]
  have hdom : ∀ᶠ L : ℝ in atTop, ∀ y z, ‖F' L (y,z)‖ ≤ C' * U (edge y z) := by
    filter_upwards [hline, hL, hn] with L Hline hL hn
    intro y z
    let T := s*L
    letI periodPositive : Fact (0 < T) := ⟨mul_pos hs hL⟩
    have hU₀ : 0 ≤ U (edge y z) := Finset.prod_nonneg fun i _ => hG _
    by_cases hz₀ : (y,z) ∈ E L
    · dsimp only [F']
      rw [indicator_of_mem hz₀]
      let pos (k : Fin m ⊕ (Fin m ⊕ Fin 2)) :=
        shift y z (pick k).1 (.inl (pick k).2)
      let K : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun p q => ∑ l,
        packet7C3RetainedPositionProbe c L T amp (χ p,true) (pos (.inl p)) (phiIdx l false) *
          (nativeReceivingCovariance D g L j l * (1 + τ * nativeCenteredCovarianceDirection D g w L j x l)) *
          packet7C3RetainedPositionProbe c L T amp (ψ q,false) (pos (.inr (.inl q))) (phiIdx l true)
      have hLine (p q : Fin m) := Hline (χ p) (ψ q) (pos (.inl p)) (pos (.inr (.inl q)))
      have hEntry (p q : Fin m) : ‖K p q‖ ≤ B :=
        (hLine p q).trans (mul_le_of_le_one_right hB.le
          (Real.exp_le_one_iff.mpr (by
            exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) (Real.sqrt_nonneg _))))
      have hRes : ‖R (fun p q => K p q)‖ ≤ C₀ := hResBound _ hEntry
      let ib := jetKernelOneStepHistoryBlackEmbedding H.2.val
      let iw := jetKernelOneStepHistoryWhiteEmbedding H.2.val
      have hEdge (i : I) : pos (.inl (ib (k i))) - pos (.inr (.inl (iw (k i)))) = edge y z i := by
        have hends : ((b i).1 = i.val ∧ (a i).1 = p i) ∨
            ((b i).1 = p i ∧ (a i).1 = i.val) :=
          Sym2.eq_iff.mp (jetKernelOneStep_parent_line_endpoints S H.1.property root bv wv H.2 i)
        change (y (b i).1 (.inl (b i).2) + P z (b i).1) -
          (y (a i).1 (.inl (a i).2) + P z (a i).1) = _
        rcases hends with ⟨hb, hw⟩ | ⟨hb, hw⟩
        · simp only [edge, fwd, hb, hw, decide_true, ite_true, P, dite_eq_left i.property, off]
          abel
        · have hne : (b i).1 ≠ i.val := hb.trans_ne (renormalizedAnchorParent_adj A C root i).ne.symm
          have hFwd : fwd i = false := decide_eq_false_iff_not.mpr hne
          simp only [edge, hFwd, Bool.false_eq_true, ite_false, hb, hw, P,
            dite_eq_left i.property, off]
          abel
      have hProd : ‖contractionCovarianceProduct K H.2.val‖ ≤ B^S.toList.length * U (edge y z) := by
        rw [jetKernelOneStep_history_covariance_prod, norm_prod]
        have heq : (∏ t : Fin S.toList.length, ‖K (ib t) (iw t)‖) =
            ∏ i : I, ‖K (ib (k i)) (iw (k i))‖ := (k.prod_comp _).symm
        change (∏ t : Fin S.toList.length, ‖K (ib t) (iw t)‖) ≤ _
        rw [heq]
        have hcard : Fintype.card I = S.toList.length := by
          simpa only [Fintype.card_fin] using Fintype.card_congr k
        have hm : (∏ i : I, B * G (edge y z i)) = B^S.toList.length * U (edge y z) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard]
        rw [← hm]
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
        have he := hLine (ib (k i)) (iw (k i))
        rw [← neg_sub, hEdge i] at he
        have hcell : ‖-(edge y z i)‖ ≤ T/2 := by rw [norm_neg]; exact hz₀ i
        have hnorm : ‖referenceUV_squareCellLift T (referenceUV_toSquareTorus T (-(edge y z i)))‖ =
            ‖edge y z i‖ := by
          rw [referenceUV_squareCellLift_norm T (mul_pos hs hL),
            referencePlanar_norm_toSquareTorus T (mul_pos hs hL) hcell, norm_neg]
        rw [hnorm] at he
        exact he
      let O := nativeOutgoingProbe D g w L (j+1) (ExteriorAlgebra.ιMulti ℂ 2
        (fun i => packet7C3RetainedPositionProbe c L T amp (β i) (pos (.inr (.inr i)))))
      have hO : ‖(T : ℂ)^2 * O‖ ≤ ‖nativeCarry D j g‖ * (s*Q.sqrtDisc) := by
        rw [norm_mul, norm_pow, Complex.norm_of_nonneg (mul_pos hs hL).le]
        exact nativeOutgoingProbe_retainedPair_area_le D g w hL j hn β (pos ∘ Sum.inr ∘ Sum.inr)
      change ‖(T : ℂ)^2 * (O * (R (fun p q => K p q) * contractionCovarianceProduct K H.2.val))‖ ≤ _
      rw [← mul_assoc, norm_mul ((T : ℂ)^2 * O),
        norm_mul (R (fun p q => K p q))]
      calc
        _ ≤ (‖nativeCarry D j g‖ * (s*Q.sqrtDisc)) *
            (C₀ * (B^S.toList.length * U (edge y z))) := by
          have hO₀ : 0 ≤ ‖nativeCarry D j g‖ * (s*Q.sqrtDisc) :=
            mul_nonneg (norm_nonneg _) (mul_nonneg hs.le Q.sqrtDisc_pos.le)
          exact mul_le_mul hO (mul_le_mul hRes hProd (norm_nonneg _) hC₀)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hO₀
        _ = _ := by unfold C'; ac_rfl

    · dsimp only [F']
      rw [indicator_of_notMem hz₀, norm_zero]
      exact mul_nonneg hC' hU₀
  have hpw (y : Y) (z : Z) : ∃ v, Tendsto (fun L => F' L (y,z)) atTop (𝓝 v) := by
    have h := tendsto_nativeCenteredOccupiedHistoryTest_area D g w j
      (hz.trans_lt (by norm_num)) x τ S H.1.property H.2.val pick χ ψ β (shift y z)
    dsimp only at h
    have hcell : ∀ᶠ L : ℝ in atTop, (y,z) ∈ E L := by
      have hside : Tendsto (fun L : ℝ => s/2*L) atTop atTop :=
        tendsto_id.const_mul_atTop (half_pos hs)
      have hbound (i : I) := hside.eventually_ge_atTop ‖edge y z i‖
      filter_upwards [Filter.eventually_all.mpr hbound] with L hl
      intro i
      exact (hl i).trans_eq (by ring)
    exact ⟨_, h.congr' (hcell.mono fun L hL => (indicator_of_mem hL _).symm)⟩
  simp_rw [hEq]
  exact centered_row_integral_limit ν edge hD (fun z => C' * U z) (hU.const_mul C') F' hF hdom hpw

end TiltedIsing.Impl.Reference.Packet7R1
