-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardPlacedWindingWeights
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPlacedWindingReserve
public import TiltedIsing.Impl.Reference.PositionShellSubsets
import TiltedIsing.Impl.Reference.PlaneSubsetWords
import all TiltedIsing.Impl.Reference.ContinuumShellMass
import TiltedIsing.Impl.Reference.PositionPlanePlacementMass
import TiltedIsing.Impl.RG.ReferencePlanarNoncentralTreeMass
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellTreeIntegral
import Mathlib.Tactic

/-! # Integrated signed winding on the central translation domain -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1
open TiltedIsing.Impl.RG.Weak51.WardMerger

/-- The central signed density difference of an actual retained subset
preserves the differentiated line integrals and charges the enlarged
incoming endpoint mass once per vertex. -/
theorem selectedWindowCentralPlacedHistory_windingMass_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ηmax : ℝ) (hηmax : 0 < ηmax) :
    ∃ C a c κ₀ : ℝ, 0 < C ∧ 0 < a ∧ a ≤ ηmax ∧ 0 < c ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (zIn : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        let σ := packet7InitialRadius D/2
        ‖zIn‖ < 1/4 → ∀ (L κ : ℝ), 1 ≤ R*L → 0 ≤ κ → κ ≤ κ₀ →
        ∀ [Fact (0 < σ*L)] [Fact (0 < R*(σ*L))]
        {r m degree : ℕ} {f src : Fin (r+1) → ℕ}
        {β : ∀ i, Fin (f i) → Bool × Bool} (K : NativePositionRetainedSubset f β)
        (H : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex)
        (root : Fin (r+1)) (χ ψ : Fin K.pairs → Bool)
        (dirs : ∀ i, Fin (f i) → List (Fin 2)), (∀ i l, (dirs i l).length ≤ 2) →
        (∀ i, Nonempty (Fin (f i) ⊕ Fin (src i))) →
        ∀ (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin K.degree ⊕ Fin m)
          (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
          [∀ i, IsFiniteMeasure (U i).variation] (factor : ℂ),
        let n := H.1.val.toList.length
        K.pairs - n ≤ degree →
        let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
        let X := Fin n → ℝ × ℝ
        let place (p : Y × X) := nativePositionHistoryPlacement K.occurrences K.pick H root p.1 p.2
        let pos (p : Y × X) (l : Σ i, Fin (f i)) := place p l.1 (.inl l.2)
        let u (p : Y × X) (h : Fin K.pairs) := pos p (K.pick (.inl h))
        let v (p : Y × X) (h : Fin K.pairs) := pos p (K.pick (.inr (.inl h)))
        let d (h : Fin K.pairs) := dirs (K.pick (.inl h)).1 (K.pick (.inl h)).2
        let e (h : Fin K.pairs) := dirs (K.pick (.inr (.inl h))).1 (K.pick (.inr (.inl h))).2
        let out (p : Y × X) : (Fin K.degree ⊕ Fin m) → ℝ × ℝ :=
          Sum.elim (fun h => pos p (K.pick (.inr (.inr h))))
            (fun l => place p (keepSource l).1 (.inr (keepSource l).2))
        let keep (p : Y × X) := referenceUV_wrapReanchor (σ*L) anchor (out p)
        let central := Set.univ.pi fun _ : Fin n => Metric.closedBall (0 : ℝ × ℝ) (σ*L/2)
        let μ := Measure.pi fun _ : Fin n => (volume : Measure (ℝ × ℝ))
        let tor (p : Y × X) := factor * nativePositionHistoryDensity K.occurrences
          (torusCovarianceAtRatio D zIn j L χ ψ (u p) (v p) d e) H.1.val H.2.val
        let pla (p : Y × X) := factor * nativePositionHistoryDensity K.occurrences
          (nativeSquarePlanarPlacementCovarianceAtRatio D zIn j χ ψ (u p) (v p) d e) H.1.val H.2.val
        let ks (h : Fin n) := (d (jetKernelOneStepHistoryBlackEmbedding H.2.val h)).length +
          (e (jetKernelOneStepHistoryWhiteEmbedding H.2.val h)).length
        let kr := (∑ h, (d (contractionResidualBlack H.2.val h)).length) +
          (∑ h, (e (contractionResidualWhite H.2.val h)).length)
        let Win (i : Fin (r+1)) := ∫⁻ y, referencePlanar_steinerWeight (κ+a/2) (R • y) ∂(U i).variation
        ENNReal.ofReal ((4/5 : ℝ)^degree) *
          (∫⁻ p, ‖tor p-pla p‖ₑ * referenceUV_torusSteinerWeight (R*(σ*L)) κ (R • keep p)
            ∂(referenceUV_coefficientProduct U).variation.prod (μ.restrict central)) ≤
          (∏ i, Win i) * (‖factor‖ₑ * ENNReal.ofReal
            (((n : ℝ)+C)*Real.exp (-c*Real.sqrt (R*L)) *
              (((384/Real.pi^2)*R)^(K.pairs-n) * (2*R)^kr)) *
            ∏ h, ENNReal.ofReal (C*R^(1+ks h)/R^2)) := by
  classical
  obtain ⟨B, δ, a, c, C, hB, hδ, ha, haδ, haCap, hc, hC, hWind⟩ :=
    selectedWindowPlacedHistory_winding_le_with_lineReserve P ηmax hηmax
  obtain ⟨J, hJ, hMass⟩ := weightedShellMass_of_decay hδ
  let C' := max C (B*J)
  refine ⟨C', a, c, δ/8, hC.trans_le (le_max_left _ _), ha, haCap, hc, by positivity, ?_⟩
  intro i zIn j D R σ hz L κ hrL hκ hκ₀ _ _ r m degree f src β K H root χ ψ dirs hDirs hSlots keepSource
    anchor U _ factor n hDegree Y X place pos u v d e out keep central μ tor pla ks kr Win
  letI : Nonempty (Fin K.degree ⊕ Fin m) := ⟨anchor⟩
  letI : IsFiniteMeasure (referenceUV_coefficientProduct U).variation :=
    referenceUV_coefficientProduct_finite U
  let UWeight (i : Fin (r+1)) (y : (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) :=
    referencePlanar_steinerWeight (κ+a/2) (R • y)
  let edge (l : Fin n) (x : ℝ × ℝ) :=
    ENNReal.ofReal (referenceUV_steinerEdgeWeight (κ+a/2) (R • x) 0) *
      ENNReal.ofReal (B*R^(1+ks l)*Real.exp (-δ*Real.sqrt (R*‖x‖)))
  let E := ‖factor‖ₑ * ENNReal.ofReal
    (((n : ℝ)+C)*Real.exp (-c*Real.sqrt (R*L)) *
      (((384/Real.pi^2)*R)^(K.pairs-n) * (2*R)^kr))
  let w (p : Y × X) := referenceUV_torusSteinerWeight (R*(σ*L)) κ (R • keep p)
  let Q := ENNReal.ofReal ((4/5 : ℝ)^degree)
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hβ : 0 ≤ κ+a/2 := by positivity
  have hκδ : κ+a/2 ≤ δ/4 := by linarith
  have hEdge (l : Fin n) : Measurable (edge l) := by
    dsimp only [edge, referenceUV_steinerEdgeWeight, dist_zero_right]
    fun_prop
  have hUW (i : Fin (r+1)) : Measurable (UWeight i) := by
    letI := hSlots i
    exact (referencePlanar_steinerWeight_measurable _).comp
      (Measurable.of_eval fun l => (measurable_pi_apply l).const_smul R)
  have hCentral : MeasurableSet central := MeasurableSet.univ_pi fun _ => measurableSet_closedBall
  have hb : K.occurrences.blackVertex = fun i => (K.pick (.inl i)).1 := rfl
  have hw : K.occurrences.whiteVertex = fun i => (K.pick (.inr (.inl i))).1 := rfl
  have hPoint (p : Y × X) (hp : p.2 ∈ central) :
      Q*(‖tor p-pla p‖ₑ*w p) ≤ ((∏ i, UWeight i (p.1 i))*E) * ∏ l, edge l (p.2 l) := by
    let z (k : Fin (K.pairs+K.pairs+K.degree)) := pos p (K.pick ((slotEnum K.pairs K.degree).symm k))
    obtain ⟨v₀, hShift⟩ : ∃ v₀ : Fin (r+1) → ℝ × ℝ, ∀ i l, place p i l = p.1 i l+v₀ i := by
      dsimp only [place, nativePositionHistoryPlacement]
      exact ⟨_, fun _ _ => rfl⟩
    have hWord (i : Fin (r+1)) (k : Fin (K.occurrences.words i).length) :
        ∃ l : Fin (f i) ⊕ Fin (src i), z ((K.occurrences.words i).get k) = p.1 i l+v₀ i := by
      have hm : (K.occurrences.words i).get k ∈ K.occurrences.words i := List.get_mem _ _
      generalize (K.occurrences.words i).get k = b at hm ⊢
      rw [K.occurrences_words i, List.mem_ofFn'] at hm
      obtain ⟨l, hl⟩ := hm
      refine ⟨.inl l, ?_⟩
      rw [← hl]
      change pos p (K.pick ((slotEnum K.pairs K.degree).symm
        (slotEnum K.pairs K.degree (K.pick.symm ⟨i,l⟩)))) = _
      rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
      exact hShift i (.inl l)
    choose slots hWord using hWord
    let lenI := ∑ i, Real.sqrt (R * Metric.diam (Set.range (fun k => z ((K.occurrences.words i).get k))))
    let len := lenI + ∑ l, Real.sqrt (R*‖p.2 l‖)
    have hW : w p * ENNReal.ofReal (Real.exp (a*len)) ≤
        (∏ i, UWeight i (p.1 i)) *
          ∏ l, ENNReal.ofReal (referenceUV_steinerEdgeWeight (κ+a/2) (R • p.2 l) 0) :=
      wardPlaced_winding_weight_le K.occurrences K.pick hb hw H root keepSource anchor (σ*L) R κ a
        hR hκ ha.le hSlots p.1 p.2 z slots v₀ hWord
    have hDis := (nativePositionPlanarPlacement_geometry K.occurrences K.pick hb hw H root
      keepSource anchor R κ hR hκ hSlots p.1 p.2).1
    let Bk := jetKernelOneStepHistoryBlackEmbedding H.2.val
    let Wk := jetKernelOneStepHistoryWhiteEmbedding H.2.val
    have hdif (l : Fin n) : v p (Wk l) - u p (Bk l) = p.2 l := hDis l
    have hdist (l : Fin n) : dist (u p (Bk l)) (v p (Wk l)) = ‖p.2 l‖ := by
      rw [dist_comm, dist_eq_norm, hdif]
    have hnorm (l : Fin n) : ‖p.2 l‖ ≤ σ*L/2 :=
      (dist_zero_right (p.2 l)) ▸ hp l (Set.mem_univ l)
    have h := hWind i zIn j hz L hrL K.occurrences H z χ ψ d e hDegree
    have heB (l : Fin K.pairs) :
        z (Fin.castAdd K.degree (Fin.castAdd K.pairs l)) = u p l := by
      rw [← slotEnum_inl]
      simp only [z, Equiv.symm_apply_apply, u]
    have heW (l : Fin K.pairs) :
        z (Fin.castAdd K.degree (Fin.natAdd K.pairs l)) = v p l := by
      rw [← slotEnum_inr_inl]
      simp only [z, Equiv.symm_apply_apply, v]
    simp only [heB, heW] at h
    have hRaw := h (fun _ => hDirs _ _) (fun _ => hDirs _ _)
      (fun l => by simpa only [← hdif l] using hnorm l)
    simp only [show jetKernelOneStepHistoryBlackEmbedding H.2.val = Bk from rfl,
      show jetKernelOneStepHistoryWhiteEmbedding H.2.val = Wk from rfl, hdif, hdist] at hRaw
    let T₀ := nativePositionHistoryDensity K.occurrences
      (torusCovarianceAtRatio D zIn j L χ ψ (u p) (v p) d e) H.1.val H.2.val
    let P₀ := nativePositionHistoryDensity K.occurrences
      (nativeSquarePlanarPlacementCovarianceAtRatio D zIn j χ ψ (u p) (v p) d e) H.1.val H.2.val
    let R₀ := ((384/Real.pi^2)*R)^(K.pairs-n) * (2*R)^kr
    let D₀ := ((n : ℝ)+C)*Real.exp (-c*Real.sqrt (R*L))*R₀
    let K₀ (l : Fin n) := B*R^(1+ks l)*Real.exp (-δ*Real.sqrt (R*‖p.2 l‖))
    have hAbs : Q * ‖T₀-P₀‖ₑ ≤ ENNReal.ofReal (Real.exp (a*len)) *
        ENNReal.ofReal D₀ * ∏ l, ENNReal.ofReal (K₀ l) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (4/5 : ℝ)^degree)]
      refine (ENNReal.ofReal_le_ofReal hRaw).trans_eq ?_
      have hK₀ (l : Fin n) : 0 ≤ K₀ l := by dsimp only [K₀]; positivity
      have hD₀ : 0 ≤ D₀ := by dsimp only [D₀,R₀]; positivity
      rw [← ENNReal.ofReal_prod_of_nonneg (fun l _ => hK₀ l),
        ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) hD₀)]
      congr 1
      change (((n : ℝ)+C)*Real.exp (a*len-c*Real.sqrt (R*L))) *
        (R₀ * ∏ l, K₀ l) = _
      rw [show a*len-c*Real.sqrt (R*L) = a*len + -c*Real.sqrt (R*L) by ring, Real.exp_add]
      dsimp only [D₀]
      ring
    calc
      _ ≤ (w p * ENNReal.ofReal (Real.exp (a*len))) *
          (E * ∏ l, ENNReal.ofReal (B*R^(1+ks l)*Real.exp (-δ*Real.sqrt (R*‖p.2 l‖)))) := by
        change Q * (‖factor*T₀-factor*P₀‖ₑ*w p) ≤ _
        rw [← mul_sub, enorm_mul]
        change _ ≤ (w p * ENNReal.ofReal (Real.exp (a*len))) *
          ((‖factor‖ₑ*ENNReal.ofReal D₀) * ∏ l, ENNReal.ofReal (K₀ l))
        convert mul_le_mul' (mul_le_mul' hAbs (le_refl ‖factor‖ₑ)) (le_refl (w p)) using 1 <;> ac_rfl
      _ ≤ _ := by
        refine (mul_le_mul' hW le_rfl).trans_eq ?_
        simp only [edge, Finset.prod_mul_distrib]
        ac_rfl
  have hE (l : Fin n) : (∫⁻ x, edge l x) ≤ ENNReal.ofReal (C'*R^(1+ks l)/R^2) := by
    have h := hMass hR (show 0 ≤ B*R^(1+ks l) by positivity) hβ hκδ hR.le le_rfl _ (fun _ => le_rfl)
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show B*R^(1+ks l)*J = (B*J)*R^(1+ks l) by ring]
    gcongr
    exact le_max_right _ _
  have hCombined : Measurable (fun p : Y × X => ((∏ i, UWeight i (p.1 i))*E) * ∏ l, edge l (p.2 l)) :=
    ((Finset.measurable_prod _ fun i _ => (hUW i).comp ((measurable_pi_apply i).comp measurable_fst)).mul
      measurable_const).mul (Finset.measurable_prod _ fun l _ =>
        (hEdge l).comp ((measurable_pi_apply l).comp measurable_snd))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    _ ≤ ∫⁻ p : Y × X, ((∏ i, UWeight i (p.1 i))*E) * ∏ l, edge l (p.2 l)
        ∂(referenceUV_coefficientProduct U).variation.prod (μ.restrict central) := by
      have hm := Measure.prod_restrict (μ := (referenceUV_coefficientProduct U).variation)
        (ν := μ) Set.univ central
      rw [Measure.restrict_univ] at hm
      rw [hm]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (referenceUV_coefficientProduct U).variation.prod μ)
        (MeasurableSet.univ.prod hCentral)] with p hp
      exact hPoint p hp.2
    _ ≤ ∫⁻ p : Y × X, ((∏ i, UWeight i (p.1 i))*E) * ∏ l, edge l (p.2 l)
        ∂(Measure.pi (fun i => (U i).variation)).prod μ :=
      lintegral_mono' (Measure.prod_mono (referenceUV_coefficientProduct_variation_le U)
        Measure.restrict_le_self) le_rfl
    _ = (∏ i, Win i) * (E * ∏ l, ∫⁻ x, edge l x) := by
      rw [lintegral_prod _ hCombined.aemeasurable]
      have hMeasE : Measurable (fun x : X => ∏ l, edge l (x l)) :=
        Finset.measurable_prod _ fun l _ => (hEdge l).comp (measurable_pi_apply l)
      have hMeasU : Measurable (fun y : Y => ∏ i, UWeight i (y i)) :=
        Finset.measurable_prod _ fun i _ => (hUW i).comp (measurable_pi_apply i)
      have hInner (y : Y) : (∫⁻ x : X, ((∏ i, UWeight i (y i))*E) * ∏ l, edge l (x l) ∂μ) =
          (∏ i, UWeight i (y i)) * (E * ∏ l, ∫⁻ x, edge l x) := by
        have hPi : (∫⁻ x : X, ∏ l, edge l (x l) ∂μ) = ∏ l, ∫⁻ x, edge l x :=
          referencePlanar_lintegral_pi_prod _ _ hEdge
        exact (lintegral_const_mul _ hMeasE).trans (by rw [hPi, mul_assoc])
      simp_rw [hInner]
      have hPi : (∫⁻ y : Y, ∏ i, UWeight i (y i) ∂Measure.pi (fun i => (U i).variation)) =
          ∏ i, Win i := lintegral_pi_mul _ _ hUW
      exact (lintegral_mul_const _ hMeasU).trans (by rw [hPi])
    _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul'
      (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by dsimp only [C']; gcongr; exact le_max_left _ _)))
      (Finset.prod_le_prod fun l _ => hE l))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
