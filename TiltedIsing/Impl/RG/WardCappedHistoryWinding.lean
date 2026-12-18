-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import Mathlib.Tactic
import TiltedIsing.Impl.RG.WardAbsoluteSubsetMass
import TiltedIsing.Impl.RG.WardNoncentralPlacedHistory
import TiltedIsing.Impl.RG.WardPlacedHistoryWindSplit
import TiltedIsing.Impl.RG.WardPlacedHistoryWinding
import TiltedIsing.Impl.RG.WardPlacedWindingWeights
import TiltedIsing.Impl.RG.WardPlanarDensityMass
import TiltedIsing.Impl.RG.WardWindingOrderSum
import TiltedIsing.Impl.RG.ReferencePlanarNoncentralTreeMass
import TiltedIsing.Impl.RG.TorusFirstStepImageLineLiftEquiv
import TiltedIsing.Impl.Reference.PlaneSubsetWords
import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit
import TiltedIsing.Impl.Reference.PositionPlaneLineMass
import TiltedIsing.Impl.Reference.PositionPlanePlacementMass
import TiltedIsing.Impl.Reference.PositionShellSubsets
import TiltedIsing.Impl.Reference.PositionTorusSubsetEngineering
import all TiltedIsing.Impl.RG.WardCentralPlacedHistory
import all TiltedIsing.Impl.RG.WardGeometricTupleWinding
import all TiltedIsing.Impl.RG.WardOrdinaryWindingSeries
import all TiltedIsing.Impl.RG.WardPlacedWindingReserve
import all TiltedIsing.Impl.RG.WardSignedHistoryWindingMass
import all TiltedIsing.Impl.RG.WardSignedSubsetWindingMass
import all TiltedIsing.Impl.RG.WardSignedTupleWindingMass
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellTreeIntegral
import all TiltedIsing.Impl.Reference.ContinuumShellMass
import all TiltedIsing.Impl.Reference.PositionPlacedHistoryVariation
import all TiltedIsing.Impl.Reference.PositionPlaneConnectedSeries
import all TiltedIsing.Impl.Reference.PositionPlaneSubsetMass
import all TiltedIsing.Impl.Reference.PositionTorusConnectedBudget
import all TiltedIsing.Impl.Reference.PositionTorusTupleMass

/-! # Native winding with a prescribed spatial reserve ceiling -/

public section

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open MeasureTheory
open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters
open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3 Packet7R1 GMT20Parameters
open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Grassmann
open scoped BigOperators ENNReal

/-- The spatial exponent charged by the signed winding density can be
made smaller than a quarter of the line decay. On configurations exceeding the
winding length, the ordinary absolute density pays for the weakening. -/
private theorem selectedWardPlacedHistory_winding_le_with_lineReserve_of_reserve_cap
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ηmax : ℝ) (hηmax : 0 < ηmax) :
    ∃ B d a c C : ℝ, 0 < B ∧ 0 < d ∧ 0 < a ∧ a ≤ d/4 ∧ a ≤ ηmax ∧ 0 < c ∧ 0 < C ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        let σ := packet7InitialRadius D/2
        ‖nativeStepRatio D g j‖ ≤ 1/2 → ∀ (L : ℝ), 1 ≤ R*L →
        ∀ {r q n degree : ℕ} (F : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
          (H : JetKernelOneStepWickHistories F.blackVertex F.whiteVertex)
          (z : Fin (q+q+n) → ℝ × ℝ) (χ ψ : Fin q → Bool) (p e : Fin q → List (Fin 2)),
          let S := H.1.val
          let h := H.2.val
          let u l := z (Fin.castAdd n (Fin.castAdd q l))
          let v k := z (Fin.castAdd n (Fin.natAdd q k))
          let T := nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ u v p e
          let P₀ := nativeSquarePlanarPlacementCovariance D g j χ ψ u v p e
          let tk l := jetKernelOneStepHistoryBlackEmbedding h l
          let pk l := jetKernelOneStepHistoryWhiteEmbedding h l
          let x l := v (pk l) - u (tk l)
          let k := (∑ l, (p (contractionResidualBlack h l)).length) +
            ∑ l, (e (contractionResidualWhite h l)).length
          let len := (∑ w, Real.sqrt (R * Metric.diam (Set.range (fun k => z ((F.words w).get k))))) +
            ∑ l : Fin S.toList.length, Real.sqrt (R * dist (u (tk l)) (v (pk l)))
          let A l := B * R^(1+((p (tk l)).length + (e (pk l)).length)) *
            Real.exp (-d*Real.sqrt (R*‖x l‖))
          q - S.toList.length ≤ degree →
          (∀ l k, (p l).length + (e k).length ≤ 4) →
          (∀ l : Fin S.toList.length, ‖x l‖ ≤ σ*L/2) →
          (4/5 : ℝ)^degree *
            ‖nativePositionHistoryDensity F T S h - nativePositionHistoryDensity F P₀ S h‖ ≤
            (((S.toList.length : ℝ) + C) * Real.exp (a*len - c*Real.sqrt (R*L))) *
              ((((384/Real.pi^2)*R)^(q-S.toList.length) * (2*R)^k) * ∏ l, A l) := by
  obtain ⟨B₀, d₀, a₀, C₀, hB₀, hd₀, ha₀, hC₀, hHistory⟩ := selectedWardPlacedHistory_winding_le P
  obtain ⟨B₁, d₁, hB₁, hd₁, hLine⟩ := selectedWardPlacedLine_windingEnvelope P
  let B := max B₀ B₁
  let d := min d₀ d₁
  let t := min (min 1 (d/(4*a₀))) (ηmax/a₀)
  let a := t*a₀
  let σ₀ := s.val / (4*(1+b*s.val))
  let c₀ := min d₀ (a₀*Real.sqrt (σ₀/4))
  let c := t*c₀
  let C := max 2 C₀
  have hB : 0 < B := hB₀.trans_le (le_max_left _ _)
  have hd : 0 < d := lt_min hd₀ hd₁
  have ht : 0 < t := lt_min (lt_min zero_lt_one (by positivity)) (by positivity)
  have ht₁ : t ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hσ₀ : 0 < σ₀ := by dsimp only [σ₀]; positivity [s.property, P.hb]
  have hc₀ : 0 < c₀ := lt_min hd₀ (by positivity)
  have ha : 0 < a := mul_pos ht ha₀
  have ha' : a ≤ d/4 := by
    have ht₂ : t ≤ d/(4*a₀) := (min_le_left _ _).trans (min_le_right _ _)
    have h := (le_div_iff₀ (by positivity)).mp ht₂
    dsimp only [a]
    linarith
  have hcap : a ≤ ηmax := (le_div_iff₀ ha₀).mp (min_le_right _ _)
  refine ⟨B,d,a,c,C,hB,hd,ha,ha',hcap,mul_pos ht hc₀,
    (by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _), ?_⟩
  intro i g j D R σ hz L hrL r q n degree F H z χ ψ p e S h u v T P₀ tk pk x k len A
    hDeg hDirs hCentral
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hL : 0 < L := pos_of_mul_pos_right (zero_lt_one.trans_le hrL) hR.le
  let A' (l : Fin S.toList.length) (B' d' : ℝ) :=
    B' * R^(1+((p (tk l)).length + (e (pk l)).length)) * Real.exp (-d'*Real.sqrt (R*‖x l‖))
  let M := (((384/Real.pi^2)*R)^(q-S.toList.length) * (2*R)^k) * ∏ l, A l
  have hM : 0 ≤ M := mul_nonneg (by positivity) (Finset.prod_nonneg fun l _ => by dsimp only [A]; positivity)
  have hDom (l : Fin S.toList.length) (B' d' : ℝ) (hB' : B' ≤ B) (hd' : d ≤ d') :
      A' l B' d' ≤ A l := by
    apply mul_le_mul (mul_le_mul_of_nonneg_right hB' (by positivity)) _ (Real.exp_pos _).le (by positivity)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg hd') (Real.sqrt_nonneg _)
  let y := a₀*len-c₀*Real.sqrt (R*L)
  have hy : a*len-c*Real.sqrt (R*L) = t*y := by dsimp only [a,c,y]; ring
  have hlen : 0 ≤ len := add_nonneg (Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _))
    (Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _))
  rw [hy]
  by_cases hy₀ : 0 ≤ y
  · have hline (l : Fin S.toList.length) :
        ‖T (tk l) (pk l)‖ ≤ A l ∧ ‖P₀ (tk l) (pk l)‖ ≤ A l := by
      have h := hLine i g j hz L hrL χ ψ u v p e (tk l) (pk l) (hDirs _ _)
      have hLe := hDom l B₁ d₁ (le_max_right _ _) (min_le_right _ _)
      exact ⟨((h.2 (hCentral l)).1).trans hLe, h.1.trans hLe⟩
    have hProd (Q : Matrix (Fin q) (Fin q) ℂ) (hQ : ∀ l, ‖Q (tk l) (pk l)‖ ≤ A l) :
        ‖contractionCovarianceProduct Q h‖ ≤ ∏ l, A l := by
      rw [jetKernelOneStep_history_covariance_prod, norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun l _ => hQ l)
    have hT := norm_nativePositionTorusHistoryDensity_le D g j hL hz F χ ψ u v p e S h
    have hP := enorm_nativePositionPlaneHistoryDensity_le D g j hz F χ ψ u v p e S h
    have hP' : ‖nativePositionHistoryDensity F P₀ S h‖ ≤
        ‖contractionCovarianceProduct P₀ h‖ * (((384/Real.pi^2)*R)^(q-S.toList.length) * (2*R)^k) := by
      rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
      exact hP
    have hT' : ‖nativePositionHistoryDensity F T S h‖ ≤ M :=
      (hT.trans (mul_le_mul_of_nonneg_right (hProd T (fun l => (hline l).1)) (by positivity))).trans_eq (mul_comm _ _)
    have hP'' : ‖nativePositionHistoryDensity F P₀ S h‖ ≤ M :=
      (hP'.trans (mul_le_mul_of_nonneg_right (hProd P₀ (fun l => (hline l).2)) (by positivity))).trans_eq (mul_comm _ _)
    calc
      _ ≤ (1 : ℝ)*(M+M) := mul_le_mul (pow_le_one₀ (by norm_num) (by norm_num))
        ((norm_sub_le _ _).trans (add_le_add hT' hP'')) (norm_nonneg _) zero_le_one
      _ = 2*M := by ring
      _ ≤ ((S.toList.length : ℝ)+C)*M := mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))) hM
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (mul_nonneg ht.le hy₀))) hM
  · have h := hHistory i g j hz L hrL F H z χ ψ p e hDeg hDirs hCentral
    have hCoefficient :
        (((S.toList.length : ℝ)+C₀*Real.exp (a₀*len))*Real.exp (-c₀*Real.sqrt (R*L))) ≤
          ((S.toList.length : ℝ)+C)*Real.exp (t*y) := by
      calc
        _ ≤ (((S.toList.length : ℝ)+C)*Real.exp (a₀*len))*Real.exp (-c₀*Real.sqrt (R*L)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          rw [add_mul]
          exact add_le_add
            (le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_exp (mul_nonneg ha₀.le hlen)))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
        _ = ((S.toList.length : ℝ)+C)*Real.exp y := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          dsimp only [y]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (by simpa only [one_mul] using mul_le_mul_of_nonpos_right ht₁ (le_of_not_ge hy₀))) (by positivity)
    exact h.trans (mul_le_mul hCoefficient
      (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
        (fun l _ => by dsimp only [A']; positivity)
        (fun l _ => hDom l B₀ d₀ (le_max_left _ _) (min_le_left _ _))) (by positivity))
      (by positivity) (by positivity))

/-- The central signed density difference of an actual retained subset
preserves the differentiated line integrals and charges the enlarged
incoming endpoint mass once per vertex. -/
private theorem selectedWardCentralPlacedHistory_windingMass_le_of_reserve_cap
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ηmax : ℝ) (hηmax : 0 < ηmax) :
    ∃ C a c κ₀ : ℝ, 0 < C ∧ 0 < a ∧ a ≤ ηmax ∧ 0 < c ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        let σ := packet7InitialRadius D/2
        ‖nativeStepRatio D g j‖ ≤ 1/2 → ∀ (L κ : ℝ), 1 ≤ R*L → 0 ≤ κ → κ ≤ κ₀ →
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
          (nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ (u p) (v p) d e) H.1.val H.2.val
        let pla (p : Y × X) := factor * nativePositionHistoryDensity K.occurrences
          (nativeSquarePlanarPlacementCovariance D g j χ ψ (u p) (v p) d e) H.1.val H.2.val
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
  obtain ⟨B, δ, a, c, C, hB, hδ, ha, haδ, hcap, hc, hC, hWind⟩ :=
    selectedWardPlacedHistory_winding_le_with_lineReserve_of_reserve_cap P ηmax hηmax
  obtain ⟨J, hJ, hMass⟩ := weightedShellMass_of_decay hδ
  let C' := max C (B*J)
  refine ⟨C', a, c, δ/8, hC.trans_le (le_max_left _ _), ha, hcap, hc, by positivity, ?_⟩
  intro i g j D R σ hz L κ hrL hκ hκ₀ _ _ r m degree f src β K H root χ ψ dirs hDirs hSlots keepSource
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
    have h := hWind i g j hz L hrL K.occurrences H z χ ψ d e hDegree
    have heB (l : Fin K.pairs) :
        z (Fin.castAdd K.degree (Fin.castAdd K.pairs l)) = u p l := by
      rw [← slotEnum_inl]
      simp only [z, Equiv.symm_apply_apply, u]
    have heW (l : Fin K.pairs) :
        z (Fin.castAdd K.degree (Fin.natAdd K.pairs l)) = v p l := by
      rw [← slotEnum_inr_inl]
      simp only [z, Equiv.symm_apply_apply, v]
    simp only [heB, heW] at h
    have hRaw := h (fun l k => Nat.add_le_add (hDirs _ _) (hDirs _ _))
      (fun l => by simpa only [← hdif l] using hnorm l)
    simp only [show jetKernelOneStepHistoryBlackEmbedding H.2.val = Bk from rfl,
      show jetKernelOneStepHistoryWhiteEmbedding H.2.val = Wk from rfl, hdif, hdist] at hRaw
    let T₀ := nativePositionHistoryDensity K.occurrences
      (nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ (u p) (v p) d e) H.1.val H.2.val
    let P₀ := nativePositionHistoryDensity K.occurrences
      (nativeSquarePlanarPlacementCovariance D g j χ ψ (u p) (v p) d e) H.1.val H.2.val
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

/-- The signed torus and plane history rows have a common quantitative
variation bound. The polynomial prefactor counts the tree lines that
can carry the defect and the remaining wrap and determinant costs. -/
private theorem selectedWardPlacedHistory_signedRow_windingMass_le_of_reserve_cap
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ηmax : ℝ) (hηmax : 0 < ηmax) :
    ∃ B C a c κ₀ : ℝ, 0 < B ∧ 0 < C ∧ 0 < a ∧ a ≤ ηmax ∧ 0 < c ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        let σ := packet7InitialRadius D/2
        ‖nativeStepRatio D g j‖ ≤ 1/2 → ∀ (L κ : ℝ), 1 ≤ R*L → 0 ≤ κ → κ ≤ κ₀ →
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
        let d (h : Fin K.pairs) := dirs (K.pick (.inl h)).1 (K.pick (.inl h)).2
        let e (h : Fin K.pairs) := dirs (K.pick (.inr (.inl h))).1 (K.pick (.inr (.inl h))).2
        let ks (h : Fin n) := (d (jetKernelOneStepHistoryBlackEmbedding H.2.val h)).length +
          (e (jetKernelOneStepHistoryWhiteEmbedding H.2.val h)).length
        let kr := (∑ h, (d (contractionResidualBlack H.2.val h)).length) +
          ∑ h, (e (contractionResidualWhite H.2.val h)).length
        let Win (i : Fin (r+1)) := ∫⁻ y, referencePlanar_steinerWeight (κ+a) (R • y) ∂(U i).variation
        (∀ i, Win i < ⊤) →
        let tor := nativePositionPlacedHistoryRow (nativePositionShellGeometryT D g j L)
          K.occurrences K.pick H root χ ψ dirs keepSource anchor U factor
        let pla := nativePositionPlacedHistoryRow (nativePositionShellGeometryP D g j)
          K.occurrences K.pick H root χ ψ dirs keepSource anchor U factor
        ENNReal.ofReal ((4/5 : ℝ)^degree) *
          (∫⁻ z, referenceUV_torusSteinerWeight (R*(σ*L)) κ (R • z) ∂(tor-pla).variation) ≤
          ENNReal.ofReal (((2 : ℝ)*r+C)*Real.exp (-c*Real.sqrt (R*L))) *
            ((∏ i, Win i) * ‖factor‖ₑ * ENNReal.ofReal
              (((384/Real.pi^2)*R)^(K.pairs-n) * (2*R)^kr) *
              ∏ h, ENNReal.ofReal (B*R^(1+ks h)/R^2)) := by
  classical
  obtain ⟨BC, aC, cC, kC, hBC, haC, hcapC, hcC, hkC, hCentral⟩ :=
    selectedWardCentralPlacedHistory_windingMass_le_of_reserve_cap P ηmax hηmax
  obtain ⟨BP, kP, hBP, hkP, hPlane⟩ := selectedWardPlanarPlacedHistory_densityMass_le P
  obtain ⟨BN, aN, kN, hBN, haN, hkN, hNoncentral⟩ :=
    selectedWardNoncentralPlacedHistory_weightedMass_le P
  let σ₀ := s.val / (4*(1+b*s.val))
  have hσ₀ : 0 < σ₀ := by dsimp only [σ₀]; positivity [s.property, P.hb]
  let a := aC/2
  let reserve := min a (kP/2)
  have ha : 0 < a := half_pos haC
  have hres : 0 < reserve := lt_min ha (half_pos hkP)
  let κ₀ := min (min kC (kP/2)) kN
  let B := max BC (max BP BN)
  let c := min cC (min (2*reserve*Real.sqrt (σ₀/4)) (aN*Real.sqrt (σ₀/2)))
  refine ⟨B, BC+4, a, c, κ₀, hBC.trans_le (le_max_left _ _), by positivity, ha, (half_le_self haC.le).trans hcapC,
    lt_min hcC (lt_min (by positivity) (by positivity)),
    lt_min (lt_min hkC (half_pos hkP)) hkN, ?_⟩
  intro i g j D R σ hz L κ hrL hκ hcap _ _ r m degree f src β K H root χ ψ dirs hDirs hSlots
    keepSource anchor U _ factor n hDegree d e ks kr Win hWin tor pla
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hL : 0 < L := pos_of_mul_pos_right (zero_lt_one.trans_le hrL) hR.le
  have hσ : σ₀ ≤ σ := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2.1
  have hσpos : 0 < σ := hσ₀.trans_le hσ
  let κ' := κ+reserve
  have hκ' : 0 ≤ κ' := by positivity
  have hκres : κ ≤ κ' := le_add_of_nonneg_right hres.le
  have hκ'a : κ' ≤ κ+a := add_le_add_right (min_le_left _ _) _
  have hκ'P : κ' ≤ kP := by
    have h₁ := hcap.trans ((min_le_left _ _).trans (min_le_right _ _) : κ₀ ≤ kP/2)
    have h₂ : reserve ≤ kP/2 := min_le_right _ _
    dsimp only [κ']
    linarith
  let A := K.occurrences
  let pick := K.pick
  have hb : A.blackVertex = fun h => (pick (.inl h)).1 := rfl
  have hw : A.whiteVertex = fun h => (pick (.inr (.inl h))).1 := rfl
  let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
  let X := Fin n → ℝ × ℝ
  let placed (p : Y × X) := nativePositionHistoryPlacement A pick H root p.1 p.2
  let pos (p : Y × X) (l : Σ i, Fin (f i)) := placed p l.1 (.inl l.2)
  let u (p : Y × X) (h : Fin K.pairs) := pos p (pick (.inl h))
  let v (p : Y × X) (h : Fin K.pairs) := pos p (pick (.inr (.inl h)))
  let out (p : Y × X) : (Fin K.degree ⊕ Fin m) → ℝ × ℝ :=
    Sum.elim (fun h => pos p (pick (.inr (.inr h))))
      (fun l => placed p (keepSource l).1 (.inr (keepSource l).2))
  let torDensity (p : Y × X) := factor * nativePositionHistoryDensity A
    (nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ (u p) (v p) d e) H.1.val H.2.val
  let plaDensity (p : Y × X) := factor * nativePositionHistoryDensity A
    (nativeSquarePlanarPlacementCovariance D g j χ ψ (u p) (v p) d e) H.1.val H.2.val
  let μ := referenceUV_coefficientProduct U
  letI : IsFiniteMeasure μ.variation := referenceUV_coefficientProduct_finite U
  letI : Nonempty (Fin K.degree ⊕ Fin m) := ⟨anchor⟩
  let ν := Measure.pi fun _ : Fin n => (volume : Measure (ℝ × ℝ))
  let S := Set.univ.pi fun _ : Fin n => Metric.closedBall (0 : ℝ × ℝ) (σ*L/2)
  let res := ENNReal.ofReal (((384/Real.pi^2)*R)^(K.pairs-n) * (2*R)^kr)
  let lines (M : ℝ) := ∏ h : Fin n, ENNReal.ofReal (M*R^(1+ks h)/R^2)
  let mass := (∏ i, Win i) * ‖factor‖ₑ * res * lines B
  let wind := ENNReal.ofReal (Real.exp (-c*Real.sqrt (R*L)))
  let Q := ENNReal.ofReal ((4/5 : ℝ)^degree)
  have hQ : Q ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (pow_le_one₀ (by norm_num) (by norm_num))
  have hLengths : n = r := wickSpanningTrees_toList_length H.1.val H.1.property
  have hInputs (γ : ℝ) (hγ : γ ≤ κ+a) (i : Fin (r+1)) :
      (∫⁻ y, referencePlanar_steinerWeight γ (R • y) ∂(U i).variation) ≤ Win i := by
    letI := hSlots i
    exact lintegral_mono fun _ => referencePlanar_steinerWeight_mono_parameter _ _ hγ _
  have hLines (M : ℝ) (hM : M ≤ B) : lines M ≤ lines B := by
    apply Finset.prod_le_prod
    intro h _
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hM (pow_nonneg hR.le _)) (sq_nonneg R))
  have hDecay (z v : ℝ) (hz : 0 ≤ z) (hv : 0 ≤ v) (hc : c ≤ z*Real.sqrt (σ₀*v)) :
      ENNReal.ofReal (Real.exp (-z*Real.sqrt (R*(σ*L*v)))) ≤ wind := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have h₁ : c ≤ z*Real.sqrt (σ*v) := hc.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hσ hv)) hz)
    rw [show R*(σ*L*v) = (σ*v)*(R*L) by ring, Real.sqrt_mul (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg (R*L))]
  let planeInt := ∫⁻ p, ‖plaDensity p‖ₑ * referencePlanar_steinerWeight κ' (R • out p)
    ∂μ.variation.prod ν
  have hPlaneBudget : planeInt ≤ mass := by
    have hB : BP ≤ B := (le_max_left BP BN).trans (le_max_right _ _)
    have hP : (∏ h : Fin n, ENNReal.ofReal (BP*R^(ks h)/R)) = lines BP := by
      apply Finset.prod_congr rfl
      intro h _
      change ENNReal.ofReal (BP*R^(ks h)/R) = ENNReal.ofReal (BP*R^(1+ks h)/R^2)
      congr 1
      rw [pow_add R 1 (ks h), pow_one]
      field_simp [hR.ne']
    have hPlaneMass := hPlane i g j hz κ' hκ' hκ'P A pick hb hw H root χ ψ dirs hDirs hSlots
      keepSource anchor U factor
    let wi (l : Fin (r+1)) := ∫⁻ y, referencePlanar_steinerWeight κ' (R • y) ∂(U l).variation
    change planeInt ≤ (∏ l, wi l) * (‖factor‖ₑ * (∏ h : Fin n, ENNReal.ofReal (BP*R^(ks h)/R)) * res) at hPlaneMass
    have hProd : (∏ l, wi l) ≤ ∏ l, Win l := by
      refine Finset.prod_le_prod (s := Finset.univ) (f := wi) (g := Win) ?_
      intro l _
      exact hInputs κ' hκ'a l

    have hLines' : lines BP ≤ lines B := hLines BP hB
    have hBdg := @ward_planeBudget_le planeInt (∏ l, wi l) (∏ l, Win l)
      ‖factor‖ₑ (∏ h : Fin n, ENNReal.ofReal (BP*R^(ks h)/R)) (lines BP) (lines B) res
      hPlaneMass hProd hP hLines'
    change planeInt ≤ (∏ l, Win l) * ‖factor‖ₑ * res * lines B
    exact hBdg
  obtain ⟨hOut, hTorM, hPlaM, hTorI⟩ :=
    wardPlacedHistory_torus_integrable_and_measurable P i g j L hrL hz A pick hb hw H root χ ψ dirs
      hDirs hSlots keepSource anchor U factor
  have hPlaI : Integrable plaDensity (μ.variation.prod ν) := by
    refine ⟨hPlaM.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    refine (lintegral_mono (fun p => ?_)).trans_lt (hPlaneBudget.trans_lt ?_)
    · exact le_mul_of_one_le_right' (referencePlanar_steinerWeight_one_le κ' hκ' _)
    · exact ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.prod_lt_top fun i _ => hWin i)
          enorm_lt_top) ENNReal.ofReal_lt_top) (ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top)
  let centralInt := ∫⁻ p, ‖torDensity p-plaDensity p‖ₑ *
      referenceUV_torusSteinerWeight (R*(σ*L)) κ (R • referenceUV_wrapReanchor (σ*L) anchor (out p))
    ∂μ.variation.prod (ν.restrict S)
  let outerInt := ∫⁻ z, referencePlanar_steinerWeight κ (R • z)
    ∂(pinnedHistoryPushforward μ (ν.restrict Sᶜ) plaDensity
      (fun p => referenceUV_reanchor anchor (out p))).variation
  let wrap := ENNReal.ofReal (Real.exp (-2*(κ'-κ)*Real.sqrt (R*(σ*L/4))))
  have hCentralBudget : Q*centralInt ≤ ENNReal.ofReal ((r : ℝ)+BC)*wind*mass := by
    have h := hCentral i g j hz L κ hrL hκ
      (hcap.trans ((min_le_left _ _).trans (min_le_left _ _))) K H root χ ψ dirs hDirs hSlots
      keepSource anchor U factor hDegree
    refine h.trans ?_
    change (∏ i, Win i) * (‖factor‖ₑ * ENNReal.ofReal
      ((((n : ℝ)+BC)*Real.exp (-cC*Real.sqrt (R*L))) *
        (((384/Real.pi^2)*R)^(K.pairs-n) * (2*R)^kr)) * lines BC) ≤ _
    have hExp : ENNReal.ofReal (Real.exp (-cC*Real.sqrt (R*L))) ≤ wind :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Real.sqrt_nonneg _)))
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), hLengths]
    have hRes : ENNReal.ofReal (((384/Real.pi^2)*R)^(K.pairs-r) * (2*R)^kr) = res := by
      dsimp only [res]
      rw [hLengths]
    rw [hRes]
    calc
      _ ≤ (∏ i, Win i) * (‖factor‖ₑ * (ENNReal.ofReal ((r : ℝ)+BC)*wind*res) * lines B) :=
        mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' le_rfl
          (mul_le_mul' (mul_le_mul' le_rfl hExp) le_rfl)) (hLines BC (le_max_left _ _)))
      _ = _ := by dsimp only [mass]; ac_rfl
  have hWrap : wrap ≤ wind := by
    have hC : c ≤ 2*reserve*Real.sqrt (σ₀/4) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have h := hDecay (2*reserve) (1/4) (by positivity) (by norm_num)
      (by rwa [show σ₀*(1/4) = σ₀/4 by ring])
    have hκdiff : κ'-κ = reserve := by dsimp only [κ']; ring
    simpa only [wrap, hκdiff, show σ*L*(1/4) = σ*L/4 by ring, neg_mul] using h
  have hOuterBudget : outerInt ≤ ENNReal.ofReal (r : ℝ)*wind*mass := by
    have h := (hNoncentral i g j hz L κ hrL hκ
      (hcap.trans (min_le_right _ _)) A pick hb hw H root χ ψ dirs
      hDirs hSlots keepSource anchor U factor
      (fun i => (hInputs κ (le_add_of_nonneg_right ha.le) i).trans_lt (hWin i))).2
    let tail := ENNReal.ofReal (Real.exp (-aN*Real.sqrt (R*(σ*L/2))))
    have hTail : tail ≤ wind := by
      have hC : c ≤ aN*Real.sqrt (σ₀/2) := (min_le_right _ _).trans (min_le_right _ _)
      have h := hDecay aN (1/2) haN.le (by norm_num)
        (by rwa [show σ₀*(1/2) = σ₀/2 by ring])
      simpa only [tail, show σ*L*(1/2) = σ*L/2 by ring] using h
    have hProd (k : Fin n) :
        (∏ h : Fin n, if h = k then
          ENNReal.ofReal (BN*R^(1+ks h)/R^2*Real.exp (-aN*Real.sqrt (R*(σ*L/2))))
          else ENNReal.ofReal (BN*R^(1+ks h)/R^2)) = lines BN * tail := by
      rw [show lines BN * tail = ∏ h : Fin n, (ENNReal.ofReal (BN*R^(1+ks h)/R^2) *
          (if h = k then tail else 1)) by
        rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ k)]]
      apply Finset.prod_congr rfl
      intro h _
      by_cases he : h = k
      · simpa only [ite_eq_left he, tail] using ENNReal.ofReal_mul (by positivity :
          0 ≤ BN*R^(1+ks h)/R^2)
      · simp only [ite_eq_right he, mul_one]
    have hBN' : BN ≤ B := (le_max_right BP BN).trans (le_max_right _ _)
    refine h.trans ?_
    change (∏ i, ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U i).variation) *
      (‖factor‖ₑ * res * (∑ k : Fin n, ∏ h : Fin n, if h = k then
        ENNReal.ofReal (BN*R^(1+ks h)/R^2*Real.exp (-aN*Real.sqrt (R*(σ*L/2))))
        else ENNReal.ofReal (BN*R^(1+ks h)/R^2))) ≤ _
    simp_rw [hProd]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hLengths]
    have hCast : (r : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) := (ENNReal.ofReal_natCast r).symm
    rw [hCast]
    exact (mul_le_mul' (Finset.prod_le_prod fun i _ => hInputs κ (le_add_of_nonneg_right ha.le) i)
      (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' (hLines BN hBN') hTail)))).trans_eq
        (by dsimp only [mass]; ac_rfl)
  have hSplit := wardPlacedHistory_winding_split_of_integrable D g j L R κ κ' hR hκ hκres
    A pick H root χ ψ dirs keepSource anchor U factor hOut hTorM hPlaM hTorI hPlaI
  have hPlaneCentral : (∫⁻ p, ‖plaDensity p‖ₑ * referencePlanar_steinerWeight κ' (R • out p)
      ∂μ.variation.prod (ν.restrict S)) ≤ mass :=
    (lintegral_mono' (Measure.prod_mono le_rfl Measure.restrict_le_self) le_rfl).trans hPlaneBudget
  calc
    _ ≤ Q*(centralInt + 4*wrap*(∫⁻ p, ‖plaDensity p‖ₑ *
        referencePlanar_steinerWeight κ' (R • out p) ∂μ.variation.prod (ν.restrict S)) + outerInt) :=
      mul_le_mul' le_rfl hSplit
    _ ≤ ENNReal.ofReal ((r : ℝ)+BC)*wind*mass + 4*wind*mass +
        ENNReal.ofReal (r : ℝ)*wind*mass := by
      simp only [mul_add]
      exact add_le_add (add_le_add hCentralBudget
        ((mul_le_mul' hQ (mul_le_mul' (mul_le_mul' le_rfl hWrap) hPlaneCentral)).trans_eq (one_mul _)))
        ((mul_le_mul' hQ hOuterBudget).trans_eq (one_mul _))
    _ = _ := by
      rw [← add_mul, ← add_mul, ← add_mul, ← add_mul, ← ENNReal.ofReal_ofNat (n := 4),
        ← ENNReal.ofReal_add (by positivity) (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 3
      ring

/-- The summed signed defect of one retained subset has the ordinary
engineering budget with one volume tail and a linear tree-order factor. -/
private theorem selectedWardRetainedSubset_signedWinding_engineeringMass_of_reserve_cap
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ηmax : ℝ) (hηmax : 0 < ηmax) :
    ∃ B Γ C η c κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < C ∧ 0 < η ∧ η ≤ ηmax ∧ 0 < c ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ (L : ℝ), 1 ≤ R*L →
      let T := (packet7InitialRadius D / 2) * L
      ∀ [Fact (0 < T)] [Fact (0 < R*T)] (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ}
        {β : ∀ i, Fin (f i) → Bool × Bool} (K : NativePositionRetainedSubset f β)
        (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2)),
        (∀ i l, (dirs i l).length ≤ 2) →
        ∀ (keepSource : Fin m → Σ i, Fin (src i))
          (inputScale : Fin (r+1) → ℂ) (orderFactor : ℂ) (a : ℝ), 0 ≤ a →
        ∀ (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
          [∀ i, IsFiniteMeasure (U i).variation],
        let factor := orderFactor * (r.factorial : ℂ)⁻¹ * ∏ k, inputScale k ^ (f k / 2)
        let M := ∏ i, ∫⁻ y, referencePlanar_steinerWeight (κ+η) (R • y) ∂(U i).variation
        (∀ i, (∫⁻ y, referencePlanar_steinerWeight (κ+η) (R • y) ∂(U i).variation) < ⊤) →
        (∀ i, Nonempty (Fin (f i) ⊕ Fin (src i))) →
        let tor := K.coefficient (nativePositionShellGeometryT D g j L) root dirs keepSource U
          inputScale orderFactor
        let pla := K.coefficient (nativePositionShellGeometryP D g j) root dirs keepSource U
          inputScale orderFactor
        ENNReal.ofReal ((a*Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs))) *
          (∫⁻ z, referenceUV_torusSteinerWeight (R*T) κ (R • z) ∂(tor-pla).variation) ≤
          ENNReal.ofReal ((2*(r : ℝ)+C)*Real.exp (-c*Real.sqrt (R*L))) *
          (M * (‖factor‖ₑ * ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) *
            R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r))) *
          ((Nat.card (JetKernelOneStepAssignedWickTrees (fun l => f l-(K.slots l).card)) : ℝ≥0∞) *
            ENNReal.ofReal (a^K.degree * B^r * Γ^(K.pairs-r)))) := by
  classical
  obtain ⟨B, C, η, c, κ₀, hB, hC, hη, hηcap, hc, hκ₀, hHistory⟩ :=
    selectedWardPlacedHistory_signedRow_windingMass_le_of_reserve_cap P ηmax hηmax
  let G := (5/4 : ℝ)*(384/Real.pi^2)
  let Γ := max 1 (16*G)
  refine ⟨16*B, Γ, C, η, c, κ₀, by positivity, le_max_left _ _, hC, hη, hηcap, hc, hκ₀, ?_⟩
  intro i g j D R hz L hrL T _ _ κ hκ hcap r m f src β K root dirs hDirs
    keepSource inputScale orderFactor a ha U _ factor M hWin hSlots tor pla
  let A := K.occurrences
  let Hist := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  by_cases hPairs : r ≤ K.pairs
  · let χ (h : Fin K.pairs) := (β (K.pick (.inl h)).1 (K.pick (.inl h)).2).1
    let ψ (h : Fin K.pairs) := (β (K.pick (.inr (.inl h))).1 (K.pick (.inr (.inl h))).2).1
    let d (h : Fin K.pairs) := dirs (K.pick (.inl h)).1 (K.pick (.inl h)).2
    let e (h : Fin K.pairs) := dirs (K.pick (.inr (.inl h))).1 (K.pick (.inr (.inl h))).2
    let anchor : Fin K.degree ⊕ Fin m := .inl ⟨0, K.degree_pos⟩
    let row (geom : NativePositionShellGeometry) (H : Hist) :=
      nativePositionPlacedHistoryRow geom A K.pick H root χ ψ dirs keepSource anchor U factor
    let Wout (z : (Fin K.degree ⊕ Fin m) → ℝ × ℝ) := referenceUV_torusSteinerWeight (R*T) κ (R • z)
    let F := ENNReal.ofReal ((2*(r : ℝ)+C)*Real.exp (-c*Real.sqrt (R*L)))
    let cost := ‖factor‖ₑ * ENNReal.ofReal (B/R)^r * ENNReal.ofReal ((G*R)^(K.pairs-r)) *
      ENNReal.ofReal ((2*R)^(ordinaryJetOrder d + ordinaryJetOrder e))
    let diff (H : Hist) := row (nativePositionShellGeometryT D g j L) H -
      row (nativePositionShellGeometryP D g j) H
    have hEach (H : Hist) : (∫⁻ z, Wout z ∂(diff H).variation) ≤ (F*M) * cost := by
      let n := H.1.val.toList.length
      have hN : n = r := wickSpanningTrees_toList_length H.1.val H.1.property
      have hDeg : K.pairs-n ≤ K.pairs-r := by rw [hN]
      let ks (h : Fin n) := (d (jetKernelOneStepHistoryBlackEmbedding H.2.val h)).length +
        (e (jetKernelOneStepHistoryWhiteEmbedding H.2.val h)).length
      let kr := (∑ h, (d (contractionResidualBlack H.2.val h)).length) +
        ∑ h, (e (contractionResidualWhite H.2.val h)).length
      let Q := ENNReal.ofReal ((4/5 : ℝ)^(K.pairs-r))
      let Q' := ENNReal.ofReal ((5/4 : ℝ)^(K.pairs-r))
      have hInv : Q'*Q = 1 := by
        dsimp only [Q', Q]
        rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, show (5/4:ℝ)*(4/5) = 1 by norm_num,
          one_pow, ENNReal.ofReal_one]
      have hWind := hHistory i g j hz L κ hrL hκ hcap K H root χ ψ dirs hDirs hSlots
        keepSource anchor U factor hDeg hWin
      change Q * (∫⁻ z, Wout z ∂(diff H).variation) ≤
        F * (M * ‖factor‖ₑ * ENNReal.ofReal (((384/Real.pi^2)*R)^(K.pairs-n) * (2*R)^kr) *
          ∏ h : Fin n, ENNReal.ofReal (B*R^(1+ks h)/R^2)) at hWind
      have hLine : (∏ h : Fin n, ENNReal.ofReal (B*R^(1+ks h)/R^2)) =
          ∏ h : Fin n, ENNReal.ofReal (B*R^(ks h)/R) := by
        apply Finset.prod_congr rfl
        intro h _
        congr 1
        rw [pow_add R 1 (ks h), pow_one]
        field_simp [hR.ne']
      rw [hLine] at hWind
      have hCost := planeHistory_line_cost_le H.2.val d e B R hB.le hR
      change (∏ h : Fin n, ENNReal.ofReal (B*R^(ks h)/R)) *
        ENNReal.ofReal (((384/Real.pi^2)*R)^(K.pairs-n) * (2*R)^kr) ≤ _ at hCost
      calc
        _ = Q' * (Q * (∫⁻ z, Wout z ∂(diff H).variation)) := by rw [← mul_assoc, hInv, one_mul]
        _ ≤ Q' * (F * (M * ‖factor‖ₑ *
            ((∏ h : Fin n, ENNReal.ofReal (B*R^(ks h)/R)) *
              ENNReal.ofReal (((384/Real.pi^2)*R)^(K.pairs-n) * (2*R)^kr)))) := by
          exact (mul_le_mul' le_rfl hWind).trans_eq (by ac_rfl)
        _ ≤ Q' * (F * (M * ‖factor‖ₑ * ENNReal.ofReal
            ((B/R)^n * ((384/Real.pi^2)*R)^(K.pairs-n) *
              (2*R)^(ordinaryJetOrder d + ordinaryJetOrder e)))) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hCost))
        _ = _ := by
          dsimp only [cost]
          rw [hN, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
          have hG : Q' * ENNReal.ofReal (((384/Real.pi^2)*R)^(K.pairs-r)) =
              ENNReal.ofReal ((G*R)^(K.pairs-r)) := by
            dsimp only [Q']
            rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
            congr 2
            dsimp only [G]
            ring
          calc
            _ = (Q' * ENNReal.ofReal (((384/Real.pi^2)*R)^(K.pairs-r))) *
                ((F*M) * ‖factor‖ₑ * ENNReal.ofReal ((B/R)^r) *
                  ENNReal.ofReal ((2*R)^(ordinaryJetOrder d + ordinaryJetOrder e))) := by ac_rfl
            _ = _ := by rw [hG, ENNReal.ofReal_pow (div_nonneg hB.le hR.le)]; ac_rfl
    have hCap (l : Fin (r+1)) :
        Nat.card {v : Fin K.pairs ⊕ Fin K.pairs //
          Sum.elim A.blackVertex A.whiteVertex v = l} = f l-(K.slots l).card := by
      let p := Classical.choice (centeredProjected_placement_exists K.slots)
      rw [← p.property.2]
      exact referenceUV_torusPlaced_capacity β p.val K.balanced l
    have hCard := jetKernelOneStep_wick_histories_card_le A.blackVertex A.whiteVertex
    rw [funext hCap] at hCard
    have hDiff : tor - pla = ∑ H : Hist, diff H := by
      change (∑ H : Hist, row _ H) - (∑ H : Hist, row _ H) = _
      rw [← Finset.sum_sub_distrib]
    rw [hDiff]
    refine (K.engineeringMass_le_of_historyMass hPairs dirs hDirs a B G R Γ ha hB.le
      (by dsimp only [G]; positivity) hR (le_max_right _ _) (F*M) _ factor ?_).trans_eq (by dsimp only [F]; ac_rfl)
    calc
      _ ≤ ∑ H : Hist, ∫⁻ z, Wout z ∂(diff H).variation :=
        referenceUV_weightedVariation_finsetSum_le Finset.univ diff Wout
      _ ≤ ∑ _ : Hist, (F*M) * cost := Finset.sum_le_sum fun H _ => hEach H
      _ = (F*M) * ((Fintype.card Hist : ℝ≥0∞) * cost) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        ac_rfl
      _ ≤ _ := by
        unfold Hist
        rw [← Nat.card_eq_fintype_card]
        exact mul_le_mul' le_rfl (mul_le_mul' (by exact_mod_cast hCard)
          (by simpa only [cost, mul_assoc] using (le_rfl : cost ≤ cost)))
  · letI : IsEmpty Hist := ⟨fun H => by
      have hN := wickSpanningTrees_toList_length H.1.val H.1.property
      have hLe := contractionHistory_le H.2.val
      omega⟩
    have hZero : tor - pla = 0 := by
      unfold tor pla NativePositionRetainedSubset.coefficient
      simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    simp only [hZero, VectorMeasure.variation_zero, lintegral_zero_measure, mul_zero, zero_le]

/-- Summing retained subsets of a connected tuple preserves the volume
tail and allows the same input-degree reserve as the absolute rows. -/
private theorem selectedWardConnectedTuple_signedWinding_engineeringMass_of_reserve_cap
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ηmax : ℝ) (hηmax : 0 < ηmax) :
    ∃ B Γ C η c κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < C ∧ 0 < η ∧ η ≤ ηmax ∧ 0 < c ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ (L : ℝ), 1 ≤ R*L →
      let T := (packet7InitialRadius D / 2) * L
      ∀ [Fact (0 < T)] [Fact (0 < R*T)] (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ}
        (β : ∀ i, Fin (f i) → Bool × Bool), 0 < r →
        ∀ (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2)),
        (∀ i l, (dirs i l).length ≤ 2) →
        ∀ (keepSource : Fin m → Σ i, Fin (src i))
          (inputScale : Fin (r+1) → ℂ) (orderFactor : ℂ) (a A : ℝ), 0 ≤ a → a + 4*Real.sqrt Γ ≤ A →
        ∀ (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
          [∀ i, IsFiniteMeasure (U i).variation],
        let factor := orderFactor * (r.factorial : ℂ)⁻¹ * ∏ k, inputScale k ^ (f k / 2)
        let M := ∏ i, ∫⁻ y, referencePlanar_steinerWeight (κ+η) (R • y) ∂(U i).variation
        (∀ i, (∫⁻ y, referencePlanar_steinerWeight (κ+η) (R • y) ∂(U i).variation) < ⊤) →
        (∀ i, Nonempty (Fin (f i) ⊕ Fin (src i))) →
        let diff (K : NativePositionRetainedSubset f β) :=
          K.coefficient (nativePositionShellGeometryT D g j L) root dirs keepSource U inputScale orderFactor -
            K.coefficient (nativePositionShellGeometryP D g j) root dirs keepSource U inputScale orderFactor
        (∑' K, ENNReal.ofReal ((a*Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs))) *
          (∫⁻ z, referenceUV_torusSteinerWeight (R*T) κ (R • z) ∂(diff K).variation)) ≤
          ENNReal.ofReal ((2*(r : ℝ)+C)*Real.exp (-c*Real.sqrt (R*L))) *
          (M * (‖factor‖ₑ * ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) *
            R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r))) *
            ENNReal.ofReal (((r-1).factorial : ℝ) / 4^(r+1) * (B/Γ)^r * A^(∑ k, f k))) := by
  obtain ⟨B, Γ, C, η, c, κ₀, hB, hΓ, hC, hη, hηcap, hc, hκ₀, hSubset⟩ :=
    selectedWardRetainedSubset_signedWinding_engineeringMass_of_reserve_cap P ηmax hηmax
  refine ⟨B, Γ, C, η, c, κ₀, hB, hΓ, hC, hη, hηcap, hc, hκ₀, ?_⟩
  intro i g j D R hz L hrL T _ _ κ hκ hcap r m f src β hr root dirs hDirs
    keepSource inputScale orderFactor a A ha hReserve U _ factor M hWin hSlots diff
  let F := ENNReal.ofReal ((2*(r : ℝ)+C)*Real.exp (-c*Real.sqrt (R*L)))
  let E := ‖factor‖ₑ * ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) *
    R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r))
  let cost (K : NativePositionRetainedSubset f β) :=
    ENNReal.ofReal ((a*Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs))) *
      ∫⁻ z, referenceUV_torusSteinerWeight (R*T) κ (R • z) ∂(diff K).variation
  refine (positionSubsetSum_le_of_treeBound hr B Γ a A hB.le hΓ ha hReserve cost (F*(M*E)) ?_).trans_eq
    (mul_assoc F (M*E) _)
  intro K
  have h := hSubset i g j hz L hrL κ hκ hcap K root dirs hDirs keepSource inputScale orderFactor
    a ha U hWin hSlots
  let price := ((Nat.card (JetKernelOneStepAssignedWickTrees (fun l => f l-(K.slots l).card)) : ℝ≥0∞) *
    ENNReal.ofReal (a^K.degree * B^r * Γ^(K.pairs-r)))
  change cost K ≤ F*(M*E*price) at h
  exact h.trans_eq (mul_assoc F (M*E) price).symm

/-- The area-normalized pretrim defect has a geometric price per
ordinary activity with the additional linear count of winding sites. -/
private theorem selectedWardConnectedTuple_signedWinding_geometricMass_of_reserve_cap
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ηmax : ℝ) (hηmax : 0 < ηmax) :
    ∃ θ Γ C η c κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < C ∧ 0 < η ∧ η ≤ ηmax ∧ 0 < c ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ (L : ℝ), 1 ≤ R*L →
      let T := (packet7InitialRadius D / 2) * L
      ∀ [Fact (0 < T)] [Fact (0 < R*T)] (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ}
        (β : ∀ i, Fin (f i) → Bool × Bool), 0 < r →
        ∀ (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2)),
        (∀ i l, (dirs i l).length ≤ 2) →
        ∀ (keepSource : Fin m ≃ Σ i, Fin (src i))
          (inputScale : Fin (r+1) → ℂ) (orderFactor : ℂ) (a A : ℝ), 0 ≤ a → a + 4*Real.sqrt Γ ≤ A →
        ∀ (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
          [∀ i, IsFiniteMeasure (U i).variation],
        (∀ i, (∫⁻ y, referencePlanar_steinerWeight (κ+η) (R • y) ∂(U i).variation) < ⊤) →
        (∀ i, Nonempty (Fin (f i) ⊕ Fin (src i))) →
        let W (i : Fin (r+1)) :=
          ∫⁻ y, referencePlanar_steinerWeight (κ+η) (R • y) ∂(U i).variation
        let diff (K : NativePositionRetainedSubset f β) :=
          K.coefficient (nativePositionShellGeometryT D g j L) root dirs keepSource U inputScale orderFactor -
            K.coefficient (nativePositionShellGeometryP D g j) root dirs keepSource U inputScale orderFactor
        ENNReal.ofReal (32/R^2*R^m) *
          (∑' K, ENNReal.ofReal ((a*Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs))) *
            (∫⁻ z, referenceUV_torusSteinerWeight (R*T) κ (R • z) ∂(diff K).variation)) ≤
          (32 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-c*Real.sqrt (R*L))) *
            (2*(r : ℝ≥0∞)+ENNReal.ofReal C) * ‖orderFactor‖ₑ * ENNReal.ofReal θ^r *
            ∏ i, ENNReal.ofReal (A^(f i) * (Real.sqrt R)^(f i) *
              R^(ordinaryJetOrder (dirs i) + src i) / R^2) *
              (‖inputScale i^(f i/2)‖ₑ * W i) := by
  obtain ⟨B, Γ, C, η, c, κ₀, hB, hΓ, hC, hη, hηcap, hc, hκ₀, hTuple⟩ :=
    selectedWardConnectedTuple_signedWinding_engineeringMass_of_reserve_cap P ηmax hηmax
  let θ := B/Γ
  have hθ : 0 < θ := div_pos hB (zero_lt_one.trans_le hΓ)
  refine ⟨2*θ, Γ, C, η, c, κ₀, by positivity, hΓ, hC, hη, hηcap, hc, hκ₀, ?_⟩
  intro i g j D R hz L hrL T _ _ κ hκ hcap r m f src β hr root dirs hDirs
    keepSource inputScale orderFactor a A ha hReserve U _ hWin hSlots W diff
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hA : 0 ≤ A := (by positivity : 0 ≤ a+4*Real.sqrt Γ).trans hReserve
  have hSrc : m = ∑ i, src i := by
    simpa only [Fintype.card_fin, Fintype.card_sigma] using Fintype.card_congr keepSource
  let F := ENNReal.ofReal ((2*(r : ℝ)+C)*Real.exp (-c*Real.sqrt (R*L)))
  let factor := orderFactor * (r.factorial : ℂ)⁻¹ * ∏ k, inputScale k ^ (f k / 2)
  let price := ‖factor‖ₑ * ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) *
    R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r))
  let count := ENNReal.ofReal (((r-1).factorial : ℝ) / 4^(r+1) * θ^r * A^(∑ k, f k))
  have h := hTuple i g j hz L hrL κ hκ hcap β hr root dirs hDirs keepSource inputScale orderFactor
    a A ha hReserve U hWin hSlots
  have hEngineering := positionTorusTuple_geometricWeight_le hr f (fun i => ordinaryJetOrder (dirs i)) src
    hSrc R A θ hR hA hθ.le inputScale orderFactor 1 W
  have hUnit : ENNReal.ofReal (32/R^2*R^m) =
      8*ENNReal.ofReal (4/R^2*R^m) := by
    rw [← ENNReal.ofReal_ofNat (n := 8), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have hF : F = (2*(r : ℝ≥0∞)+ENNReal.ofReal C)*ENNReal.ofReal (Real.exp (-c*Real.sqrt (R*L))) := by
    dsimp only [F]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) hC.le,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  refine (mul_le_mul' le_rfl h).trans ?_
  calc
    ENNReal.ofReal (32/R^2*R^m) * (F * ((∏ i, W i) * price * count)) =
        F * ((∏ i, W i) * (8 * 1 * (ENNReal.ofReal (4/R^2*R^m) * (price*count)))) := by
      rw [hUnit, mul_one]
      ac_rfl
    _ ≤ F * _ := mul_le_mul' le_rfl hEngineering
    _ = _ := by rw [hF, mul_one]; ac_rfl

/-- The signed positive-order pretrim defects are summable at each
active shell with a single volume tail and a uniform activity cap. -/
private theorem selectedWardOrdinaryWindingSeries_pretrimMass_le_of_reserve_cap
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ηmax : ℝ) (hηmax : 0 < ηmax) :
    ∃ θ Γ C η c κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < C ∧ 0 < η ∧ η ≤ ηmax ∧ 0 < c ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/2 →
        ∀ (L : ℝ), 1 ≤ R*L →
        let T := (packet7InitialRadius D/2)*L
        ∀ [Fact (0 < T)] [Fact (0 < R*T)] (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
        ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) (U : NativePositionWords labels)
          (a A : ℝ), 0 ≤ a → a+4*Real.sqrt Γ ≤ A →
        (∀ l k, (labels.directions 0 l k).length ≤ 2) →
        let W (l : I 0) := ∫⁻ y, referencePlanar_steinerWeight (κ+η) (R • y) ∂(U 0 l).variation
        (∀ l, W l < ⊤) →
        let e (l : I 0) := ENNReal.ofReal (A^(labels.degree 0 l) * (Real.sqrt R)^(labels.degree 0 l) *
          R^(ordinaryJetOrder (labels.directions 0 l)) / R^2) * W l
        ENNReal.ofReal θ*(∑' l, e l) ≤ 1/2 →
        (∑' n : ℕ, ∑' h : I 0, ∑' p : Fin (n+1) → I 0,
          nativePositionOrdinaryWindingTupleMass labels D g j L κ a U (nativePositionRootedTuple h p)) ≤
          (128 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-c*Real.sqrt (R*L))) *
            (2+ENNReal.ofReal C) * ENNReal.ofReal θ * (∑' l, e l)^2 := by
  classical
  obtain ⟨θ, Γ, C, η, c, κ₀, hθ, hΓ, hC, hη, hηcap, hc, hκ₀, hTuple⟩ :=
    selectedWardConnectedTuple_signedWinding_geometricMass_of_reserve_cap P ηmax hηmax
  refine ⟨θ, Γ, C, η, c, κ₀, hθ, hΓ, hC, hη, hηcap, hc, hκ₀, ?_⟩
  intro i g j D R hz L hrL T _ _ κ hκ hcap I labels U a A ha hReserve hDirs W hW e hSmall
  let mass (n : ℕ) (h : I 0) (p : Fin (n+1) → I 0) :=
    nativePositionOrdinaryWindingTupleMass labels D g j L κ a U (nativePositionRootedTuple h p)
  let F := (32 : ℝ≥0∞)*ENNReal.ofReal (Real.exp (-c*Real.sqrt (R*L)))
  have hTupleMass (n : ℕ) (h : I 0) (p : Fin (n+1) → I 0) :
      mass n h p ≤ F*(2*(n+1 : ℝ≥0∞)+ENNReal.ofReal C)*ENNReal.ofReal θ^(n+1)*e h*
        ∏ i, e (p i) := by
    let r := n+1
    let q : NativePositionShellTuple I 0 r := nativePositionRootedTuple h p
    let f (l : Fin (r+1)) := labels.degree _ (q l)
    let β (l : Fin (r+1)) := labels.colors _ (q l)
    let dirs (l : Fin (r+1)) := labels.directions _ (q l)
    let src (l : Fin (r+1)) := (nativePositionTupleSector 0 l).val
    let keep : Fin (0 : Fin 2).val ≃ Σ l, Fin (src l) :=
      Equiv.ofBijective _ (nativePositionTupleSource_bijective 0 r)
    have hInputs (l : Fin (r+1)) :
        (∫⁻ y, referencePlanar_steinerWeight (κ+η) (R • y) ∂(U _ (q l)).variation) < ⊤ :=
      Fin.cases (hW h) (fun k => hW (p k)) l
    have hDirs' (l : Fin (r+1)) (k : Fin (f l)) : (dirs l k).length ≤ 2 := by
      revert k
      exact Fin.cases (hDirs h) (fun k => hDirs (p k)) l
    have hSlots (l : Fin (r+1)) : Nonempty (Fin (f l) ⊕ Fin (src l)) :=
      ⟨.inl ⟨0, labels.positive _ (q l)⟩⟩
    haveI (l : Fin (r+1)) : IsFiniteMeasure (U _ (q l)).variation := by
      let := hSlots l
      constructor
      rw [← lintegral_one]
      exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le (κ+η)
        (by positivity) (R • x)).trans_lt (hInputs l)
    let orderFactor : ℂ := ((r+1 : ℕ) : ℂ)⁻¹
    have hFactor : ‖orderFactor‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      simp only [orderFactor, norm_inv, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le r))
    let price (l : Fin (r+1)) :=
      ENNReal.ofReal (A^(f l) * (Real.sqrt R)^(f l) *
        R^(ordinaryJetOrder (dirs l)+src l)/R^2) *
        (‖(1 : ℂ)^(f l/2)‖ₑ *
          ∫⁻ y, referencePlanar_steinerWeight (κ+η) (R • y) ∂(U _ (q l)).variation)
    have hOne (l : Fin (r+1)) : price l = e (Fin.cases h p l) := by
      refine Fin.cases ?_ (fun k => ?_) l
      · simp only [price, q, nativePositionRootedTuple, f, dirs, src,
          nativePositionTupleSector, Fin.val_zero, Nat.add_zero, one_pow, enorm_one, one_mul, e, W]
        rfl
      · simp only [price, q, nativePositionRootedTuple, f, dirs, src,
          nativePositionTupleSector, Fin.val_zero, Nat.add_zero, one_pow, enorm_one, one_mul, e, W]
        rfl
    have hBound := hTuple i g j hz L hrL κ hκ hcap β (Nat.succ_pos n) 0 dirs
      hDirs' keep (fun _ => 1) orderFactor a A ha hReserve (fun l => U _ (q l)) hInputs hSlots
    change _ ≤ F*(2*(r : ℝ≥0∞)+ENNReal.ofReal C)*‖orderFactor‖ₑ*ENNReal.ofReal θ^r*
      ∏ l, price l at hBound
    have hProd : (∏ l, price l) = e h * ∏ k, e (p k) := by
      rw [Fin.prod_univ_succ, hOne 0]
      congr 1
      apply Finset.prod_congr rfl
      intro k _
      exact hOne k.succ
    have hScale : ENNReal.ofReal (32/R^2*R^(0 : Fin 2).val) = ENNReal.ofReal (32/R^2) := by
      simp only [Fin.val_zero, pow_zero, mul_one]
    rw [hProd, hScale] at hBound
    change mass n h p ≤ F*(2*(r : ℝ≥0∞)+ENNReal.ofReal C)*‖orderFactor‖ₑ*ENNReal.ofReal θ^r*
      (e h * ∏ k, e (p k)) at hBound
    exact hBound.trans ((mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hFactor) le_rfl) le_rfl).trans_eq
      (by simp only [mul_one, r, Nat.cast_add, Nat.cast_one, mul_assoc]))
  refine (wardWinding_orderSum_le_of_tupleMass e e (ENNReal.ofReal θ) (ENNReal.ofReal C) F
    hSmall mass hTupleMass).trans_eq ?_
  dsimp only [F]
  rw [pow_two, ← mul_assoc 4, show (4 : ℝ≥0∞)*32 = 128 by norm_num]
  ac_rfl

end TiltedIsing.Impl.RG.Weak51.WardMerger
