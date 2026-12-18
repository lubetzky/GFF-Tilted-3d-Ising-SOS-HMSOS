-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusBareVertexIntegral
public import TiltedIsing.Impl.RG.ReferenceUVTorusRestoreLift
public import TiltedIsing.Impl.RG.ReferenceUVTorusBareIntegratedLog
public import TiltedIsing.Impl.RG.ReferenceUVTorusBarePotentialChart
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellHaarVariation
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Normed.Ring.Basic

/-! # Independent translations of the bare vertices at the C.3 partial top -/

public section

open MeasureTheory
open scoped ENNReal
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- At each bare vertex the internal Haar positions are pinned at one
specified site. Source blocks consist of that site alone. -/
@[expose] noncomputable def nativeUVC3BareVertexPinnedHaar {r q : ℕ}
    (L : ℝ) (i : Fin (r+q)) (j : ReferenceUVBareFinVertexSites r q i) :
    Measure (ReferenceUVBareFinVertexSites r q i → ℝ × ℝ) := by
  classical
  exact Measure.pi fun k =>
    if k = j then Measure.dirac (0 : ℝ × ℝ)
    else volume.restrict (Metric.closedBall 0 (L/2))

private theorem restoreVertexHaar {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (e : Fin (n+1) ≃ I) (L : ℝ) [Fact (0 < L)] (j : I) :
    let cell := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let pin := Measure.pi fun k : I => if k = j then Measure.dirac (0 : ℝ × ℝ) else cell
    MeasurePreserving (referenceUV_restoreLift L)
      ((volume : Measure (ReferenceUVSquareTorus L)).prod pin) (Measure.pi fun _ : I => cell) := by
  intro cell pin
  let ρ : I → Measure (ℝ × ℝ) := fun k => if k = j then Measure.dirac 0 else cell
  let E := MeasurableEquiv.piCongrLeft (fun _ : I => ℝ × ℝ) e
  have cellFinite : IsFiniteMeasure cell :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  have coordFinite (k : I) : IsFiniteMeasure (ρ k) := by
    unfold ρ
    split_ifs <;> infer_instance
  have hp : (Measure.pi fun k => ρ (e k)) = referenceUV_bareHaarOnLift L (e.symm j) := by
    unfold referenceUV_bareHaarOnLift ρ
    congr 1
    funext k
    have he : e k = j ↔ k = e.symm j := e.eq_symm_apply.symm
    simp only [he, cell]
  have hE : MeasurePreserving E (referenceUV_bareHaarOnLift L (e.symm j)) pin := by
    rw [← hp]
    exact measurePreserving_piCongrLeft ρ e
  have hF : MeasurePreserving E (Measure.pi fun _ : Fin (n+1) => cell)
      (Measure.pi fun _ : I => cell) := measurePreserving_piCongrLeft (fun _ => cell) e
  have pinFinite : IsFiniteMeasure pin := by
    change IsFiniteMeasure (Measure.pi ρ)
    infer_instance
  have hLift := referenceUV_restoreLift_measurePreserving L (e.symm j)
  have hcomp := hF.comp (hLift.comp ((MeasurePreserving.id
    (volume : Measure (ReferenceUVSquareTorus L))).prod (hE.symm E)))
  convert hcomp using 1
  funext p k
  obtain ⟨l,rfl⟩ := e.surjective k
  have eval (x : Fin (n+1) → ℝ × ℝ) : E x (e l) = x l :=
    MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ : I => ℝ × ℝ) x l
  have back := eval (E.symm p.2)
  rw [E.apply_symm_apply] at back
  simp only [Function.comp_apply, eval]
  unfold referenceUV_restoreLift
  exact congrArg (fun x => referenceUV_squareCellLift L (referenceUV_toSquareTorus L x + p.1)) back

private theorem bareVertexSlotEquiv (r q : ℕ) (i : Fin (r+q)) :
    ∃ n : ℕ, Nonempty (Fin (n+1) ≃ ReferenceUVBareFinVertexSites r q i) := by
  unfold ReferenceUVBareFinVertexSites
  cases (finSumFinEquiv (m := r) (n := q)).symm i with
  | inl k => exact ⟨1, ⟨Equiv.refl (Fin 2)⟩⟩
  | inr k => exact ⟨0, ⟨Equiv.ofUnique (Fin 1) Unit⟩⟩

/-- Independent Haar restoration of the pinned bare vertices gives the
actual full-cell bare position law grouped by its original labels.
This identity applies before the signed BBF density is inserted. -/
theorem nativeUVC3BareVertexRestore_measurePreserving
    {r q : ℕ} (L : ℝ) [Fact (0 < L)]
    (j : ∀ i : Fin (r+q), ReferenceUVBareFinVertexSites r q i) :
    let G := ReferenceUVSquareTorus L
    let X (i : Fin (r+q)) := ReferenceUVBareFinVertexSites r q i → ℝ × ℝ
    let pin (i : Fin (r+q)) := nativeUVC3BareVertexPinnedHaar L i (j i)
    let cell := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    MeasurePreserving (fun (p : (Fin (r+q) → G) × (∀ i, X i)) i =>
      referenceUV_restoreLift L (p.1 i,p.2 i))
      ((Measure.pi fun _ : Fin (r+q) => (volume : Measure G)).prod (Measure.pi pin))
      (Measure.pi fun i : Fin (r+q) =>
        Measure.pi fun _ : ReferenceUVBareFinVertexSites r q i => cell) := by
  classical
  intro G X pin cell
  let m := (volume : Measure G)
  have cellFinite : IsFiniteMeasure cell :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  have pinFinite (i : Fin (r+q)) : IsFiniteMeasure (pin i) := by
    have siteFinite (k : ReferenceUVBareFinVertexSites r q i) :
        IsFiniteMeasure (if k = j i then Measure.dirac (0 : ℝ × ℝ) else cell) := by
      split_ifs <;> infer_instance
    unfold pin nativeUVC3BareVertexPinnedHaar
    infer_instance
  let join := fun (p : (Fin (r+q) → G) × (∀ i, X i)) i => (p.1 i,p.2 i)
  have hjoin : MeasurePreserving join ((Measure.pi fun _ : Fin (r+q) => m).prod (Measure.pi pin))
      (Measure.pi fun i => m.prod (pin i)) :=
    ⟨Measurable.of_eval fun i =>
      ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd),
      measurePi_prod_map (fun _ => m) pin⟩
  have hvertex (i : Fin (r+q)) :
      MeasurePreserving (referenceUV_restoreLift L) (m.prod (pin i))
        (Measure.pi fun _ : ReferenceUVBareFinVertexSites r q i => cell) := by
    obtain ⟨n,⟨e⟩⟩ := bareVertexSlotEquiv r q i
    exact restoreVertexHaar e L (j i)
  exact (measurePreserving_pi _ _ hvertex).comp hjoin

/-- A bare vertex with a constant source test has exactly the same
potential factor before and after its independent Haar translation. -/
theorem nativeUVC3BareVertexWeight_restore {r q : ℕ}
    (L : ℝ) [Fact (0 < L)] (v : ReferenceUVSquareTorus L → ℂ) (i : Fin r ⊕ Fin q)
    (p : ReferenceUVSquareTorus L × (referenceUV_bareVertexSites i → ℝ × ℝ)) :
    referenceUV_bareSpatialVertexWeight L v (fun _ _ => 1) i (referenceUV_restoreLift L p) =
      referenceUV_bareSpatialVertexWeight L v (fun _ _ => 1) i p.2 := by
  cases i with
  | inr j => rfl
  | inl j =>
    unfold referenceUV_bareSpatialVertexWeight
    have hsub (x y : ℝ × ℝ) : referenceUV_toSquareTorus L (x-y) =
        referenceUV_toSquareTorus L x-referenceUV_toSquareTorus L y := rfl
    apply congrArg v
    rw [hsub, hsub]
    simp only [referenceUV_restoreLift, referenceUV_squareCellLift_quotient,
      add_sub_add_right_eq_sub]

/-- Regrouping the bare position law by labels preserves the entire
Gaussian potential weight, with one factor per interaction. -/
theorem nativeUVC3BareVertexWeight_prod_eq_bare {r q : ℕ}
    (L : ℝ) (v : ReferenceUVSquareTorus L → ℂ) (x : ReferenceUVBarePositions r q) :
    (∏ i : Fin (r+q), referenceUV_bareSpatialVertexWeight L v (fun _ _ => 1)
      ((finSumFinEquiv (m := r) (n := q)).symm i) (referenceUV_barePositionByFinVertex x i)) =
      referenceUV_barePotentialDensity L v x := by
  let e : Fin r ⊕ Fin q ≃ Fin (r+q) := finSumFinEquiv
  let weight (i : Fin r ⊕ Fin q) := referenceUV_bareSpatialVertexWeight L v (fun _ _ => 1) i
    (referenceUV_barePositionByVertex x i)
  change (∏ i, weight (e.symm i)) = _
  rw [Equiv.prod_comp e.symm weight]
  simp only [weight, Fintype.prod_sum_type, referenceUV_bareSpatialVertexWeight, Finset.prod_const_one, mul_one,
    referenceUV_barePositionByVertex, referenceUV_bareVertexSiteEquiv_interaction,
    referenceUV_barePotentialDensity]

private theorem map_weightedHaar {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {F : X → Y} (hF : MeasurePreserving F μ ν)
    (w : Y → ℝ≥0∞) (hw : Measurable w) :
    (μ.withDensity (w ∘ F)).map F = ν.withDensity w := by
  ext S hS
  rw [Measure.map_apply hF.measurable hS, withDensity_apply _ (hF.measurable hS),
    withDensity_apply _ hS, ← lintegral_indicator (hF.measurable hS),
    ← lintegral_indicator hS]
  have h := hF.lintegral_comp (hw.indicator hS)
  refine (lintegral_congr fun x => ?_).trans h
  by_cases hx : F x ∈ S <;> simp [Set.indicator, hx]

private theorem pi_weightedHaar {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsFiniteMeasure (μ i)]
    (w : ∀ i, X i → ℝ≥0∞) (hw : ∀ i, Measurable (w i))
    [∀ i, IsFiniteMeasure ((μ i).withDensity (w i))] :
    (Measure.pi fun i => (μ i).withDensity (w i)) =
      (Measure.pi μ).withDensity (fun x => ∏ i, w i (x i)) := by
  induction n with
  | zero =>
    have hm : (fun i : Fin 0 => (μ i).withDensity (w i)) = μ := funext fun i => Fin.elim0 i
    rw [hm]
    simp
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove X 0
    let head : Fin (n+1) := 0
    let tail := head.succAbove
    let w' (x : ∀ j : Fin n, X (tail j)) := ∏ j, w (tail j) (x j)
    let W (x : ∀ j : Fin (n+1), X j) := ∏ j, w j (x j)
    have hW : Measurable W := by unfold W; fun_prop
    have hw' : Measurable w' := by unfold w'; fun_prop
    have h := (measurePreserving_piFinSuccAbove (fun i => (μ i).withDensity (w i)) head).symm e
    rw [← h.map_eq, ih (fun j => μ (tail j)) (fun j => w (tail j)) (fun j => hw (tail j)),
      prod_withDensity (hw head) hw']
    have hfactor (p : X head × (∀ j : Fin n, X (tail j))) :
        (W ∘ e.symm) p = w head p.1 * w' p.2 := by
      have hx := e.apply_symm_apply p
      have hhead : e.symm p head = p.1 := congrArg Prod.fst hx
      have htail (j : Fin n) : e.symm p (tail j) = p.2 j := congrFun (congrArg Prod.snd hx) j
      change (∏ j, w j (e.symm p j)) = _
      rw [Fin.prod_univ_succAbove _ head, hhead]
      apply congrArg (w head p.1 * ·)
      exact Finset.prod_congr rfl fun i _ => congrArg (w (tail i)) (htail i)
    rw [← funext hfactor]
    exact map_weightedHaar ((measurePreserving_piFinSuccAbove μ head).symm e) W hW

/-- The product of the absolute bare potential factors is carried by
the internal pinned laws when the independent translation variables
are restored. The target is the weighted full-cell law in the original
vertex chart. This is the same weight on coincidence strata. -/
theorem nativeUVC3BareVertexRestore_weighted_map
    {r q : ℕ} (L : ℝ) [Fact (0 < L)]
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (j : ∀ i : Fin (r+q), ReferenceUVBareFinVertexSites r q i) :
    let G := ReferenceUVSquareTorus L
    let X (i : Fin (r+q)) := ReferenceUVBareFinVertexSites r q i → ℝ × ℝ
    let pin (i : Fin (r+q)) := nativeUVC3BareVertexPinnedHaar L i (j i)
    let cell := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let w (i : Fin (r+q)) (x : X i) := ‖referenceUV_bareSpatialVertexWeight L v
      (fun _ _ => 1) ((finSumFinEquiv (m := r) (n := q)).symm i) x‖ₑ
    (((Measure.pi fun _ : Fin (r+q) => (volume : Measure G)).prod
      (Measure.pi fun i => (pin i).withDensity (w i))).map (fun (p : (Fin (r+q) → G) × (∀ i, X i)) i =>
      referenceUV_restoreLift L (p.1 i,p.2 i))) =
        (Measure.pi fun i : Fin (r+q) =>
          Measure.pi fun _ : ReferenceUVBareFinVertexSites r q i => cell).withDensity
            (fun x => ∏ i, w i (x i)) := by
  classical
  intro G X pin cell w
  have cellFinite : IsFiniteMeasure cell :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  have pinFinite (i : Fin (r+q)) : IsFiniteMeasure (pin i) := by
    have siteFinite (k : ReferenceUVBareFinVertexSites r q i) :
        IsFiniteMeasure (if k = j i then Measure.dirac (0 : ℝ × ℝ) else cell) := by
      split_ifs <;> infer_instance
    unfold pin nativeUVC3BareVertexPinnedHaar
    infer_instance
  have hcont (b : Fin r ⊕ Fin q) : Continuous (referenceUV_bareSpatialVertexWeight L v (fun _ _ => 1) b) := by
    cases b with
    | inl b =>
      unfold referenceUV_bareSpatialVertexWeight
      apply hv.comp
      exact ((AddCircle.continuous_mk' L).comp continuous_fst).prodMk
        ((AddCircle.continuous_mk' L).comp continuous_snd) |>.comp
          ((continuous_apply (0 : Fin 2)).sub (continuous_apply (1 : Fin 2)))
    | inr b => exact continuous_const
  have hw (i : Fin (r+q)) : Measurable (w i) := (hcont _).measurable.enorm
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  have hbound (b : Fin r ⊕ Fin q) (x : referenceUV_bareVertexSites b → ℝ × ℝ) :
      ‖referenceUV_bareSpatialVertexWeight L v (fun _ _ => 1) b x‖ ≤ max B 1 := by
    cases b with
    | inl b => exact (hB _ (Set.mem_univ _)).trans (le_max_left _ _)
    | inr b => simp [referenceUV_bareSpatialVertexWeight, le_max_right B (1 : ℝ)]
  have weightedFinite (i : Fin (r+q)) : IsFiniteMeasure ((pin i).withDensity (w i)) := by
    apply isFiniteMeasure_withDensity
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (max B 1) * (pin i) Set.univ)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) ?_
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal (max B 1)) fun x => ?_).trans_eq
      (lintegral_const _)
    unfold w
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hbound _ x)
  let W (x : ∀ i, X i) := ∏ i, w i (x i)
  have hW : Measurable W := by unfold W; fun_prop
  let R := fun (p : (Fin (r+q) → G) × (∀ i, X i)) i => referenceUV_restoreLift L (p.1 i,p.2 i)
  have hR := nativeUVC3BareVertexRestore_measurePreserving L j
  have hweight : (fun p : (Fin (r+q) → G) × (∀ i, X i) => W p.2) = W ∘ R := by
    funext p
    apply Finset.prod_congr rfl
    intro i _
    exact congrArg (fun z : ℂ => ‖z‖ₑ)
      (nativeUVC3BareVertexWeight_restore L v ((finSumFinEquiv (m := r) (n := q)).symm i)
        (p.1 i,p.2 i)).symm
  rw [pi_weightedHaar pin w hw]
  change (((Measure.pi fun _ : Fin (r+q) => (volume : Measure G)).prod
    ((Measure.pi pin).withDensity W)).map R) = _
  rw [prod_withDensity_right hW, hweight]
  exact map_weightedHaar hR W hW

/-- The weighted restored law is the literal absolute bare potential
law read in the same vertex chart. Consequently it can be used to
integrate the BBF density with the original bare positions. -/
theorem nativeUVC3BareVertexRestore_weighted_map_eq_bare
    {r q : ℕ} (L : ℝ) [Fact (0 < L)]
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (j : ∀ i : Fin (r+q), ReferenceUVBareFinVertexSites r q i) :
    let G := ReferenceUVSquareTorus L
    let X (i : Fin (r+q)) := ReferenceUVBareFinVertexSites r q i → ℝ × ℝ
    let pin (i : Fin (r+q)) := nativeUVC3BareVertexPinnedHaar L i (j i)
    let cell := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let w (i : Fin (r+q)) (x : X i) := ‖referenceUV_bareSpatialVertexWeight L v
      (fun _ _ => 1) ((finSumFinEquiv (m := r) (n := q)).symm i) x‖ₑ
    (((Measure.pi fun _ : Fin (r+q) => (volume : Measure G)).prod
      (Measure.pi fun i => (pin i).withDensity (w i))).map (fun (p : (Fin (r+q) → G) × (∀ i, X i)) i =>
      referenceUV_restoreLift L (p.1 i,p.2 i))) =
        ((Measure.pi fun _ : Fin (2*r+q) => cell).withDensity
          (fun x => ‖referenceUV_barePotentialDensity L v x‖ₑ)).map referenceUV_barePositionByFinVertex := by
  intro G X pin cell w
  have hrest := nativeUVC3BareVertexRestore_weighted_map L v hv j
  dsimp only at hrest
  rw [hrest]
  have cellFinite : IsFiniteMeasure cell :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  have hbase := referenceUV_barePositionByFinVertex_measurePreserving (r := r) (q := q) cell
  let W (y : ∀ i, X i) := ∏ i, w i (y i)
  have htest (b : Fin r ⊕ Fin q) : Measurable (referenceUV_bareSpatialVertexWeight L v (fun _ _ => 1) b) := by
    cases b with
    | inl b =>
      unfold referenceUV_bareSpatialVertexWeight
      exact hv.measurable.comp ((referenceUV_toSquareTorus_measurable L).comp
        ((measurable_pi_apply (0 : Fin 2)).sub (measurable_pi_apply (1 : Fin 2))))
    | inr b => exact measurable_const
  have hW : Measurable W := by
    unfold W
    apply Finset.measurable_prod
    intro i _
    exact (htest _).enorm.comp (measurable_pi_apply i)
  have hprod : (fun x => ‖referenceUV_barePotentialDensity (r := r) (q := q) L v x‖ₑ) =
      W ∘ referenceUV_barePositionByFinVertex := by
    funext x
    rw [← nativeUVC3BareVertexWeight_prod_eq_bare L v x, ← ofReal_norm, norm_prod,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
    simp only [W, w, Function.comp_apply, ofReal_norm]
  rw [hprod]
  exact (map_weightedHaar hbase W hW).symm

end TiltedIsing.Impl.Reference
