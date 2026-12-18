-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedQuarticContact
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedShellContact
import all TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedShellContact
public import TiltedIsing.Impl.RG.SelectedReceiverAction
import all TiltedIsing.Impl.RG.SelectedReceiverAction
import TiltedIsing.Impl.Reference.PositionTorusWickTupleReadout
import TiltedIsing.Impl.RG.SelectedFiniteWindowPlaneCutVariation
import TiltedIsing.Impl.RG.SelectedFiniteWindowPlaneContactFibreSum
import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedTermVanishing
import TiltedIsing.Impl.RG.SelectedReceivingHistorySeries
import TiltedIsing.Impl.Reference.PlanePrescribedVertexTelescope
import Mathlib.Tactic

/-! # Regrouping contracted plane contacts over incoming word fibres -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters
open TiltedIsing.Impl.Grassmann
open Classical

/-- Expand a map with a coordinatewise difference formula over a finite box. -/
private theorem finiteBoxes {r : ℕ} {X : Fin (r+1) → Type}
    [∀ i, AddCommGroup (X i)] {Y : Type} [AddCommGroup Y]
    (S : ∀ i, AddSubmonoid (X i)) (C : (∀ i, X i) → Y)
    (hz : ∀ u a, u a = 0 → C u = 0)
    (ht : ∀ u v, (∀ i, u i ∈ S i) → (∀ i, v i ∈ S i) →
      C u - C v = ∑ a, C (fun i =>
        if i = a then u i - v i else if i < a then u i else v i))
    {F : Fin (r+1) → Type} (x : ∀ i, F i → X i)
    (hx : ∀ i t, x i t ∈ S i)
    (s : ∀ i, Finset (F i)) :
    C (fun i => ∑ t ∈ s i, x i t) =
      ∑ t ∈ Fintype.piFinset s, C (fun i => x i (t i)) := by
  let G (u : ∀ i, S i) := C (fun i => (u i).val)
  have add (u : ∀ i, S i) (a : Fin (r+1)) (b c : S a) :
      G (Function.update u a (b+c)) =
        G (Function.update u a b) + G (Function.update u a c) := by
    let U := Function.update u a (b+c)
    let V := Function.update u a c
    apply sub_eq_iff_eq_add.mp
    unfold G
    rw [ht (fun i => (U i).val) (fun i => (V i).val)
      (fun i => (U i).property) (fun i => (V i).property),
      Finset.sum_eq_single a]
    · apply congrArg C
      funext i
      by_cases h : i = a
      · subst i
        simp [U,V]
      · simp [U,V,h]
    · intro k _ hk
      exact hz _ k (by simp [U,V,hk])
    · simp
  let T : MultilinearMap ℕ (fun i => ↥(S i)) Y :=
    MultilinearMap.mk' G add
      (fun u i n b => map_nsmul
        (AddMonoidHom.mk' (fun c => G (Function.update u i c))
          (add u i)) n b)
  have hT (u : ∀ i, S i) : T u = G u := rfl
  simpa only [hT, G, AddSubmonoid.coe_finsetSum] using
    T.map_sum_finset (fun i t => (⟨x i t,hx i t⟩ : S i)) s

/-- Finite sums of a setwise fibre converge in weighted variation. -/
private theorem weightedBoxes {X I : Type} [MeasurableSpace X]
    (w : X → ℝ≥0∞) (hw : ∀ x, 1 ≤ w x)
    (u : I → VectorMeasure X ℂ) (v : VectorMeasure X ℂ)
    (h : (∑' i, ∫⁻ y, w y ∂(u i).variation) < ⊤)
    (hs : ∀ E, MeasurableSet E → HasSum (fun i => u i E) (v E)) :
    let M (μ : VectorMeasure X ℂ) := ∫⁻ y, w y ∂μ.variation
    M v ≤ ∑' i, M (u i) ∧
      (∀ s : Finset I, M (∑ i ∈ s, u i) ≤ ∑' i, M (u i)) ∧
      Tendsto (fun s : Finset I => M ((∑ i ∈ s, u i) - v))
        atTop (𝓝 0) := by
  intro M
  have hfin : (∑' i, (u i).variation univ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top h.ne (ENNReal.tsum_le_tsum fun i => ?_)
    rw [← lintegral_one]
    exact lintegral_mono hw
  refine ⟨(lintegral_mono'
    (receivingWord_variation_le_of_setwise u v hfin hs) le_rfl).trans_eq
      (lintegral_sum_measure _ _), fun s => ?_, ?_⟩
  · exact (lintegral_mono'
      (VectorMeasure.variation_finsetSum_le s u) le_rfl).trans
      ((lintegral_finsetSum_measure _ _ _).le.trans
        (ENNReal.sum_le_tsum _))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ENNReal.tendsto_tsum_compl_atTop_zero h.ne)
    (fun _ => zero_le) (fun s => ?_)
  let a (i : {i // i ∉ s}) := u i.val
  have hf := ne_top_of_le_ne_top hfin
    (ENNReal.tsum_comp_le_tsum_of_injective
      (f := fun i : {i // i ∉ s} => i.val)
      Subtype.val_injective (fun i => (u i).variation univ))
  have ht E (hE : MeasurableSet E) :
      HasSum (fun i => a i E) ((v - ∑ i ∈ s, u i) E) := by
    simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply]
    apply (s.hasSum (fun i => u i E)).hasSum_compl_iff.mpr
    rw [add_sub_cancel]
    exact hs E hE
  unfold M
  rw [← VectorMeasure.variation_neg, neg_sub]
  exact (lintegral_mono'
    (receivingWord_variation_le_of_setwise a _ hf ht) le_rfl).trans_eq
    (lintegral_sum_measure _ _)

/-- Sum the refined cut rows over a product of incoming fibres. -/
private theorem summingBoxes {r : ℕ} {F : Fin (r+1) → Type}
    {X : Fin (r+1) → Type} [∀ i, MeasurableSpace (X i)]
    {Y : Type} [MeasurableSpace Y]
    (w : ∀ i, X i → ℝ≥0∞) (hw : ∀ i x, 1 ≤ w i x)
    (v : Y → ℝ≥0∞) (hv : ∀ y, 1 ≤ v y)
    (C : (∀ i, VectorMeasure (X i) ℂ) → VectorMeasure Y ℂ)
    (x : ∀ i, F i → VectorMeasure (X i) ℂ)
    (u : ∀ i, VectorMeasure (X i) ℂ)
    (c : ℝ≥0∞) (hc : c < ⊤) :
    let M (i) (μ : VectorMeasure (X i) ℂ) :=
      ∫⁻ y, w i y ∂μ.variation
    let N (μ : VectorMeasure Y ℂ) := ∫⁻ y, v y ∂μ.variation
    let z (p : ∀ i, F i) := C (fun i => x i (p i))
    (∀ a, (∀ i, M i (a i) < ⊤) → N (C a) ≤ (∏ i, M i (a i)) * c) →
    (∀ a k, a k = 0 → C a = 0) →
    (∀ a b, (∀ i, M i (a i) < ⊤) → (∀ i, M i (b i) < ⊤) →
      C a - C b = ∑ k, C (fun i =>
        if i = k then a i - b i else if i < k then a i else b i)) →
    (∀ {ι : Type} (l : Filter ι)
      (a : ι → ∀ i, VectorMeasure (X i) ℂ)
      (B : ℝ≥0∞), B < ⊤ → (∀ i, M i (u i) ≤ B) →
      (∀ᶠ t in l, ∀ i, M i (a t i) ≤ B) →
      (∀ i, Tendsto (fun t => M i (a t i - u i)) l (𝓝 0)) →
        Tendsto (fun t => N (C (a t) - C u)) l (𝓝 0)) →
    (∀ i, (∑' p, M i (x i p)) < ⊤) →
    (∀ i E, MeasurableSet E → HasSum (fun p => x i p E) (u i E)) →
    (∑' p, N (z p)) < ⊤ ∧
      ∀ E, MeasurableSet E → HasSum (fun p => z p E) (C u E) := by
  classical
  intro M N z bound hz ht cont h hs
  let S (i) : AddSubmonoid (VectorMeasure (X i) ℂ) :=
    { carrier := {μ | M i μ < ⊤}
      zero_mem' := by simp [M]
      add_mem' := fun {a b} ha hb =>
        (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans_lt
          ((lintegral_add_measure _ _ _).trans_lt
            (ENNReal.add_lt_top.mpr ⟨ha,hb⟩)) }
  let e (i) (p : F i) := M i (x i p)
  have hx (i) p : M i (x i p) < ⊤ :=
    (ENNReal.le_tsum p).trans_lt (h i)
  have hsub (s : Finset (∀ i, F i)) (t : ∀ i, Finset (F i))
      (ht : (fun i => s.image (fun p => p i)) ≤ t) :
      s ⊆ Fintype.piFinset t :=
    fun p hp => Fintype.mem_piFinset.mpr fun i =>
      ht i (Finset.mem_image_of_mem _ hp)
  have hm : (∑' p, N (z p)) < ⊤ := by
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun p =>
      bound (fun i => x i (p i)) (fun i => hx i _)) ?_
    rw [ENNReal.tsum_mul_right]
    apply ENNReal.mul_lt_top _ hc
    refine lt_of_le_of_lt ?_
      (ENNReal.prod_lt_top (s := Finset.univ) fun i _ => h i)
    rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro s
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (hsub s _ le_rfl) (fun _ _ _ => zero_le)).trans ?_
    change (∑ p ∈ Fintype.piFinset
      (fun i => s.image (fun p => p i)), ∏ i, e i (p i)) ≤ _
    rw [← Finset.prod_univ_sum _ e]
    exact Finset.prod_le_prod fun _ _ => ENNReal.sum_le_tsum _
  refine ⟨hm,?_⟩
  intro E _
  have hle (μ : VectorMeasure Y ℂ) : ‖μ E‖ₑ ≤ N μ := by
    refine (VectorMeasure.enorm_measure_le_variation μ E).trans
      ((measure_mono (subset_univ E)).trans ?_)
    rw [← lintegral_one]
    exact lintegral_mono hv
  have hsum : Summable (fun p => z p E) :=
    Summable.of_enorm (ne_top_of_le_ne_top hm.ne
      (ENNReal.tsum_le_tsum fun p => hle (z p)))
  let A (s : ∀ i, Finset (F i)) (i) := ∑ p ∈ s i, x i p
  let B := ∑ i, ∑' p, e i p
  have hp (i) := weightedBoxes (w i) (hw i) (x i) (u i) (h i) (hs i)
  have hb (i) : (∑' p, e i p) ≤ B :=
    Finset.single_le_sum (f := fun i => ∑' p, e i p)
      (fun _ _ => zero_le) (Finset.mem_univ i)
  have hlim := cont atTop A B (ENNReal.sum_lt_top.mpr fun i _ => h i)
    (fun i => (hp i).1.trans (hb i))
    (Eventually.of_forall fun s i => ((hp i).2.1 (s i)).trans (hb i))
    (fun i => (hp i).2.2.comp
      (show Tendsto (fun s : ∀ j, Finset (F j) => s i) atTop atTop by
        apply tendsto_atTop.2
        intro t
        filter_upwards [eventually_ge_atTop
          (Function.update (fun j => (∅ : Finset (F j))) i t)]
          with s hst using by simpa using hst i))
  have hbox : Tendsto (fun s : ∀ i, Finset (F i) =>
      Fintype.piFinset s) atTop atTop :=
    tendsto_atTop.2 fun t =>
      (eventually_ge_atTop _).mono fun s hst => hsub t s hst
  have hL : Tendsto (fun s => C (A s) E) atTop (𝓝 (C u E)) :=
    tendsto_iff_enorm_sub_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds hlim (fun _ => zero_le)
        fun s => hle (C (A s) - C u))
  have hR : Tendsto (fun s => C (A s) E) atTop (𝓝 (∑' p, z p E)) := by
    refine (hsum.hasSum.comp hbox).congr (fun s => ?_)
    dsimp only [A]
    rw [finiteBoxes S C hz ht x hx s, FunLike.coe_sum, Finset.sum_apply]
    rfl
  exact tendsto_nhds_unique hR hL ▸ hsum.hasSum

/-- The undivided Taylor contact of a grouped cut is the signed sum over its parent fibres. -/
theorem groupedCut_contact_of_parentFibres
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b)
      (g : ℂ) (j : ℕ) (z : ℂ) (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z‖ ≤ 1/4 →
      ∀ {r : ℕ} (p : FiniteWindowGroupedCutIndex r)
        (F : Fin (r+1) → Type) [∀ k, Countable (F k)]
        (x : ∀ k, F k → VM (p.1 k).1.val 0) (U : SelectedPlaneWords),
      let K := finiteWindowGroupedCut p.1 p.2
      let d (k : Fin (r+1)) := selectedPlaneDirections ∘ (p.1 k).2
      let u (k : Fin (r+1)) := U (p.1 k).1.val 0 (p.1 k).2 Fin.elim0
      let row (t : ∀ k, F k) :=
        K.coefficient (nativePositionShellGeometryPAtRatio D j z)
          0 d (Fin.elim0 : Fin 0 → Σ _ : Fin (r+1), Fin 0)
          (fun k => x k (t k)) (fun _ => 1) ((r+1 : ℂ)⁻¹)
      (∀ k, (∑' t, ∫⁻ y, referencePlanar_steinerWeight κ (R • y)
        ∂(x k t).variation) < ⊤) →
      (∀ k E, MeasurableSet E → HasSum (fun t => x k t E) (u k E)) →
      ∀ lab : NativePositionLocalLabel 0,
        lab = .inr nativePositionLocalQuarticColors ∨
          nativePositionLocalWordLabels.degree 0 lab = 2 →
        HasSum (fun t => nativePositionContactAmplitude
          (K.trim d (nativePositionSourceDegree_le 0))
          nativePositionTrimGeometryP K.colors 1 (row t) lab)
          (finiteWindowGroupedPlaneOrdinaryContact D z 1 j U lab ⟨r,p⟩) := by
  obtain ⟨κ₁,h₁,H⟩ :=
    selectedPositionPlaneRetainedSubset_mass_le_product_atRatio P
  obtain ⟨κ₂,h₂,L⟩ :=
    selectedPositionPlaneRetainedSubset_weightedVariation_tendsto_of_movingInput_and_ratio P
  refine ⟨min κ₁ κ₂,lt_min h₁ h₂,?_⟩
  intro i g j z κ hκ hk D R hg hz r p F _ x U K d u row hx hu lab hl
  let keep : Fin 0 → Σ _ : Fin (r+1), Fin 0 := Fin.elim0
  let G := nativePositionShellGeometryPAtRatio D j z
  let a : ℂ := (r+1 : ℂ)⁻¹
  let C := fun y : ∀ k, VM (p.1 k).1.val 0 =>
    K.coefficient G 0 d keep y (fun _ => 1) a
  have hd (k l) : (d k l).length ≤ 2 :=
    selectedPlaneDirections_length_le_two _
  have hn (k) : Nonempty (Fin (p.1 k).1.val ⊕ Fin 0) :=
    ⟨.inl ⟨0,(p.1 k).1.property.2⟩⟩
  let : Nonempty (Fin K.degree ⊕ Fin 0) := ⟨.inl ⟨0,K.degree_pos⟩⟩
  let w (k) (y : Pos (p.1 k).1.val 0) :=
    referencePlanar_steinerWeight κ (R • y)
  have hw k y : 1 ≤ w k y := by
    let := hn k
    exact referencePlanar_steinerWeight_one_le κ hκ.le _
  obtain ⟨c,hc,hb⟩ := H i g j hg κ hκ.le
    (hk.trans (min_le_left ..)) K 0 d hd hn keep (fun _ => 1) a
  have zeroC (y : ∀ k, VM (p.1 k).1.val 0)
      (k) (hy : y k = 0) : C y = 0 := by
    exact planeHistoryRowSumAtRatio_eq_zero_of_exists_zero D z j
      K.occurrences K.pick 0 _ _ d keep (.inl ⟨0,K.degree_pos⟩) y _ k hy
  have fin (y : ∀ k, VM (p.1 k).1.val 0)
      (hy : ∀ k, (∫⁻ t, w k t ∂(y k).variation) < ⊤)
      (k) : IsFiniteMeasure (y k).variation := by
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono (hw k)).trans_lt (hy k)
  have h := summingBoxes w hw
    (fun y : Pos K.degree 0 => referencePlanar_steinerWeight κ (R • y))
    (fun _ => referencePlanar_steinerWeight_one_le κ hκ.le _)
    C x u c hc (hb z hz) zeroC
    (fun y v hy hv => by
      let := fin y hy
      let := fin v hv
      exact selectedPositionPlaneRetainedSubset_coefficientAtRatio_sub_eq_sum
        P i g j z hg hz K 0 d hd hn keep y v (fun _ => 1) a κ hκ.le hy hv)
    (fun l y B hB => L i g j hg κ hκ.le (hk.trans (min_le_right ..))
      K 0 d hd hn keep (fun _ => 1) a l (fun _ => z) z hz y u B hB
      tendsto_const_nhds (Eventually.of_forall fun _ => hz))
    hx hu
  exact nativePositionOrdinaryPlaneContact_hasSum_of_setwiseFibre
    (K.trim d (nativePositionSourceDegree_le 0))
    R κ (by unfold R; positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
    hκ K.degree_pos K.colors row (C u) h.1 h.2 lab hl

/-- Permuting derivatives on an occurrence preserves its contracted
covariance and the undivided Taylor contact of the retained cut. -/
private theorem planeCutContact_eq_of_directionPerm
    {r : ℕ} {f : Fin (r+1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ)
    (K : NativePositionRetainedSubset f β)
    (d e : ∀ i, Fin (f i) → List (Fin 2))
    (h : ∀ i k, (d i k).Perm (e i k))
    (Y : ∀ i, VM (f i) 0) (lab : NativePositionLocalLabel 0) :
    let G := nativePositionShellGeometryPAtRatio D j z
    let C (dirs : ∀ i, Fin (f i) → List (Fin 2)) :=
      nativePositionContactAmplitude (K.trim dirs (nativePositionSourceDegree_le 0))
        nativePositionTrimGeometryP K.colors 1
        (K.coefficient G 0 dirs (Fin.elim0 : Fin 0 → Σ _ : Fin (r+1), Fin 0)
          Y (fun _ => 1) ((r+1 : ℂ)⁻¹)) lab
    C d = C e := by
  intro G C
  have hCov {q : ℕ} (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ)
      (b c b' c' : Fin q → List (Fin 2))
      (hb : ∀ i, (b i).Perm (b' i)) (hc : ∀ i, (c i).Perm (c' i)) :
      G.covariance χ ψ u v b c = G.covariance χ ψ u v b' c' := by
    ext i k
    change nativeSquarePlanarPlacementCovarianceAtRatio D z j χ ψ u v b c i k =
      nativeSquarePlanarPlacementCovarianceAtRatio D z j χ ψ u v b' c' i k
    simp only [nativeSquarePlanarPlacementCovarianceAtRatio, Matrix.of_apply,
      (hb i).length_eq, (hc k).length_eq,
      (List.perm_iff_count.mp (hb i)) 0, (List.perm_iff_count.mp (hb i)) 1,
      (List.perm_iff_count.mp (hc k)) 0, (List.perm_iff_count.mp (hc k)) 1]
  have hCoef :
      K.coefficient G 0 d (Fin.elim0 : Fin 0 → Σ _ : Fin (r+1), Fin 0)
          Y (fun _ => 1) ((r+1 : ℂ)⁻¹) =
      K.coefficient G 0 e (Fin.elim0 : Fin 0 → Σ _ : Fin (r+1), Fin 0)
          Y (fun _ => 1) ((r+1 : ℂ)⁻¹) := by
    unfold NativePositionRetainedSubset.coefficient
    apply Finset.sum_congr rfl
    intro H _
    unfold nativePositionPlacedHistoryRow nativePositionConnectedHistoryRow
    dsimp only
    simp only [hCov _ _ _ _ _ _ _ _ (fun _ => h _ _) (fun _ => h _ _)]
  have hPerm (k : Fin K.degree) : (K.directions d k).Perm (K.directions e k) := h _ _
  have hOrder : ordinaryJetOrder (K.directions d) = ordinaryJetOrder (K.directions e) :=
    Finset.sum_congr rfl fun k _ => (hPerm k).length_eq
  change nativePositionContactAmplitude (K.trim d (nativePositionSourceDegree_le 0)) _ _ _ _ _ =
    nativePositionContactAmplitude (K.trim e (nativePositionSourceDegree_le 0)) _ _ _ _ _
  rw [hCoef]
  by_cases hIrr : 3 ≤ K.degree/2 + (ordinaryJetOrder (K.directions d) + 0)
  · have hKeep (ds : ∀ i, Fin (f i) → List (Fin 2))
        (hi : 3 ≤ K.degree/2 + (ordinaryJetOrder (K.directions ds) + 0)) :
        K.trim ds (nativePositionSourceDegree_le 0) = .keep hi := by
      generalize K.trim ds (nativePositionSourceDegree_le 0) = τ
      cases τ <;> first | rfl | omega
    rw [hKeep d hIrr, hKeep e (hOrder ▸ hIrr)]
    by_cases hdeg : K.degree = nativePositionLocalWordLabels.degree 0 lab <;>
      simp [nativePositionContactAmplitude, hdeg, NativePositionTrim.contactAmplitudes]
  · have hDegree : 2 ≤ K.degree := by
      obtain ⟨n,hn⟩ := K.degree_even
      have := K.degree_pos
      omega
    have hDirs : K.directions d = K.directions e := by
      funext k
      have hlen : (K.directions d k).length ≤ ordinaryJetOrder (K.directions d) :=
        Finset.single_le_sum (f := fun t => (K.directions d t).length)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      have hs : (K.directions d k).length ≤ 1 := by omega
      have hp := hPerm k
      cases hds : K.directions d k with
      | nil =>
        rw [hds] at hp
        exact hp.symm.eq_nil.symm
      | cons a as =>
        rw [hds] at hp hs
        have ha : as = [] := List.length_eq_zero_iff.mp (by simpa using hs)
        subst as
        exact List.perm_singleton.mp hp.symm |>.symm
    unfold NativePositionRetainedSubset.trim
    rw [hDirs]

/-- A product of parent fibres refines an ordered cut tuple. Reindexing
the sum preserves the cut and does not introduce arity factors. -/
private theorem tsum_parentCuts {n : ℕ} {I Q : Type}
    (tag : I → Q) (B : (Fin n → Q) → Type)
    (C : (t : Fin n → I) → B (tag ∘ t) → ℂ)
    (G : (p : Fin n → Q) → B p → ℂ)
    (F : (p : Fin n → Q) → B p → (∀ i, {t : I // tag t = p i}) → ℂ)
    (hF : ∀ p b t, F p b t =
      C (fun i => (t i).val) (cast (congrArg B (funext fun i => (t i).property)).symm b))
    (hG : ∀ p b, HasSum (F p b) (G p b))
    (hC : Summable (fun s : Σ t, B (tag ∘ t) => C s.1 s.2)) :
    (∑' p, ∑' b, G p b) = ∑' t, ∑' b, C t b := by
  let A := Σ p, Σ _ : B p, ∀ i, {t : I // tag t = p i}
  let fibre (p : Fin n → Q) : (∀ i, {t : I // tag t = p i}) ≃
      {t : Fin n → I // tag ∘ t = p} :=
    { toFun := fun t => ⟨fun i => (t i).val, funext fun i => (t i).property⟩
      invFun := fun t i => ⟨t.val i, congrFun t.property i⟩
      left_inv := by intro t; rfl
      right_inv := by intro t; rfl }
  let E₁ : A ≃ (Σ p, Σ _ : B p, {t : Fin n → I // tag ∘ t = p}) :=
    Equiv.sigmaCongrRight fun p => Equiv.sigmaCongrRight fun _ => fibre p
  let E₂ : (Σ p, Σ _ : B p, {t : Fin n → I // tag ∘ t = p}) ≃ (Σ t, B (tag ∘ t)) :=
    { toFun := fun ⟨_,b,t⟩ => ⟨t.val, cast (congrArg B t.property).symm b⟩
      invFun := fun ⟨t,b⟩ => ⟨tag ∘ t,b,⟨t,rfl⟩⟩
      left_inv := by
        rintro ⟨p,b,⟨t,ht⟩⟩
        subst p
        rfl
      right_inv := by
        rintro ⟨t,b⟩
        rfl }
  let E := E₁.trans E₂
  have he (s : A) : F s.1 s.2.1 s.2.2 = C (E s).1 (E s).2 := hF _ _ _
  have hA : Summable (fun s : A => F s.1 s.2.1 s.2.2) := by
    simp_rw [he]
    exact hC.comp_injective E.injective
  calc
    (∑' p, ∑' b, G p b) = ∑' p, ∑' b, ∑' t, F p b t := by
      exact tsum_congr fun p => tsum_congr fun b => (hG p b).tsum_eq.symm
    _ = ∑' s : A, F s.1 s.2.1 s.2.2 := by
      rw [hA.tsum_sigma]
      apply tsum_congr
      intro p
      exact (hA.sigma_factor p).tsum_sigma.symm
    _ = ∑' s : Σ t, B (tag ∘ t), C s.1 s.2 := by
      simp_rw [he]
      exact E.tsum_eq (fun s => C s.1 s.2)
    _ = _ := hC.tsum_sigma

private noncomputable def parentCutContact {r : ℕ}
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) (lab : NativePositionLocalLabel 0)
    (p : Fin (r+1) → SelectedScalarInputWord) (b : FiniteWindowPositiveCut p)
    (y : ∀ k, VM (p k).1.val 0) : ℂ :=
  let K := finiteWindowGroupedCut p b
  let d (k : Fin (r+1)) := selectedPlaneDirections ∘ (p k).2
  nativePositionContactAmplitude (K.trim d (nativePositionSourceDegree_le 0))
    nativePositionTrimGeometryP K.colors 1
    (K.coefficient (nativePositionShellGeometryPAtRatio D j z) 0 d
      (Fin.elim0 : Fin 0 → Σ _ : Fin (r+1), Fin 0)
      y (fun _ => 1) ((r+1 : ℂ)⁻¹)) lab

private theorem parentCutContact_eq_of_groupedWord
    {I : Fin 2 → Type} (L : NativePositionWordLabels I) (Y : NativePositionWords L)
    (hd : ∀ t k, (L.directions 0 t k).length ≤ 2)
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) (lab : NativePositionLocalLabel 0)
    {r : ℕ} (t : Fin (r+1) → I 0) :
    let p (k : Fin (r+1)) : SelectedScalarInputWord :=
      ⟨⟨L.degree 0 (t k),L.even 0 (t k),L.positive 0 (t k)⟩,
        fun l => (L.colors 0 (t k) l, receiverJet (L.directions 0 (t k) l) (hd (t k) l))⟩
    ∀ b : FiniteWindowPositiveCut p,
      parentCutContact D z j lab p b (fun k => Y 0 (t k)) =
        nativePositionPlaneOrdinaryCutContact L (nativePositionShellGeometryPAtRatio D j z) lab Y t
          (nativePositionRetainedSubsetSlotsEquiv
            (fun k => L.even 0 (t k)) (fun k => L.colors 0 (t k)) b) := by
  intro p b
  let K := finiteWindowGroupedCut p b
  let d (k : Fin (r+1)) := selectedPlaneDirections ∘ (p k).2
  let e (k : Fin (r+1)) := L.directions 0 (t k)
  have h k l : (d k l).Perm (e k l) :=
    List.perm_iff_count.mpr (receiverJet_counts _ _ (hd (t k) l))
  have he := planeCutContact_eq_of_directionPerm D z j K d e h (fun k => Y 0 (t k)) lab
  have hk : (fun k : Fin 0 => (k.elim0 : Σ _ : Fin (r+1), Fin 0)) = Fin.elim0 :=
    Subsingleton.elim _ _
  unfold nativePositionPlaneOrdinaryCutContact
  simp only [hk, Nat.cast_add, Nat.cast_one]
  exact he

/-- The signed contracted contact at a fixed arity is unchanged by
grouping each parent word by degree, ordered colours and derivative counts. -/
theorem contractedRead_of_parentFibres
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b)
      (g : ℂ) (j : ℕ) (z : ℂ) (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z‖ ≤ 1/4 →
      ∀ {I : Fin 2 → Type} [Countable (I 0)] (L : NativePositionWordLabels I)
        (Y : NativePositionWords L) (U : SelectedPlaneWords)
        (hd : ∀ t k, (L.directions 0 t k).length ≤ 2) (r : ℕ)
        (lab : NativePositionLocalLabel 0),
      let tag (t : I 0) : SelectedScalarInputWord :=
        ⟨⟨L.degree 0 t,L.even 0 t,L.positive 0 t⟩,
          fun k => (L.colors 0 t k, receiverJet (L.directions 0 t k) (hd t k))⟩
      let x (q : SelectedScalarInputWord) (t : {t // tag t = q}) : VM q.1.val 0 :=
        cast (congrArg (fun y : SelectedScalarInputWord => VM y.1.val 0) t.property) (Y 0 t.val)
      let B (p : Fin (r+1) → SelectedScalarInputWord) :=
        {S : FiniteWindowPositiveCut p // 0 < (finiteWindowGroupedCut p S).pairs}
      let K (t : Fin (r+1) → I 0) :=
        {K : NativePositionRetainedSubset (fun k => L.degree 0 (t k))
          (fun k => L.colors 0 (t k)) // 0 < K.pairs}
      let read (t : Fin (r+1) → I 0) (k : K t) :=
        nativePositionPlaneOrdinaryCutContact L (nativePositionShellGeometryPAtRatio D j z) lab Y t k.val
      (lab = .inr nativePositionLocalQuarticColors ∨
        nativePositionLocalWordLabels.degree 0 lab = 2) →
      (∀ q, (∑' t, ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(x q t).variation) < ⊤) →
      (∀ q E, MeasurableSet E → HasSum (fun t => x q t E) (U q.1.val 0 q.2 Fin.elim0 E)) →
      Summable (fun t : Σ t, K t => read t.1 t.2) →
      (∑' p, ∑' b : B p, finiteWindowGroupedPlaneOrdinaryContact D z 1 j U lab ⟨r,p,b.val⟩) =
        ∑' t, ∑' k : K t, read t k := by
  obtain ⟨κ₀,hκ₀,hCut⟩ := groupedCut_contact_of_parentFibres P
  refine ⟨κ₀,hκ₀,?_⟩
  intro i g j z κ hκ hκ₀' D R hg hz I _ L Y U hd r lab tag x B K read hLab hx hSet hRead
  let cut (t : Fin (r+1) → I 0) : B (tag ∘ t) ≃ K t :=
    Equiv.subtypeEquiv (nativePositionRetainedSubsetSlotsEquiv
      (fun k => L.even 0 (t k)) (fun k => L.colors 0 (t k))) (fun _ => Iff.rfl)
  let C (t : Fin (r+1) → I 0) (b : B (tag ∘ t)) := read t (cut t b)
  let F (p : Fin (r+1) → SelectedScalarInputWord) (b : B p) (t : ∀ k, {l // tag l = p k}) :=
    parentCutContact D z j lab p b.val (fun k => x (p k) (t k))
  let G (p : Fin (r+1) → SelectedScalarInputWord) (b : B p) :=
    finiteWindowGroupedPlaneOrdinaryContact D z 1 j U lab ⟨r,p,b.val⟩
  have hC₀ := hRead.comp_injective (Equiv.sigmaCongrRight cut).injective
  have hC : Summable (fun t : Σ t, B (tag ∘ t) => C t.1 t.2) := hC₀
  have hF (p : Fin (r+1) → SelectedScalarInputWord) (b : B p) (t : ∀ k, {l // tag l = p k}) :
      F p b t = C (fun k => (t k).val)
        (cast (congrArg B (funext fun k => (t k).property)).symm b) := by
    suffices hh : ∀ (t' : Fin (r+1) → I 0) (hp : tag ∘ t' = p),
        F p b (fun k => ⟨t' k, congrFun hp k⟩) =
          C t' (cast (congrArg B hp).symm b) by
      exact hh _ (funext fun k => (t k).property)
    intro t' hp
    subst p
    exact parentCutContact_eq_of_groupedWord L Y hd D z j lab t' b.val
  have hG (p : Fin (r+1) → SelectedScalarInputWord) (b : B p) : HasSum (F p b) (G p b) :=
    hCut i g j z κ hκ hκ₀' hg hz ⟨p,b.val⟩
      (fun k => {l // tag l = p k}) (fun k => x (p k)) U
      (fun k => hx (p k)) (fun k => hSet (p k)) lab hLab
  change (∑' p, ∑' b, G p b) = ∑' t, ∑' k, read t k
  rw [tsum_parentCuts tag B C G F hF hG hC]
  exact tsum_congr fun t => (cut t).tsum_eq (read t)

/-- The signed parent cuts have summable contacts at each arity under
the existing contracted-cut activity guard. -/
theorem selectedPlaneContractedRead_summable_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (z : ℂ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z‖ ≤ 1/4 →
      ∀ (κ ρ : ℝ), 0 < κ → κ ≤ κ₀ → 16 * Real.sqrt Γ ≤ ρ →
      ∀ {I : Fin 2 → Type} (L : NativePositionWordLabels I) (Y : NativePositionWords L),
      (∀ t k, (L.directions 0 t k).length ≤ 2) →
      (∀ t, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(Y 0 t).variation) < ⊤) →
      let mass (t : I 0) := nativePositionPlaneLabelMass κ ρ R (L.directions 0 t) (Y 0 t)
      (∑' t, mass t) < ⊤ → ENNReal.ofReal θ * (∑' t, mass t) ≤ 1/2 →
      ∀ (lab : NativePositionLocalLabel 0)
        (_ : lab = .inr nativePositionLocalQuarticColors ∨ nativePositionLocalWordLabels.degree 0 lab = 2)
        (r : ℕ),
      let Cut := Σ t : Fin (r+1) → I 0,
        {K : NativePositionRetainedSubset (fun k => L.degree 0 (t k))
          (fun k => L.colors 0 (t k)) // 0 < K.pairs}
      Summable (fun p : Cut => nativePositionPlaneOrdinaryCutContact L
        (nativePositionShellGeometryPAtRatio D j z) lab Y p.1 p.2.val) := by
  obtain ⟨θ,Γ,κ₀,hθ,hΓ,hκ₀,hCuts⟩ := selectedPositionPlaneOrdinaryCutContact_differenceMassAtRatio_le P
  refine ⟨θ,Γ,κ₀,hθ,hΓ,hκ₀,?_⟩
  intro i g j z D R hg hz κ ρ hκ hCap hρ I L Y hDirs hY mass hMass hSmall lab hLab r Cut
  have hZero (t : I 0) : (∫⁻ x, referencePlanar_steinerWeight κ (R • x)
      ∂((0 : NativePositionWords L) 0 t).variation) < ⊤ := by simp
  have hMassZero (t : I 0) :
      nativePositionPlaneLabelMass κ ρ R (L.directions 0 t) ((0 : NativePositionWords L) 0 t) = 0 := by
    simp [nativePositionPlaneLabelMass]
  let M (U : NativePositionWords L) (t : I 0) :=
    nativePositionPlaneLabelMass κ ρ R (L.directions 0 t) (U 0 t)
  have hSmall' : ENNReal.ofReal θ * (∑' t, max (M Y t) (M 0 t)) ≤ 1/2 := by
    simpa only [show ∀ t, M 0 t = 0 from hMassZero, max_eq_left (zero_le : (0 : ℝ≥0∞) ≤ _)]
      using hSmall
  have hBound := hCuts i g j z hg hz κ ρ hκ hCap hρ L Y 0 hDirs hY hZero lab hLab hSmall'
  let C := (24 * ENNReal.ofReal (((ρ/2)^4)⁻¹) + 72 * ENNReal.ofReal (((ρ/2)^2)⁻¹))
  let F := 5 * ENNReal.ofReal (16*Γ/ρ^2)
  change _ ≤ C * (F + 560 * ENNReal.ofReal θ * (∑' t, max (M Y t) (M 0 t))) *
    (∑' t, M (Y-0) t) at hBound
  simp only [planeOrdinaryCutContact_zero, sub_zero, show ∀ t, M 0 t = 0 from hMassZero,
    max_eq_left (zero_le : (0 : ℝ≥0∞) ≤ _)] at hBound
  have hTop : C * (F + 560 * ENNReal.ofReal θ * (∑' t, M Y t)) * (∑' t, M Y t) < ⊤ := by
    have hM : (∑' t, M Y t) < ⊤ := hMass
    have hC : C < ⊤ := by dsimp only [C]; finiteness
    have hF : F < ⊤ := by dsimp only [F]; finiteness
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top hC (ENNReal.add_lt_top.mpr ⟨hF,?_⟩)) hM
    exact ENNReal.mul_lt_top (by finiteness) hM
  apply Summable.of_enorm
  rw [ENNReal.tsum_sigma']
  exact (((ENNReal.le_tsum r).trans hBound).trans_lt hTop).ne

/-- The contracted part of the difference of two grouped plane steps is
priced on their common word labels. The singleton is handled by the
common relevant rows in the staged plane budget. -/
theorem finiteWindowGroupedContractedContact_differenceMassAtRatio_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (z : ℂ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z‖ ≤ 1/4 →
      ∀ (κ ρ : ℝ), 0 < κ → κ ≤ κ₀ → 16 * Real.sqrt Γ ≤ ρ →
      ∀ U V : SelectedPlaneWords,
      let word (Y : SelectedPlaneWords) (p : SelectedScalarInputWord) := Y p.1.val 0 p.2 Fin.elim0
      (∀ p, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(word U p).variation) < ⊤) →
      (∀ p, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(word V p).variation) < ⊤) →
      ∀ lab : NativePositionLocalLabel 0,
        lab = .inr nativePositionLocalQuarticColors ∨ nativePositionLocalWordLabels.degree 0 lab = 2 →
      let mass (p : SelectedScalarInputWord) := nativePositionPlaneLabelMass κ ρ R
        (selectedPlaneDirections ∘ p.2)
      let E := ∑' p, max (mass p (word U p)) (mass p (word V p))
      let Δ := ∑' p, mass p (word U p - word V p)
      ENNReal.ofReal θ * E ≤ 1/2 →
      (∑' r : ℕ, ∑' p : Fin (r+1) → SelectedScalarInputWord,
        ∑' b : {b : FiniteWindowPositiveCut p // 0 < (finiteWindowGroupedCut p b).pairs},
          ‖finiteWindowGroupedPlaneOrdinaryContact D z 1 j U lab ⟨r,p,b.val⟩ -
            finiteWindowGroupedPlaneOrdinaryContact D z 1 j V lab ⟨r,p,b.val⟩‖ₑ) ≤
        (24 * ENNReal.ofReal (((ρ/2)^4)⁻¹) + 72 * ENNReal.ofReal (((ρ/2)^2)⁻¹)) *
          (5 * ENNReal.ofReal (16*Γ/ρ^2) + 560 * ENNReal.ofReal θ * E) * Δ := by
  obtain ⟨θ,Γ,κ₀,hθ,hΓ,hκ₀,hCuts⟩ := selectedPositionPlaneOrdinaryCutContact_differenceMassAtRatio_le P
  refine ⟨θ,Γ,κ₀,hθ,hΓ,hκ₀,?_⟩
  intro i g j z D R hg hz κ ρ hκ hCap hρ U V word hU hV lab hLab mass E Δ hSmall
  let labels : NativePositionWordLabels (fun _ => SelectedScalarInputWord) :=
    ⟨fun _ p => p.1.val, fun _ p => Prod.fst ∘ p.2, fun _ p => selectedPlaneDirections ∘ p.2,
      fun _ p => p.1.property.1, fun _ p => p.1.property.2⟩
  let rows (Y : SelectedPlaneWords) : NativePositionWords labels :=
    Fin.cases (motive := fun m => ∀ p : SelectedScalarInputWord, VM p.1.val m.val)
      (word Y) (fun _ _ => 0)
  have hU₀ (p : SelectedScalarInputWord) :
      (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(rows U 0 p).variation) < ⊤ := hU p
  have hV₀ (p : SelectedScalarInputWord) :
      (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(rows V 0 p).variation) < ⊤ := hV p
  have h := hCuts i g j z hg hz κ ρ hκ hCap hρ labels (rows U) (rows V)
    (fun p l => selectedPlaneDirections_length_le_two (p.2 l)) hU₀ hV₀ lab hLab hSmall
  refine le_trans ?_ h
  refine ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun p => ?_
  let cut : {b : FiniteWindowPositiveCut p // 0 < (finiteWindowGroupedCut p b).pairs} ≃
      {K : NativePositionRetainedSubset (fun k => (p k).1.val)
        (fun k => Prod.fst ∘ (p k).2) // 0 < K.pairs} :=
    Equiv.subtypeEquiv (nativePositionRetainedSubsetSlotsEquiv
      (fun k => (p k).1.property.1) (fun k => Prod.fst ∘ (p k).2)) (fun _ => Iff.rfl)
  rw [← cut.tsum_eq]
  apply le_of_eq
  apply tsum_congr
  intro b
  have hRead (Y : SelectedPlaneWords) :
      finiteWindowGroupedPlaneOrdinaryContact D z 1 j Y lab ⟨r,p,b.val⟩ =
        nativePositionPlaneOrdinaryCutContact labels (nativePositionShellGeometryPAtRatio D j z)
          lab (rows Y) p (cut b).val := by
    have hk : (fun k : Fin 0 => (k.elim0 : Σ _ : Fin (r+1), Fin 0)) = Fin.elim0 :=
      Subsingleton.elim _ _
    unfold finiteWindowGroupedPlaneOrdinaryContact finiteWindowGroupedOrdinaryCutAt
      nativePositionPlaneOrdinaryCutContact
    simp only [hk, Nat.cast_add, Nat.cast_one]
    rfl
  rw [hRead U, hRead V]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
