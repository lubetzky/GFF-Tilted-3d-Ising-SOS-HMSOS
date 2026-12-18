-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedSignedLocalReadouts
import TiltedIsing.Impl.RG.ReferenceTerminalTailClause
import TiltedIsing.Impl.RG.ReferenceUVTorusProjectedPairing
import all TiltedIsing.Impl.RG.ReferenceDensityTorusGreen
import TiltedIsing.Impl.Reference.NativeUVInputC3TopDisplacementMoment
import TiltedIsing.Impl.Reference.NativeUVInputC3TopAnchorMass
import TiltedIsing.Impl.Reference.NativeUVInputC3ShellIncrementNorm
import TiltedIsing.Impl.Reference.NativeUVInputScaleBounds
import TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.Reference.NativeSeedTransfer
import all TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledContactSigns
import TiltedIsing.Impl.Reference.C3QuarticRestartVolume
import TiltedIsing.Impl.Reference.C3SeedChiralitySupport
import Mathlib.Tactic

@[expose] public section

open Classical MeasureTheory Filter
open scoped Topology BigOperators
open TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.RG TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

noncomputable section

private theorem q9SeedZero (D : AdaptedInfraredCutoffData) (g : ℝ)
    (c : Fin 3 → Bool → ℂ) (V : State) (hs : RestoredSeed D g c (V 0)) {f : ℕ}
    (he : Even f) (hf : 0 < f) (β : ReceiverLegs f) (col : Fin 0 → Fin 3)
    (h : g = 0 ∨ ¬ ∀ i, (β i).2 = JetMultiIndex.zero) : V 0 f 0 β col = 0 := by
  obtain ⟨_, t, _, hseed⟩ := hs
  obtain ⟨A, _, hA⟩ := hseed f 0 he hf (by decide) β col
  ext E hE
  obtain ⟨ha, hsum⟩ := hA E hE
  have hz (r : ℕ) : A r E = 0 := by
    have heq (L : ℝ) :
        (if hL : 0 < L then seedOrder D g c t β col (.inl ⟨0,hf⟩) r E L hL
          else fun _ => 0) = fun _ => 0 := by
      split
      · funext M
        rcases h with rfl | hj
        · cases r with
          | zero => simp [seedOrder, nativeUVC3TopCoefficient_zeroCouplingOrder_at_zeroSources]
          | succ r => simp [seedOrder]
        · simp [seedOrder, hj]
      · rfl
    have ht := (ha r).2
    have h0 : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0) := tendsto_const_nhds
    simp only [heq, h0.limUnder_eq] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  simp only [hz] at hsum
  exact hsum.unique hasSum_zero

private def q9Ball (n : ℕ) : Set (Pos 2 1) :=
  {x | ‖x (.inl 0) - x (.inl 1)‖ < (n : ℝ)}

private theorem q9BallMeas (n : ℕ) : MeasurableSet (q9Ball n) :=
  measurableSet_lt (show Measurable (fun x : Pos 2 1 => ‖x (.inl 0) - x (.inl 1)‖) by
    fun_prop) measurable_const

private theorem q9SetEq (μ : VM 2 1) {A B : Set (Pos 2 1)} (ha : MeasurableSet A)
    (hb : MeasurableSet B) (h : A =ᵐ[μ.variation] B) : μ A = μ B := by
  have hz (E : Set (Pos 2 1)) (he : MeasurableSet E) (h0 : μ.variation E = 0) :
      μ E = 0 := (VectorMeasure.variation_apply_eq_zero he).mp h0 E (Set.Subset.refl _) he
  obtain ⟨h₁,h₂⟩ := ae_eq_set.mp h
  have hh := VectorMeasure.of_sdiff_of_sdiff_eq_zero ha hb (hz _ (hb.diff ha) h₂)
  rwa [hz _ (ha.diff hb) h₁, zero_add, eq_comm] at hh

private theorem q9Wrap (T : ℝ) [Fact (0 < T)] (hT : 0 < T) (n : ℕ)
    (hn : (n : ℝ) < T/2) (μ : VM 2 1)
    (hc : ∀ᵐ x ∂μ.variation, x (.inl 1) = 0 ∧ ∀ i, ‖x i‖ ≤ T/2) :
    referenceUV_wrappedCoefficientReanchor T (.inl 0) μ (q9Ball n) = μ (q9Ball n) := by
  let o : Slots 2 1 := .inl 0
  let i : Slots 2 1 := .inl 1
  let F := referenceUV_wrapReanchor T o
  let P := referenceUV_positiveWrap T o
  let A := F ⁻¹' q9Ball n
  have hp : MeasurableSet P := referenceUV_positiveWrap_measurable T o
  have hf : Measurable F := referenceUV_wrapReanchor_measurable T o
  have ha : MeasurableSet A := hf (q9BallMeas n)
  have h : ∀ᵐ x ∂μ.variation, (x ∈ A ↔ x ∈ q9Ball n) ∧ (x ∈ A → x ∈ P) := by
    filter_upwards [hc] with x hx
    have hi : x i = 0 := hx.1
    have ho : F x o = 0 := by
      change referenceUV_squareCellLift T (referenceUV_toSquareTorus T (x o - x o)) = _
      rw [sub_self]
      exact referenceUV_squareCellLift_zero T
    have hb : ‖F x i‖ ≤ T/2 := by
      have hB := referenceUV_squareCellLift_mem_closedBall T
        (referenceUV_relativeTorusPositions T o x i)
      rw [Metric.mem_closedBall, dist_zero_right] at hB
      exact hB
    let w := referenceUV_wrapImages T o x
    have hw : x ∈ A ∨ x ∈ q9Ball n → w i = 0 := by
      change ‖F x o - F x i‖ < (n:ℝ) ∨ ‖x o - x i‖ < (n:ℝ) → _
      rw [ho, hi, zero_sub, norm_neg, sub_zero]
      intro hsmall
      by_contra hne
      have e : F x i = x i - x o + referenceUV_imageDisplacement T (w i) :=
        referenceUV_wrapReanchor_apply_eq_add_image T o x i
      have he : referenceUV_imageDisplacement T (w i) = F x i + x o := by
        rw [e, hi]; abel
      have hl := period_le_norm_nonzero_image T hT (w i) hne
      rw [he] at hl
      have hle := hl.trans (norm_add_le _ _)
      rcases hsmall with h' | h' <;> linarith [hx.2 o]
    have hnorm (hsmall : x ∈ A ∨ x ∈ q9Ball n) :
        ‖F x o - F x i‖ = ‖x o - x i‖ := by
      have e : F x i = x i - x o + referenceUV_imageDisplacement T (w i) :=
        referenceUV_wrapReanchor_apply_eq_add_image T o x i
      rw [ho, e, hw hsmall]
      have hz : referenceUV_imageDisplacement T 0 = 0 := by
        ext <;> simp [referenceUV_imageDisplacement]
      rw [hz, add_zero, zero_sub, neg_sub]
    constructor
    · constructor
      · intro h'
        change ‖x o - x i‖ < (n:ℝ)
        rw [← hnorm (.inl h')]
        exact h'
      · intro h'
        change ‖F x o - F x i‖ < (n:ℝ)
        rw [hnorm (.inr h')]
        exact h'
    · intro h'
      have hwo : w o = 0 := by
        change referenceUV_liftImageIndex T (x o - x o) (F x o) = 0
        simp [ho, referenceUV_liftImageIndex]
      change referenceUV_liftSign w = 1
      rw [referenceUV_liftSign, Fin.prod_univ_two]
      change referenceDensityTorusImageSign (w o) * referenceDensityTorusImageSign (w i) = 1
      simp [hwo, hw (.inl h'), referenceDensityTorusImageSign]
  change ((μ.restrict P - μ.restrict Pᶜ).map F) (q9Ball n) = _
  rw [VectorMeasure.map_apply _ hf (q9BallMeas n), sub_apply,
    VectorMeasure.restrict_apply _ hp ha, VectorMeasure.restrict_apply _ hp.compl ha]
  have ep : μ (A ∩ P) = μ (q9Ball n) := by
    apply q9SetEq μ (ha.inter hp) (q9BallMeas n)
    filter_upwards [h] with x hx
    exact propext ⟨fun h' => hx.1.mp h'.1, fun h' => ⟨hx.1.mpr h', hx.2 (hx.1.mpr h')⟩⟩
  have en : μ (A ∩ Pᶜ) = μ ∅ := by
    apply q9SetEq μ (ha.inter hp.compl) MeasurableSet.empty
    filter_upwards [h] with x hx
    exact propext ⟨fun h' => (h'.2 (hx.2 h'.1)).elim, fun h' => h'.elim⟩
  rw [ep, en, VectorMeasure.empty, sub_zero]

private theorem q9SwapTop (t : NativeUVC3TopDilation) (r : ℕ) (T s : ℝ) [Fact (0 < T)]
    (hT : 0 < T) (hs : 0 < s) (n : ℕ) (hn : max 1 (2*(n:ℝ)) < T)
    (M : ℕ) (χ : Fin 1 → Bool) (a : Fin 2 → Bool × Bool) :
    nativeUVC3TopCoefficient T s hT hs t 0 M r χ (a ∘ Equiv.swap 0 1) (.inl 0) (q9Ball n) =
    -nativeUVC3TopCoefficient T s hT hs t 0 M r χ a (.inl 0) (q9Ball n) := by
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let ρ := Equiv.refl (Fin 1)
  let o : Slots 2 1 := .inl 0
  let i : Slots 2 1 := .inl 1
  let F := fun x : Pos 2 1 => x ∘ σ.sumCongr ρ
  let U := nativeUVC3TopCoefficient T s hT hs t 0 M r χ (a ∘ σ) i
  let : Nonempty (Fin (r+1)) := ⟨0⟩
  obtain ⟨_,_,_,_,_,_,hPot⟩ := nativeUVTorusPotential_uniformBounds s 0 hs le_rfl
  have hv := (hPot T hT (lt_of_le_of_lt (le_max_left _ _) hn).le).continuous
  have he : nativeUVC3TopCoefficient T s hT hs t 0 M r χ (a ∘ σ) o (q9Ball n) =
      U (q9Ball n) := by
    rw [nativeUVC3TopCoefficient_wrapReanchor T s hT hs t 0 M hv (by decide) χ (a ∘ σ) i o]
    exact q9Wrap T hT n (by linarith [(max_lt_iff.mp hn).2]) U
      (nativeUVC3TopCoefficient_central_ae T s hT hs hv t 0 M χ (a ∘ σ) i)
  refine he.trans ?_
  let W := nativeUVC3TopOrderedCoefficient (r := r) (f := 2) (m := 1)
    T hT (nativeUVTorusPotential T s hT hs) t 0 M
  have hm : Measurable F := Measurable.of_eval fun _ => measurable_pi_apply _
  have hp : (σ.sumCongr ρ).symm o = i := by decide
  have hsg : (σ.sign : ℂ) = -1 := by
    simp [σ, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  have hpre : F ⁻¹' q9Ball n = q9Ball n := by
    ext x
    change ‖x (Sum.inl (σ 0)) - x (Sum.inl (σ 1))‖ < (n:ℝ) ↔
      ‖x (.inl 0) - x (.inl 1)‖ < (n:ℝ)
    rw [show σ 0 = 1 by decide, show σ 1 = 0 by decide, norm_sub_rev]
  have ee := referenceUV_symmetrizeCoefficient_map_permute W χ a o σ ρ
  rw [hp, hsg] at ee
  change referenceUV_symmetrizeCoefficient W (χ ∘ ρ) (a ∘ σ) i (q9Ball n) =
      -referenceUV_symmetrizeCoefficient W χ a o (q9Ball n)
  rw [ee, smul_apply, VectorMeasure.map_apply _ hm (q9BallMeas n), hpre]
  simp

private theorem q9NegViaUV (D : AdaptedInfraredCutoffData)
    {u v : (L : ℝ) → 0 < L → ℕ → ℂ} {a b : ℂ}
    (hu : ViaUV D 0 u a) (hv : ViaUV D 0 v b)
    (e : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ M, v L hL M = -u L hL M) : b = -a := by
  refine tendsto_nhds_unique hv.2 (hu.2.neg.congr' ?_)
  filter_upwards [e, eventually_gt_atTop (0:ℝ), packet9TorusSize_eventually D] with L he hL ht
  have h := hu.1 L ht
  simp only [dite_eq_left hL] at h ⊢
  exact ((h.neg.congr (fun M => (he hL M).symm)).limUnder_eq).symm

private theorem q9NegSeed (D : AdaptedInfraredCutoffData) (g : ℝ)
    (c : Fin 3 → Bool → ℂ) (V : State) (hs : RestoredSeed D g c (V 0))
    {f m : ℕ} (he : Even f) (hf : 0 < f) (hm : m ≤ 2) (col : Fin m → Fin 3)
    (a b : Fin f → Bool × Bool) (E : Set (Pos f m)) (hE : MeasurableSet E)
    (R : ℝ) (e : ∀ (t : NativeUVC3TopDilation) (r : ℕ) (T s : ℝ) [Fact (0 < T)]
      (hT : 0 < T) (hs : 0 < s), R < T → ∀ M (χ : Fin m → Bool),
      nativeUVC3TopCoefficient T s hT hs t 0 M r χ b (.inl ⟨0,hf⟩) E =
      -nativeUVC3TopCoefficient T s hT hs t 0 M r χ a (.inl ⟨0,hf⟩) E) :
    V 0 f m (fun i => (b i, JetMultiIndex.zero)) col E =
    -V 0 f m (fun i => (a i, JetMultiIndex.zero)) col E := by
  obtain ⟨_, t, _, hseed⟩ := hs
  obtain ⟨A, _, hA⟩ := hseed f m he hf hm (fun i => (a i, JetMultiIndex.zero)) col
  obtain ⟨B, _, hB⟩ := hseed f m he hf hm (fun i => (b i, JetMultiIndex.zero)) col
  obtain ⟨ha, sa⟩ := hA E hE
  obtain ⟨hb, sb⟩ := hB E hE
  refine sb.unique (sa.neg.congr_fun fun r => ?_)
  refine q9NegViaUV D (ha r) (hb r) ?_
  have hlim : Tendsto (fun L : ℝ => packet7InitialRadius D / 2 * L) atTop atTop :=
    Tendsto.const_mul_atTop (packet7C3PositionScale_pos D) tendsto_id
  filter_upwards [hlim.eventually (eventually_gt_atTop R)] with L hT
  intro hL M
  let : Fact (0 < packet7InitialRadius D / 2 * L) :=
    ⟨mul_pos (packet7C3PositionScale_pos D) hL⟩
  have hχ := e t r _ _ (mul_pos (packet7C3PositionScale_pos D) hL)
    (packet7C3PositionScale_pos D) hT M
  simp [seedOrder, hχ, Finset.sum_neg_distrib]

theorem q9MarkedSwap_of_seed (D : AdaptedInfraredCutoffData) (g : ℝ)
    (c : Fin 3 → Bool → ℂ) (V : State) (hs : RestoredSeed D g c (V 0))
    (col : Fin 1 → Fin 3) (a : Fin 2 → Bool × Bool) :
    V 0 2 1 (fun i => (a (Equiv.swap 0 1 i), JetMultiIndex.zero)) col Set.univ =
    -V 0 2 1 (fun i => (a i, JetMultiIndex.zero)) col Set.univ := by
  have ht (μ : VM 2 1) : Tendsto (fun n => μ (q9Ball n)) atTop (𝓝 (μ Set.univ)) := by
    have hm : Monotone q9Ball := by
      intro i j hij x hx
      change ‖x (.inl 0) - x (.inl 1)‖ < (i : ℝ) at hx
      change ‖x (.inl 0) - x (.inl 1)‖ < (j : ℝ)
      exact hx.trans_le (Nat.cast_le.mpr hij)
    have hu : (⋃ n, q9Ball n) = Set.univ := by
      ext x
      exact iff_of_true (Set.mem_iUnion.mpr (exists_nat_gt ‖x (.inl 0) - x (.inl 1)‖))
        (Set.mem_univ _)
    simpa only [hu] using VectorMeasure.tendsto_vectorMeasure_iUnion_atTop_nat (v := μ) hm q9BallMeas
  refine tendsto_nhds_unique (ht _) ((ht _).neg.congr fun n => Eq.symm ?_)
  exact q9NegSeed D g c V hs (f := 2) (m := 1) (by decide) (by decide) (by decide)
    col a (a ∘ Equiv.swap 0 1) _ (q9BallMeas n) (max 1 (2*(n:ℝ)))
      (fun t r T s _ hT hp hn M χ => q9SwapTop t r T s hT hp n hn M χ a)

theorem q9ChargedPair_zero_of_seed (D : AdaptedInfraredCutoffData) (g : ℝ)
    (c : Fin 3 → Bool → ℂ) (V : State) (hs : RestoredSeed D g c (V 0))
    (β : ReceiverLegs 2) (col : Fin 0 → Fin 3) (ω : Bool)
    (hc : (∑ i, if (β i).1.1 = ω then (if (β i).1.2 then (1 : ℤ) else -1) else 0) ≠ 0) :
    V 0 2 0 β col = 0 := by
  obtain ⟨_, t, _, hseed⟩ := hs
  obtain ⟨A, _, hA⟩ := hseed 2 0 (by decide) (by decide) (by decide) β col
  ext E hE
  obtain ⟨ha, hsum⟩ := hA E hE
  have hz (r : ℕ) : A r E = 0 := by
    have hlim : Tendsto (fun L : ℝ => packet7InitialRadius D / 2 * L) atTop atTop :=
      Tendsto.const_mul_atTop (packet7C3PositionScale_pos D) tendsto_id
    refine tendsto_nhds_unique (ha r).2 (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop (0:ℝ), hlim.eventually (eventually_ge_atTop 1)]
      with L hL hT
    let s := packet7InitialRadius D / 2
    have hS := packet7C3PositionScale_pos D
    let : Fact (0 < s * L) := ⟨mul_pos hS hL⟩
    have he (M : ℕ) (χ : Fin 0 → Bool) :
        nativeUVC3TopCoefficient (s * L) s (mul_pos hS hL) hS t 0 M r χ
          (fun i => (β i).1) (.inl 0) = 0 := by
      cases r with
      | zero => exact nativeUVC3TopCoefficient_zeroCouplingOrder_at_zeroSources _ _ _ _ _ _ _ _ _ _
      | succ r =>
        exact packet7C3TopCoefficient_eq_zero_of_retainedChiralityCharge
          (by omega) _ _ _ _ hT t 0 M χ (fun i => (β i).1) (.inl 0) ω hc
    have ht : Tendsto (fun M => seedOrder D g c t β col (.inl 0) r E L hL M)
        atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr fun M => ?_
      dsimp [s] at he
      simp [seedOrder, he]
    simp only [dite_eq_left hL]
    exact ht.limUnder_eq.symm
  simp only [hz] at hsum
  exact hsum.unique hasSum_zero

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
