-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ContinuumProjectedHistory
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedSlots
public import TiltedIsing.Impl.RG.ReferenceUVContractionProduct
import TiltedIsing.Impl.RG.ReferencePlanarEndpointLimit
import TiltedIsing.Impl.RG.TorusFirstStepImageLineLiftEquiv
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellTreeIntegral
import Mathlib.Tactic

/-! # Weighted signed coefficient of a connected centered bilinear -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem steinerWeight_zero_positions {I : Type*} [Fintype I] [Nonempty I] (κ : ℝ) :
    ENNReal.ofReal (referenceUV_steinerTupleWeight κ (fun _ : I => (0 : ℝ × ℝ))) = 1 := by
  classical
  unfold referenceUV_steinerTupleWeight
  rw [Finset.image_const Finset.univ_nonempty]
  simp [referenceUV_steinerWeight, referenceUV_steinerLength_singleton]

private theorem integrable_of_pinned_section_bound {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (η : Measure X) [IsFiniteMeasure η]
    (m : Measure Y) [SigmaFinite m] (F : X × Y → ℂ) (hF : Measurable F)
    (C : ℝ≥0∞) (hC : C < ⊤) (hmass : ∀ v, (∫⁻ y, ‖F (v,y)‖ₑ ∂m) ≤ C) :
    Integrable F (η.prod m) := by
  refine ⟨hF.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
  rw [lintegral_prod _ hF.enorm.aemeasurable]
  exact ((lintegral_mono hmass).trans_eq (lintegral_const C)).trans_lt
    (ENNReal.mul_lt_top hC (measure_lt_top η _))

private theorem bilinearRelativePosition {J : Type*} [DecidableEq J]
    (label : Fin 2 ≃ J) (pos : Fin 2 → ℝ × ℝ) {pin mov : Fin 2}
    (hne : pin ≠ mov) (h : J) :
    pos (label.symm h) - pos pin =
      if h = label mov then pos mov - pos pin else 0 := by
  have hcases : label.symm h = pin ∨ label.symm h = mov := by omega
  rcases hcases with hp | hm
  · have hh : h = label pin := (label.apply_symm_apply h).symm.trans (congrArg label hp)
    have hn : h ≠ label mov := hh ▸ (fun he => hne (label.injective he))
    rw [hp, sub_self, ite_eq_right hn]
  · have hh : h = label mov := (label.apply_symm_apply h).symm.trans (congrArg label hm)
    rw [hm, ite_eq_left hh]

private theorem pinnedHistoryPushforward_rootFrame
    {r : ℕ} {J : Fin r → Type*} [∀ i, Fintype (J i)]
    {O : Type*} [Fintype O] (root : Fin r) (out : O → Σ i, J i) (anchor : O)
    (η : VectorMeasure (∀ i, J i → ℝ × ℝ) ℂ) [IsFiniteMeasure η.variation]
    (F : ((Σ i, J i) → ℝ × ℝ) → ℂ)
    (htrans : ∀ a (d : ℝ × ℝ), F (fun k => a k - d) = F a)
    (v : J root → ℝ × ℝ) (d : ℝ × ℝ) :
    let X := ∀ i, J i → ℝ × ℝ
    let Y := Fin r → ℝ × ℝ
    let p (u : J root → ℝ × ℝ) (a : X × Y) (k : Σ i, J i) :=
      (if h : k.1 = root then u (h ▸ k.2) else a.1 k.1 k.2) + a.2 k.1
    let keep u (a : X × Y) (o : O) := p u a (out o) - p u a (out anchor)
    let D u (a : X × Y) := F (p u a)
    let m := referencePlanar_pinnedPi root
    let v' := fun h => v h - d
    Measurable (D v) → Measurable (D v') →
    Integrable (D v) (η.variation.prod m) → Integrable (D v') (η.variation.prod m) →
    pinnedHistoryPushforward η m (D v) (keep v) =
      pinnedHistoryPushforward η m (D v') (keep v') := by
  classical
  intro X Y p keep D m v' hDv hDv' hIv hIv'
  let f (a : X) (k : Fin r) (h : J k) := if hk : k = root then v (hk ▸ h) else a k h
  have hf (k : Fin r) (h : J k) : Measurable (fun a => f a k h) := by
    unfold f
    split
    · exact measurable_const
    · exact (measurable_pi_apply h).comp (measurable_pi_apply k)
  have hp (b : ℝ × ℝ) (a : X × Y) (k : Σ i, J i) :
      f a.1 k.1 k.2 - (if k.1 = root then b else 0) + a.2 k.1 =
        p (fun h => v h - b) a k := by
    by_cases hk : k.1 = root <;> simp [p, f, hk]
  have h := pinnedHistoryPushforward_reanchor η root f hf out anchor F htrans d
  simp only [hp, sub_zero] at h
  exact (h hDv' hDv hIv' hIv).symm

/-- The signed difference of the original displaced and contact
coefficients is a finite measure in the retained relative positions.
The source block is a bilinear and the history contains at least one
ordinary block. Its projected spatial mass pays the atom's first
moment through one selected spanning-line displacement. The comparison
uses the original ordered BBF densities and the same retained labels
at both endpoints (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem absorbedPlanarShell_centeredProjectedHistory_measure
    (P : GMT20Parameters) {c : ℝ} (hc : 0 < c) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ 1 / 2 → ∀ (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r q d n t : ℕ} (hr : 0 < r) {J : Fin (r+1) → Type*}
        [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)] [Nonempty (Fin t)]
        (root : Fin (r+1)) (label : Fin 2 ≃ J root)
        (S : Finset (ForestPair (Fin (r+1)))) (hS : S ∈ wickSpanningTrees)
        (pick : Fin q ⊕ (Fin q ⊕ Fin t) ↪ Σ i, J i)
        (χ ψ : Fin q → ℤˣ)
        (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
        (hb : A.blackVertex = fun k => (pick (.inl k)).1)
        (hw : A.whiteVertex = fun k => (pick (.inr (.inl k))).1)
        (H : JetKernelOneStepCompatibleHistories S.toList A.blackVertex A.whiteVertex)
        (anchor : Fin t) (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
        (x : (ℝ × ℝ) × (ℝ × ℝ))
        (μ : ∀ i, VectorMeasure (J i → ℝ × ℝ) ℂ) [∀ i, IsFiniteMeasure (μ i).variation],
        let s := ((2 : ℝ)^j)⁻¹
        let X := ∀ i, J i → ℝ × ℝ
        let Y := Fin (r+1) → ℝ × ℝ
        let pos : Fin 2 → ℝ × ℝ := ![x.1,x.2]
        let p (v : J root → ℝ × ℝ) (b : X × Y) (k : Σ i, J i) :=
          (if h : k.1 = root then v (h ▸ k.2) else b.1 k.1 k.2) + b.2 k.1
        let out (o : Fin t) := pick (.inr (.inr o))
        let keep v (b : X × Y) (o : Fin t) := p v b (out o) - p v b (out anchor)
        let D v (b : X × Y) := referenceUV_markedDensity A id id e
          (absorbedPlanarShellCovariance P c j z (fun k => (χ k, p v b (pick (.inl k))))
            (fun k => (ψ k, p v b (pick (.inr (.inl k)))))) u S H.val
        let η := referenceUV_coefficientProduct μ
        let m := referencePlanar_pinnedPi root
        let ν := pinnedHistoryPushforward η m (D (pos ∘ label.symm)) (keep (pos ∘ label.symm)) -
          pinnedHistoryPushforward η m (D 0) (keep 0)
        let W (b : Fin t → ℝ × ℝ) :=
          ENNReal.ofReal (referenceUV_steinerTupleWeight κ (fun o => s • b o))
        let M (k : Fin (r+1)) := ∫⁻ v, ENNReal.ofReal
          (referenceUV_steinerTupleWeight κ (fun h => s • v h)) ∂(μ k).variation
        let K := ‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ n e)‖
        let Γ := (192 * c / (Real.pi ^ 2 * P.sqrtDisc)) * s
        (μ root).variation Set.univ ≤ 1 →
        IsFiniteMeasure ν.variation ∧
          (∫⁻ b, W b ∂ν.variation) ≤
            (∏ k ∈ Finset.univ.erase root, M k) *
              (continuumSourceJetWeight κ s x *
                ((ENNReal.ofReal B * ENNReal.ofReal (B/s)^(r-1)) *
                  ENNReal.ofReal ((‖x.1‖ + ‖x.2‖) * Γ^(q-r) * K))) := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, hsection⟩ := absorbedPlanarShell_centeredSelectedHistory_section_le P hc
  obtain ⟨B₀, κ₁, _, hκ₁, hbase⟩ := absorbedPlanarShell_placedHistory_weighted_le P hc
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro j z hz κ hκ hk r q d n t hr J _ _ _ root label S hS pick χ ψ A hb hw H anchor e u x μ _
    s X Y pos p out keep D η m ν W M K Γ hμ
  let b (i : Fin q) := pick (.inl i)
  let w (i : Fin q) := pick (.inr (.inl i))
  let H' : JetKernelOneStepCompatibleHistories S.toList
      (fun i => (pick (.inl i)).1) (fun i => (pick (.inr (.inl i))).1) :=
    ⟨H.val, by simpa only [← hb, ← hw] using H.property⟩
  obtain ⟨mark, black, pin, mov, hne, hblack, hwhite, hkeep⟩ :=
    centeredBilinearHistory_exists_projectedDisplacement hr root label S hS pick H' pos
  let δ := pos mov - pos pin
  let Δ (k : Fin (r+1)) (h : J k) := if (⟨k,h⟩ : Σ i, J i) = ⟨root,label mov⟩ then δ else 0
  let v (a : X) (k : Fin (r+1)) (h : J k) := if k = root then 0 else a k h
  let pos' : J root → ℝ × ℝ := fun h => pos (label.symm h) - pos pin
  have hroot (a : X) (h : J root) : v a root h = 0 := by simp [v]
  have hΔroot (h : J root) : Δ root h = 0 ∨ Δ root h = δ := by
    unfold Δ
    split_ifs <;> simp
  have hΔout (k : Fin (r+1)) (hk : k ≠ root) (h : J k) : Δ k h = 0 :=
    ite_eq_right (fun he => hk (congrArg Sigma.fst he))
  have hpos' (a : X × Y) (k : Σ i, J i) :
      p pos' a k = p 0 a k + Δ k.1 k.2 := by
    rcases k with ⟨k,h⟩
    by_cases hk : k = root
    · subst k
      have hp0 (u₀ : J root → ℝ × ℝ) : p u₀ a ⟨root,h⟩ = u₀ h + a.2 root := by
        simp [p]
      rw [hp0, hp0]
      simp only [Pi.zero_apply, zero_add, pos', Δ, Sigma.ext_iff, heq_eq_eq, true_and, δ]
      rw [bilinearRelativePosition label pos hne h, add_comm]
    · simp only [p, dite_eq_right hk, hΔout _ hk, add_zero]
  have hkeep' : keep pos' = keep 0 := by
    funext a o
    have hout (i : Fin t) : Δ (out i).1 (out i).2 = 0 := hkeep i
    simp only [keep, hpos', hout, add_zero]
  have : IsFiniteMeasure η.variation := referenceUV_coefficientProduct_finite μ
  have (i : Fin (r+1)) : SigmaFinite (if i = root then Measure.dirac (0 : ℝ × ℝ) else volume) := by
    split_ifs <;> infer_instance
  have : SigmaFinite m := by unfold m referencePlanar_pinnedPi; infer_instance
  have hp (a : J root → ℝ × ℝ) (k : Σ i, J i) :
      Continuous (fun y : X × Y => p a y k) := by
    unfold p
    split
    · fun_prop
    · have hx : Continuous (fun y : X × Y => y.1 k.1) :=
        (continuous_apply k.1).comp continuous_fst
      exact ((continuous_apply k.2).comp hx).add
        ((continuous_apply k.1).comp continuous_snd)
  let F (a : (Σ i, J i) → ℝ × ℝ) := referenceUV_markedDensity A id id e
    (absorbedPlanarShellCovariance P c j z (fun k => (χ k, a (b k)))
      (fun k => (ψ k, a (w k)))) u S H.val
  have hF : Continuous F := by
    apply referenceUV_markedDensity_continuous A e u _ _ S hS H.val
    intro i l
    simp only [absorbedPlanarShellCovariance, Matrix.of_apply, absorbedPlanarShellEntry]
    split
    · exact ((P.continuous_planarShell_scale c hc j (hz.trans_lt (by norm_num)) (χ i)).comp
        ((continuous_apply (b i)).sub (continuous_apply (w l)))).neg
    · exact continuous_const
  have hFtrans (a : (Σ i, J i) → ℝ × ℝ) (d : ℝ × ℝ) :
      F (fun k => a k - d) = F a := by
    unfold F
    congr 1
    ext i l : 1
    simp [absorbedPlanarShellCovariance, absorbedPlanarShellEntry, sub_sub_sub_cancel_right]
  have hD (a : J root → ℝ × ℝ) : Measurable (D a) :=
    (hF.comp (continuous_pi (hp a))).measurable
  have hki (a : J root → ℝ × ℝ) : Measurable (keep a) :=
    (continuous_pi fun o => (hp a (out o)).sub (hp a (out anchor))).measurable
  have hI (a : J root → ℝ × ℝ) : Integrable (D a) (η.variation.prod m) := by
    let C := ENNReal.ofReal (B₀/s)^r * ENNReal.ofReal (K * Γ^(q-S.toList.length))
    refine integrable_of_pinned_section_bound η.variation m (D a) (hD a) C (by finiteness) ?_
    intro f
    let y (k : Fin (r+1)) (h : J k) := if hk : k = root then a (hk ▸ h) else f k h
    have hh := hbase j z hz 0 0 le_rfl hκ₁.le le_rfl (by positivity)
      root S hS b w χ ψ A hb hw H y out e u
    simpa only [s, b, w, D, p, y, m, C, K, Γ, div_eq_mul_inv, absorbedPlanarShellCovariance,
      zero_smul, steinerWeight_zero_positions, one_mul, Finset.prod_const_one] using hh
  have hreanchor :
      pinnedHistoryPushforward η m (D (pos ∘ label.symm)) (keep (pos ∘ label.symm)) =
        pinnedHistoryPushforward η m (D pos') (keep pos') := by
    exact pinnedHistoryPushforward_rootFrame root out anchor η F hFtrans
      (pos ∘ label.symm) (pos pin) (hD _) (hD pos') (hI _) (hI pos')
  have hν : ν = pinnedHistoryPushforward η m (D pos') (keep 0) -
      pinnedHistoryPushforward η m (D 0) (keep 0) := by
    change _ - _ = _
    rw [hreanchor, hkeep']
  have hW : Measurable W := ((referenceUV_steinerTupleWeight_continuous κ).measurable.comp
    (by fun_prop)).ennreal_ofReal
  let G (k : Fin (r+1)) (y : J k → ℝ × ℝ) :=
    if k = root then 1 else ENNReal.ofReal (referenceUV_steinerTupleWeight κ (fun h => s • y h))
  have hG (k : Fin (r+1)) : Measurable (G k) := by
    unfold G
    split
    · exact measurable_const
    · exact ((referenceUV_steinerTupleWeight_continuous κ).measurable.comp
        (by fun_prop)).ennreal_ofReal
  let factor := continuumSourceJetWeight κ s x *
    ((ENNReal.ofReal B * ENNReal.ofReal (B/s)^(r-1)) *
      ENNReal.ofReal ((‖x.1‖ + ‖x.2‖) * Γ^(q-r) * K))
  have hsec (a : X) :
      (∫⁻ y, ‖D pos' (a,y) - D 0 (a,y)‖ₑ * W (keep 0 (a,y)) ∂m) ≤
        (∏ k, G k (a k)) * factor := by
    have hzero (y : X × Y) (k : Σ i, J i) :
        p 0 y k = v y.1 k.1 k.2 + y.2 k.1 := by
      by_cases hh : k.1 = root <;> simp [p, v, hh]
    have hshift (y : X × Y) (k : Σ i, J i) :
        p pos' y k = v y.1 k.1 k.2 + Δ k.1 k.2 + y.2 k.1 := by
      rw [hpos', hzero, add_right_comm]
    have he : (∏ k, G k (a k)) = ∏ k ∈ Finset.univ.erase root,
        ENNReal.ofReal (referenceUV_steinerTupleWeight κ (fun h => s • v a k h)) := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ root)]
      simp only [G, ite_eq_left rfl, mul_one]
      refine Finset.prod_congr rfl fun k hk => ?_
      simp [Finset.ne_of_mem_erase hk, v]
    rw [he]
    simp_rw [mul_comm (‖D pos' (a, _) - D 0 (a, _)‖ₑ)]
    have hh := hsection j z hz κ hκ hk root S hS b w χ ψ A hb hw H (v a) Δ out anchor
      e u mark black x pin mov (hroot a) hΔroot hΔout hblack hwhite hkeep
    simpa only [s, pos, b, w, D, hshift, hzero, W, keep, m, factor, K, Γ,
      wickSpanningTrees_toList_length S hS] using hh
  rw [hν]
  have := (pinnedHistoryPushforward_spec η m _ (hD pos') (hI pos') _ (hki 0)).1
  have := (pinnedHistoryPushforward_spec η m _ (hD 0) (hI 0) _ (hki 0)).1
  refine ⟨isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le, ?_⟩
  refine (pinnedHistoryPushforward_sub_variation_le_of_sections η m _ _ (hD pos') (hD 0)
    (hI pos') (hI 0) _ (hki 0) W hW _ (Finset.measurable_prod _ fun k _ =>
      (hG k).comp (measurable_pi_apply k)) factor hsec).trans ?_
  apply mul_le_mul' _ le_rfl
  refine (lintegral_mono' (referenceUV_coefficientProduct_variation_le μ) le_rfl).trans ?_
  change (∫⁻ a : X, ∏ k, G k (a k) ∂Measure.pi (fun k => (μ k).variation)) ≤
    ∏ k ∈ Finset.univ.erase root, M k
  rw [lintegral_pi_mul (fun k => (μ k).variation) G hG]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ root)]
  have hrootG : (∫⁻ y, G root y ∂(μ root).variation) ≤ 1 := by
    simpa only [G, ite_eq_left rfl, lintegral_one] using hμ
  refine (mul_le_mul' (Finset.prod_le_prod fun k hk => ?_) hrootG).trans_eq (mul_one _)
  simp [G, M, Finset.ne_of_mem_erase hk]

end TiltedIsing.Impl.Reference.Packet7R1
