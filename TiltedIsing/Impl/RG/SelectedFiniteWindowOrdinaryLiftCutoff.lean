-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryLiftLimit
import all TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryLiftLimit
import all TiltedIsing.Impl.RG.SelectedFiniteWindowLocalLift
import all TiltedIsing.Impl.RG.FiniteWindowLiftMajorant
import all TiltedIsing.Impl.Reference.NativeUVInputC3DisplacementLimit
import TiltedIsing.Impl.Reference.NativeUVInputC3TopPositiveIterated
import all TiltedIsing.Impl.RG.ReferenceUVTorusDilationMeasure

/-! # Fixed-period cutoff convergence of the ordinary seed -/

public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- At fixed physical period the actual ordinary torus row converges in
signed variation as its UV cutoff tends to infinity. The canonical
cutoff limit is transported back to the original physical positions. -/
theorem finiteWindow_ordinaryTorus_cutoff_tendsto_etvDist
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 1 ≤ L)
    (hSize : 1 ≤ (packet7InitialRadius D / 2) * L)
    (r f : ℕ) (hr : 0 < r) (hf : 2 ≤ f) (he : Even f)
    (β : Fin f → Bool × Bool) (o : Slots f 0) :
    let hL₀ : 0 < L := zero_lt_one.trans_le hL
    ∃ U : VM f 0, Tendsto (fun N : ℕ =>
      VectorMeasure.etvDist (lift ⟨D,L,hL₀,N⟩ r Fin.elim0 β o).torus U) atTop (𝓝 0) := by
  intro hL₀
  let s := packet7InitialRadius D / 2
  have hs : 0 < s := packet7InitialRadius_half_pos D
  let K : Set ℝ := {s}
  have hpos : K ⊆ Ioi 0 := singleton_subset_iff.mpr hs
  let u : K := ⟨s,mem_singleton _⟩
  let T : {T : ℝ // 1 ≤ T} := ⟨s*L,hSize⟩
  let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  have hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
    unfold ε
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  obtain ⟨_,k,hk,top,htop⟩ := packet7C3_selectedTopCarrier D
  obtain ⟨κ,hκ,γ,hγ,H⟩ :=
    nativeUVC3Top_positiveCoefficient_iterated_on_compact K isCompact_singleton hpos ε hε hsmall top
  obtain ⟨U,_,A,hA,hCut,_⟩ := H 0 0 f hf Fin.elim0 β o
  let C (M : ℕ) := (lift ⟨D,L,hL₀,M⟩ r Fin.elim0 β o).torus
  let d : ℝ := (-(s / (packet7C3Parameters D).sqrtDisc)) ^ ((4*r-f)/2) *
    ((s^2)^r * (s⁻¹^2)^(2*r-1))
  let G : Pos f 0 → Pos f 0 := fun x => s⁻¹ • x
  let G' : Pos f 0 → Pos f 0 := fun x => s • x
  let Z := d • U u T r
  let a := (ENNReal.ofReal γ)^r
  have ha : a ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hγ).ne'
  have hat : a ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  let N (M : ℕ) := ((M : ℤ)-k-1).toNat
  have hN : Tendsto N atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [eventually_ge_atTop ((n : ℤ)+k+1).toNat] with M hM
    have hM' : (n : ℤ)+k+1 ≤ (M : ℤ) := by omega
    change n ≤ ((M : ℤ)-k-1).toNat
    omega
  refine ⟨Z.map G,?_⟩
  have hBound : ∀ᶠ M in atTop, VectorMeasure.etvDist (C M) (Z.map G) ≤
      (‖(d : ℂ)‖ₑ * (a⁻¹ * A)) * (3/4 : ℝ≥0∞)^(N M) := by
    filter_upwards [hN.eventually_ge_atTop 1] with M hM
    have hCutEq : (M : ℤ) = (N M : ℤ) + k + 1 := by
      change 1 ≤ ((M : ℤ)-k-1).toNat at hM
      change (M : ℤ) = (((M : ℤ)-k-1).toNat : ℤ) + k + 1
      omega
    let hT₀ := mul_pos hs hL₀
    let : Fact (0 < T.val) := ⟨hT₀⟩
    let Y := nativeUVC3TopCoefficient T u hT₀ (hpos u.property) top 0 (N M)
      r Fin.elim0 β o
    have hTransport : (C M).map G' = d • Y :=
      finiteWindow_ordinaryTorus_map_smul ⟨D,L,hL₀,M⟩ r hr he β o k top (N M) hM
        hL hSize hCutEq hk (by intro n; rw [hCutEq]; exact htop L hL₀ (N M) n)
    have hC : a * VectorMeasure.etvDist (U u T r) Y ≤ A * (3/4 : ℝ≥0∞)^(N M) := by
      have h := hCut u T top (N M) (Nat.zero_le _)
      refine (mul_le_mul' le_rfl (show (U u T r - Y).variation univ ≤ _ from ?_)).trans
        ((ENNReal.le_tsum r).trans (by simpa only [Nat.sub_zero] using h))
      rw [← lintegral_one]
      exact lintegral_mono fun x => nativeUVWeight_one_le κ hκ.le _
    have hErr := mul_le_mul' (le_refl (a := a⁻¹)) hC
    rw [← mul_assoc, ENNReal.inv_mul_cancel ha hat, one_mul, ← mul_assoc] at hErr
    have hRead : VectorMeasure.etvDist ((C M).map G') Z ≤
        (‖(d : ℂ)‖ₑ * (a⁻¹ * A)) * (3/4 : ℝ≥0∞)^(N M) := by
      rw [hTransport, VectorMeasure.etvDist_comm]
      simp only [Z, vreal_smul_eq, VectorMeasure.etvDist, ← smul_sub,
        VectorMeasure.variation_smul, Measure.smul_apply, ENNReal.smul_def,
        smul_eq_mul, ← enorm_eq_nnnorm]
      exact (mul_le_mul' (le_refl (a := ‖(d : ℂ)‖ₑ)) hErr).trans_eq (mul_assoc _ _ _).symm
    have hBack : ((C M).map G').map G = C M := by
      ext E hE
      rw [VectorMeasure.map_apply _ (measurable_const_smul _) hE,
        VectorMeasure.map_apply _ (measurable_const_smul _) (hE.preimage (measurable_const_smul _)),
        ← Set.preimage_comp, show G ∘ G' = id from funext
          (fun x => by simp [G,G',smul_smul,hs.ne']), Set.preimage_id]
    calc
      _ ≤ VectorMeasure.etvDist ((C M).map G') Z := by
        have h := etvDist_map_le_of_measurable G (measurable_const_smul _) ((C M).map G') Z
        rwa [hBack] at h
      _ ≤ _ := hRead
  have hθ : (3/4 : ℝ≥0∞) < 1 := by
    apply (ENNReal.toReal_lt_toReal (ENNReal.div_ne_top (by norm_num) (by norm_num))
      ENNReal.one_ne_top).mp
    norm_num [ENNReal.toReal_div]
  have hc : ‖(d : ℂ)‖ₑ * (a⁻¹ * A) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr ha) hA)
  have hGeom := ENNReal.Tendsto.const_mul
    ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hθ).comp hN) (Or.inr hc)
  rw [mul_zero] at hGeom
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hGeom
    (Eventually.of_forall fun _ => zero_le) hBound

/-- Fixed-period signed variation convergence of the actual minimizing-tree
lift, with the same cutoff limits as its projected torus rows. -/
theorem finiteWindow_ordinaryLift_cutoff_tendsto_etvDist
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 1 ≤ L)
    (hSize : 1 ≤ (packet7InitialRadius D / 2) * L)
    (r f : ℕ) (hr : 0 < r) (hf : 2 ≤ f) (he : Even f)
    (β : Fin f → Bool × Bool) (o : Slots f 0) :
    let w (N : ℕ) : Window := ⟨D,L,zero_lt_one.trans_le hL,N⟩
    ∃ U : Slots f 0 → VM f 0, (∀ k, IsFiniteMeasure (U k).variation) ∧
      (∀ k, Tendsto (fun N => VectorMeasure.etvDist (lift (w N) r Fin.elim0 β k).torus
        (U k)) atTop (𝓝 0)) ∧
      Tendsto (fun N => VectorMeasure.etvDist (lift (w N) r Fin.elim0 β o).plane
        (((f : ℕ) : ℂ)⁻¹ • ∑ k, (treeLift L k (U k)).map (referenceUV_reanchor o)))
        atTop (𝓝 0) := by
  classical
  intro w
  choose U hU using fun k : Slots f 0 =>
    finiteWindow_ordinaryTorus_cutoff_tendsto_etvDist D hL hSize r f hr hf he β k
  let C (N : ℕ) (k : Slots f 0) := (lift (w N) r Fin.elim0 β k).torus
  let : Fact (0 < L) := ⟨zero_lt_one.trans_le hL⟩
  have hFinC (N : ℕ) (k : Slots f 0) : IsFiniteMeasure (C N k).variation := by
    let M (γ : Fin 0 → Bool) (α : Fin f → Bool × Bool) (i : Slots f 0) : VM f 0 :=
      referenceUV_wrappedCoefficientReanchor L i (ordered (w N) r γ α i)
    have hM γ α i : IsFiniteMeasure (M γ α i).variation := by
      let : IsFiniteMeasure (ordered (w N) r γ α i).variation :=
        ordered_finiteVariation (w N) r γ α i hL
      exact isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le L i _)
    exact referenceUV_symmetrizeCoefficient_finiteVariation M hM Fin.elim0 β k
  have hFinU (k : Slots f 0) : IsFiniteMeasure (U k).variation := by
    obtain ⟨N,hN⟩ := ((hU k).eventually_lt_const ENNReal.zero_lt_top).exists
    let : IsFiniteMeasure (C N k).variation := hFinC N k
    exact finiteVariation_of_etvDist_lt_top _ (C N k) (by rwa [VectorMeasure.etvDist_comm])
  refine ⟨U,hFinU,hU,?_⟩
  let a := (((f : ℕ) : ℂ)⁻¹)
  let R : Pos f 0 → Pos f 0 := referenceUV_reanchor o
  let W (N : ℕ) (k : Slots f 0) := treeLift L k (C N k)
  let V (k : Slots f 0) := treeLift L k (U k)
  have hW (N : ℕ) (k : Slots f 0) :
      VectorMeasure.etvDist (W N k) (V k) ≤ VectorMeasure.etvDist (C N k) (U k) := by
    let : IsFiniteMeasure (C N k).variation := hFinC N k
    let : IsFiniteMeasure (U k).variation := hFinU k
    let : IsFiniteMeasure (C N k - U k).variation :=
      isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
    have hAdd := treeLift_add_of_finiteVariation L k (C N k - U k) (U k)
    rw [sub_add_cancel, ← sub_eq_iff_eq_add] at hAdd
    change (W N k - V k).variation univ ≤ (C N k - U k).variation univ
    rw [hAdd]
    exact treeLift_variation_univ_le L k _
  have hBound (N : ℕ) : VectorMeasure.etvDist (lift (w N) r Fin.elim0 β o).plane
      (a • ∑ k, (V k).map R) ≤ ‖a‖ₑ * ∑ k, VectorMeasure.etvDist (C N k) (U k) := by
    have hEq : (lift (w N) r Fin.elim0 β o).plane = a • ∑ k, (W N k).map R := by
      simpa only [Nat.add_zero] using
        finiteWindowLift_plane_eq_lift_wrapped (w N) r hL Fin.elim0 β o
    rw [hEq, VectorMeasure.etvDist, ← smul_sub, VectorMeasure.variation_smul, Measure.smul_apply,
      ← Finset.sum_sub_distrib]
    apply mul_le_mul' le_rfl
    refine (VectorMeasure.variation_finsetSum_le _ _ Set.univ).trans ?_
    rw [Measure.finsetSum_apply]
    exact Finset.sum_le_sum fun k _ =>
      (etvDist_map_le_of_measurable R (referenceUV_reanchor_measurable o) (W N k) (V k)).trans (hW N k)
  have hSum : Tendsto (fun N => ∑ k, VectorMeasure.etvDist (C N k) (U k)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun k _ => hU k)
  have hMul := ENNReal.Tendsto.const_mul hSum (a := ‖a‖ₑ)
    (Or.inr (by rw [← ofReal_norm]; exact ENNReal.ofReal_ne_top))
  rw [mul_zero] at hMul
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hMul (fun _ => zero_le) hBound

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
