-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumTupleProjection
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionFixedHistory
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFieldChannel
import TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingMass
import Mathlib.Tactic

/-! # Sum vacuum histories jointly with the relative images -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

/-- At a fixed allocated vacuum history, integrate all nonroot tree
pivots and every source offset jointly. The first source recovers the
translation discarded by pinning a field. This gives an injection
into the outgoing allocation sum, with no count of independent source
images from a diameter estimate. -/
theorem allWord_vacuumHistory_weightedMass_le_of_childMasses
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ s Cint Cgram Cpoint : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) κ s Cint Cgram Cpoint)
    {r q n m : ℕ} (hn : n = 0) (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r+1)) (pivot : (i : Fin (r+1)) → Fin (a.words i).length)
    (owner : Fin (m+1) → Fin (r+1)) (T : RGTorusShape) (w : Fin (m+1) → CoefficientRgEdge)
    (K : (i : Fin (r+1)) → (Fin (a.words i).length → JetLeg) → (Fin (a.words i).length → Pt) →
      ({j : Fin (m+1) // owner j = i} → CoefficientRgEdge) → ℂ)
    (hK : ∀ i α x v (t : Pt), ‖K i α (fun j => x j + t)
      (fun j => ((v j).1 + selectedPatchFourierCoord t, (v j).2))‖ = ‖K i α x v‖)
    (weight : (Fin m → rgPeriodLattice T.basis) → ℝ) (hWeight₀ : ∀ γ, 0 ≤ weight γ)
    (hWeight : ∀ γ (t : Pt), weight γ ≤ Real.exp (κ * Real.sqrt (s * Metric.diam
      (Set.range fun j =>
        rgIntegerDisplacement (selectedPatchFourierCoord (vacuumLiftedSourceEdge T w γ j).1+t)))))
    (N : Fin (r+1) → ℝ) :
    let child (i : Fin (r+1))
        (y : {z : Fin (a.words i).length → JetLeg × Pt // (z (pivot i)).2 = 0} ×
          ({j : Fin (m+1) // owner j = i} → Pt)) :=
      let α := Prod.fst ∘ y.1.val
      let x := Prod.snd ∘ y.1.val
      let X := Set.range (rgIntegerDisplacement ∘ x) ∪ Set.range (rgIntegerDisplacement ∘ y.2)
      ‖(s : ℂ)^jetWordOrder α * K i α x
        (fun j => (selectedPatchFourierCoord (y.2 j), (w j.val).2))‖ *
        Real.exp (κ * Real.sqrt (s * Metric.diam X))
    (∀ i, Summable (child i) ∧ (∑' y, child i y) ≤ ((a.words i).length.factorial : ℝ) * N i) →
    let Γ := Fin m → rgPeriodLattice T.basis
    let mass (u : Γ × (Fin (q+q) → JetLeg × Pt)) :=
      weight u.1 * ‖correctionRetainedHistoryRow a g.value
          (fun i α x => K i α x (fun j => vacuumLiftedSourceEdge T w u.1 j.val))
          (fun j => (Fin.cast hn j).elim0) (fun j => (Fin.cast hn j).elim0) (u.2,h)‖
    Summable mass ∧ (∑' u, mass u) ≤
      (Cgram*s)^(q - h.1.val.toList.length) *
        (∏ _ : {i : Fin (r+1) // i ≠ root}, Cint * s) * (∏ i, N i) / (s^2)^r := by
  subst n
  intro child hChild Γ mass
  let L (i : Fin (r+1)) (α : Fin (a.words i).length → JetLeg) (x : Fin (a.words i).length → Pt)
      (v : {j : Fin (m+1) // owner j = i} → CoefficientRgEdge) :=
    (s : ℂ)^jetWordOrder α * K i α x v
  have hL (i) (α) (x) (v) (t : Pt) :
      ‖L i α (fun j => x j+t) (fun j => ((v j).1 + selectedPatchFourierCoord t, (v j).2))‖ =
        ‖L i α x v‖ := by simp only [L,norm_mul,hK]
  let F := ∏ i : Fin (r+1), ((a.words i).length.factorial : ℝ)
  let c := (s^2)^r
  have hF : 0 < F := Finset.prod_pos fun _ _ => by positivity
  have hc : 0 < c := by unfold c; positivity [G.scale_pos]
  have hFC : 0 < F*c := mul_pos hF hc
  let slot := (a.words root).get (pivot root)
  let Z := {z : Fin (q+q+0) → JetLeg × Pt // (z slot).2 = 0} × (Fin (m+1) → Pt)
  let rel (z : Z) :=
    let C := jetKernelOneStepCovariance (sourceRGRescaledPairing g s).value
      (fun j => z.1.val (Fin.castAdd 0 j))
    c * Real.exp (κ * Real.sqrt (s * Metric.diam (Set.range fun j => rgIntegerDisplacement (z.2 j)))) *
      ‖jetKernelOneStepInputProduct a
        (fun i α x => L i α x (fun j => (selectedPatchFourierCoord (z.2 j.val),(w j.val).2))) z.1.val *
        renormalizedVertexBBFChannel a C h.1.val h.2.val‖
  have hRel : Summable rel ∧ (∑' z, rel z) ≤
      (Cgram*s)^(q-h.1.val.toList.length) *
        (∏ _ : {i : Fin (r+1) // i ≠ root}, Cint*s) * (F * ∏ i, N i) := by
    rw [← Finset.prod_mul_distrib]
    simpa only [Set.range_eq_empty, Set.empty_union, L,c,rel,Function.comp_apply] using
      (jetKernelOneStep_outgoingAllocation_sum_le_of_childMasses G a h root pivot
        owner (Prod.snd ∘ w) L hL (fun i => ((a.words i).length.factorial : ℝ) * N i) hChild)
  let I := Γ × (Fin (q+q) → JetLeg × Pt)
  let v := vacuumLiftedSourceEdge T w
  let t (u : I) := -(u.2 slot).2
  let R (u : I) : Z :=
    (⟨fun j => ((u.2 j).1,(u.2 j).2+t u),add_neg_cancel _⟩,
      fun j => selectedPatchFourierCoord (v u.1 j).1+t u)
  have hreflect (x : Pt) : selectedPatchFourierCoord (selectedPatchFourierCoord x) = x := by
    ext <;> simp [selectedPatchFourierCoord]
  have hReflect : Function.Injective selectedPatchFourierCoord :=
    fun x y h => by simpa only [hreflect] using congrArg selectedPatchFourierCoord h
  have hR : Function.Injective R := by
    intro u u' he
    have h₀ := congrArg (fun z : Z => z.2 0) he
    change selectedPatchFourierCoord (v u.1 0).1 + t u =
      selectedPatchFourierCoord (v u'.1 0).1 + t u' at h₀
    simp only [v,vacuumLiftedSourceEdge,Fin.cons_zero,ZeroMemClass.coe_zero,add_zero] at h₀
    have ht : t u = t u' := add_left_cancel h₀
    refine Prod.ext (funext fun j => Subtype.ext ?_) (funext fun j => ?_)
    · have hj := congrArg (fun z : Z => z.2 j.succ) he
      change selectedPatchFourierCoord (v u.1 j.succ).1+t u =
        selectedPatchFourierCoord (v u'.1 j.succ).1+t u' at hj
      rw [ht] at hj
      have hpos := hReflect (add_right_cancel hj)
      simpa only [v,vacuumLiftedSourceEdge,Fin.cons_succ,add_right_inj] using hpos
    · have hj := congrArg (fun z : Z => z.1.val j) he
      change ((u.2 j).1,(u.2 j).2+t u) = ((u'.2 j).1,(u'.2 j).2+t u') at hj
      rw [ht] at hj
      have hj₁ : (u.2 j).1 = (u'.2 j).1 := (Prod.mk.inj hj).1
      have hj₂ : (u.2 j).2+t u' = (u'.2 j).2+t u' := (Prod.mk.inj hj).2
      exact Prod.ext hj₁ (add_right_cancel hj₂)
  have hN : ‖jetKernelOneStepDatumNormalization a‖ = F⁻¹ := by
    simpa only [F, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, norm_one,one_div] using
      jetKernelOneStep_datum_normalization_norm a (1 : ℂ)
  have hDom (u : I) : F*c*mass u ≤ rel (R u) := by
    let α : Fin 0 → JetLeg := Fin.elim0
    let x : Fin 0 → Pt := Fin.elim0
    let raw (i : Fin (r+1)) (α : Fin (a.words i).length → JetLeg) (x : Fin (a.words i).length → Pt) :=
      K i α x (fun j => (selectedPatchFourierCoord ((R u).2 j.val),(w j.val).2))
    let raw₀ (i : Fin (r+1)) (α : Fin (a.words i).length → JetLeg) (x : Fin (a.words i).length → Pt) :=
      K i α x (fun j => v u.1 j.val)
    have hraw (i) (α) (x) : ‖raw i α (fun j => x j+t u)‖ = ‖raw₀ i α x‖ := by
      have he (b : CoefficientRgEdge) :
          selectedPatchFourierCoord (selectedPatchFourierCoord b.1+t u) =
            b.1+selectedPatchFourierCoord (t u) := by
        ext <;> simp [selectedPatchFourierCoord,add_comm]
      have htyp (j : Fin (m+1)) : (v u.1 j).2 = (w j).2 := rfl
      simpa only [raw,raw₀,R,he,htyp] using hK i α x (fun j => v u.1 j.val) (t u)
    have ht := vacuumPlanarCorrectionHistory_norm_translate_of_children a g.value
      raw₀ raw (t u) (g.translate (t u)) hraw α x (u.2,h)
    let z := (R u).1.val
    have hOcc : jetKernelOneStepOccurrences z α (fun k => x k+t u) = z := by
      simpa only [jetKernelOneStepOccurrences,Fin.cast_eq_self,Function.comp_def] using
        Fin.append_right_nil z (fun i : Fin 0 => (α i,x i+t u)) rfl
    have hRes := sourceRGFieldChannel_norm_eq_rescaled g G.scale_pos a h z raw
    simp only [jetWordOrder,Finset.sum_of_isEmpty,pow_zero,one_mul] at hRes
    have hRes' :
        ‖jetKernelOneStepInputProduct a
            (fun i α x => L i α x (fun j => (selectedPatchFourierCoord ((R u).2 j.val),(w j.val).2))) z *
          renormalizedVertexBBFChannel a (jetKernelOneStepCovariance
            (sourceRGRescaledPairing g s).value (fun j => z (Fin.castAdd 0 j))) h.1.val h.2.val‖ =
        ‖jetKernelOneStepInputProduct a raw z *
          renormalizedVertexBBFChannel a (jetKernelOneStepCovariance g.value
            (fun j => z (Fin.castAdd 0 j))) h.1.val h.2.val‖ := by
      simpa only [L,raw,jetWordOrder] using hRes
    have hShift :
        ‖correctionRetainedHistoryRow a g.value raw₀ α x (u.2,h)‖ =
        F⁻¹ * ‖jetKernelOneStepInputProduct a raw z *
          renormalizedVertexBBFChannel a (jetKernelOneStepCovariance g.value
            (fun j => z (Fin.castAdd 0 j))) h.1.val h.2.val‖ := by
      rw [← ht]
      unfold correctionRetainedHistoryRow
      change ‖jetKernelOneStepDatumNormalization a *
        (jetKernelOneStepInputProduct a raw (jetKernelOneStepOccurrences z α (fun k => x k+t u)) *
          renormalizedVertexBBFChannel a (jetKernelOneStepCovariance g.value z) h.1.val h.2.val)‖ = _
      rw [hOcc,norm_mul,hN]
      simp only [Fin.castAdd_zero,Fin.cast_eq_self]
    unfold rel
    change F*c*(weight u.1 * ‖correctionRetainedHistoryRow a g.value raw₀ α x (u.2,h)‖) ≤ c * _ * _
    rw [hShift, hRes', show F*c*(weight u.1 * (F⁻¹ * ‖jetKernelOneStepInputProduct a raw z *
      renormalizedVertexBBFChannel a (jetKernelOneStepCovariance g.value
        (fun j => z (Fin.castAdd 0 j))) h.1.val h.2.val‖)) =
      c * weight u.1 * ‖jetKernelOneStepInputProduct a raw z *
        renormalizedVertexBBFChannel a (jetKernelOneStepCovariance g.value
        (fun j => z (Fin.castAdd 0 j))) h.1.val h.2.val‖ by field_simp]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hWeight u.1 (t u)) hc.le)
      (norm_nonneg _)
  have hPull := hRel.1.comp_injective hR
  have hS := hPull.of_nonneg_of_le
    (fun u => mul_nonneg hFC.le (mul_nonneg (hWeight₀ u.1) (norm_nonneg _))) hDom
  refine ⟨(summable_mul_left_iff hFC.ne').mp hS,?_⟩
  have hTotal := (hS.tsum_le_tsum hDom hPull).trans
    ((tsum_comp_le_tsum_of_inj hRel.1 (fun z => by unfold rel; positivity) hR).trans hRel.2)
  rw [tsum_mul_left] at hTotal
  apply (le_div_iff₀ hc).mpr
  apply le_of_mul_le_mul_left _ hF
  convert hTotal using 1 <;> ring

/-- The unweighted bound is obtained by using the constant image weight. -/
theorem allWord_vacuumHistory_mass_le_of_childMasses
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ s Cint Cgram Cpoint : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) κ s Cint Cgram Cpoint)
    {r q n m : ℕ} (hn : n = 0) (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r+1)) (pivot : (i : Fin (r+1)) → Fin (a.words i).length)
    (owner : Fin (m+1) → Fin (r+1)) (T : RGTorusShape) (w : Fin (m+1) → CoefficientRgEdge)
    (K : (i : Fin (r+1)) → (Fin (a.words i).length → JetLeg) → (Fin (a.words i).length → Pt) →
      ({j : Fin (m+1) // owner j = i} → CoefficientRgEdge) → ℂ)
    (hK : ∀ i α x v (t : Pt), ‖K i α (fun j => x j + t)
      (fun j => ((v j).1 + selectedPatchFourierCoord t, (v j).2))‖ = ‖K i α x v‖)
    (N : Fin (r+1) → ℝ) :
    let child (i : Fin (r+1))
        (y : {z : Fin (a.words i).length → JetLeg × Pt // (z (pivot i)).2 = 0} ×
          ({j : Fin (m+1) // owner j = i} → Pt)) :=
      let α := Prod.fst ∘ y.1.val
      let x := Prod.snd ∘ y.1.val
      let X := Set.range (rgIntegerDisplacement ∘ x) ∪ Set.range (rgIntegerDisplacement ∘ y.2)
      ‖(s : ℂ)^jetWordOrder α * K i α x
        (fun j => (selectedPatchFourierCoord (y.2 j), (w j.val).2))‖ *
        Real.exp (κ * Real.sqrt (s * Metric.diam X))
    (∀ i, Summable (child i) ∧ (∑' y, child i y) ≤ ((a.words i).length.factorial : ℝ) * N i) →
    let Γ := Fin m → rgPeriodLattice T.basis
    let mass (u : Γ × (Fin (q+q) → JetLeg × Pt)) :=
      ‖correctionRetainedHistoryRow a g.value
          (fun i α x => K i α x (fun j => vacuumLiftedSourceEdge T w u.1 j.val))
          (fun j => (Fin.cast hn j).elim0) (fun j => (Fin.cast hn j).elim0) (u.2,h)‖
    Summable mass ∧ (∑' u, mass u) ≤
      (Cgram*s)^(q - h.1.val.toList.length) *
        (∏ _ : {i : Fin (r+1) // i ≠ root}, Cint * s) * (∏ i, N i) / (s^2)^r := by
  intro child hChild
  simpa only [one_mul] using
    allWord_vacuumHistory_weightedMass_le_of_childMasses G hn a h root pivot owner T w K hK
      (fun _ => 1) (fun _ => zero_le_one)
      (fun _ _ => Real.one_le_exp (mul_nonneg G.kappa_nonneg (Real.sqrt_nonneg _))) N hChild

end TiltedIsing.Impl.RG.Packet3

