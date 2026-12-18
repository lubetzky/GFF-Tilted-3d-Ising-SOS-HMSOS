-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneQuadraticRayReadout
import all TiltedIsing.Impl.Reference.PlaneQuadraticRayReadout
import all TiltedIsing.Impl.RG.CoefficientRgReferenceCanonicalTrimScaling
import TiltedIsing.Impl.Reference.PlaneTrimLabel
import Mathlib.Tactic

/-! # Local plane kinetic readout from the quadratic momentum ray -/

public section

open MeasureTheory Filter
open scoped BigOperators Topology ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG

private theorem canonicalQuadraticTaylor {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (hNeutral : K.ReferenceFlavorNeutral) {κ ρ s : ℝ} (hK : K.FiniteAt κ ρ s)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (α : Fin 2 → Fin 4) (q : Fin 2 → ℝ × ℝ)
    (hcons : ∑ i, infraredPhysicalMomenta p α q i = 0) :
    ∃ d : ℂ, HasDerivAt (fun t : ℝ => K.symbol 1 α (fun i => t • q i)) d 0 ∧
      K.symbol 1 α (fun i => (0 : ℝ) • q i) + d =
        (JetKernel.localize p s (K.localReadout s)).symbol 1 α q := by
  let L := JetKernel.localize p s (K.localReadout s)
  by_cases hn : ∑ i, referenceFlavorCharge (α i) = 0
  · obtain ⟨w, π, rfl⟩ := referenceQuadraticLabels_cases α hn
    let β := jetQuadraticLabels w
    let u := q ∘ π.symm
    have hu : u ∘ π = q := by simp [u, Function.comp_assoc]
    have hsum : ∑ i, infraredPhysicalMomenta p β u i = 0 := by
      rw [← Equiv.sum_comp π (infraredPhysicalMomenta p β u)]
      simpa only [infraredPhysicalMomenta, Function.comp_apply, u, Equiv.symm_apply_apply] using hcons
    have hconstant := referenceQuadraticMomenta_eq w u hsum
    let v := u 0
    have hq : q = fun _ => v := by rw [← hu, hconstant]; rfl
    rw [hq]
    let a := (v.1 : ℂ) * (K.localReadout s).slope w 0 +
      (v.2 : ℂ) * (K.localReadout s).slope w 1
    have hrecip (x : ℝ × ℝ) : InfraredReciprocalMomentum
        (jetWordMomentum p (fun i => (β i, JetMultiIndex.zero)) +
          jetQuasiMomentum β (fun _ => x)) := by
      rw [← jetPhysicalMomentum_sum]
      have hh : ∑ i, infraredPhysicalMomenta p β (fun _ => x) i = 0 := by
        fin_cases w <;>
          simp [β, Fin.sum_univ_two, infraredPhysicalMomenta, infraredSignedMomentum,
            jetQuadraticLabels, jetBlackLabel, jetWhiteLabel, infraredLabelFlavor] <;> rfl
      rw [hh]
      exact ⟨0, 0, by ext <;> simp⟩
    have hperm (J : JetKernel p) (x : ℝ × ℝ) :
        J.symbol 1 (β ∘ π) (fun _ => x) =
          (Equiv.Perm.sign π : ℂ) * J.symbol 1 β (fun _ => x) :=
      J.symbol_permute 1 β (fun _ => x) (hrecip x) π
    have hd := K.symbolLine_hasDerivAt_zero 1 β (fun _ => v)
      (fun m => hK.pinned_summable hκ.le hρ hs 0 (fun i => (β i, m i)))
      (fun m => hK.fourier_moment_summable hκ hρ hs 0 (fun i => (β i, m i)) (fun _ => v))
    have ha : deriv (fun t : ℝ => K.symbol 1 β (fun _ => t • v)) 0 = a :=
      hK.quadratic_symbolLine_deriv_eq_slope hκ hρ hs w v
    have hf : HasDerivAt (fun t : ℝ => K.symbol 1 β (fun _ => t • v)) a 0 :=
      ha ▸ hd.differentiableAt.hasDerivAt
    have hlocal : K.symbol 1 β (fun _ => 0) + a = L.symbol 1 β (fun _ => v) := by
      rw [show β = jetQuadraticLabels w from rfl, JetKernel.localize_quadratic_symbol,
        Fin.sum_univ_two]
      simp only [a, JetKernel.localReadout]
      rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hs.ne')]
      simp [jetMomentumCoordinate]
      ac_rfl
    refine ⟨(Equiv.Perm.sign π : ℂ) * a, ?_, ?_⟩
    · exact (hf.const_mul _).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => hperm K (t • v))
    · change K.symbol 1 (β ∘ π) (fun _ => (0 : ℝ) • v) + _ =
        L.symbol 1 (β ∘ π) (fun _ => v)
      rw [zero_smul, hperm K, hperm L, ← mul_add, hlocal]
  · have hzero (t : ℝ) : K.symbol 1 α (fun i => t • q i) = 0 :=
      hNeutral.symbol_eq_zero α _ hn
    have hL : L.ReferenceFlavorNeutral := JetKernel.localize_referenceFlavorNeutral _ _ _
    refine ⟨0, (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => hzero t), ?_⟩
    rw [hzero, zero_add, hL.symbol_eq_zero α q hn]

/-- The degree-two local sum of a full plane expansion is the quadratic local symbol
of its canonical kernel. The restriction drops other degrees and charged zero rows. -/
theorem planeLabelLoc_weighted_hasSum_localize_of_conserved_quadraticRay
    (D : AdaptedInfraredCutoffData) {I : Type*} [Countable I]
    (deg : I → ℕ) (col : ∀ l, Fin (deg l) → Bool × Bool)
    (dirs : ∀ l, Fin (deg l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (deg l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hneut : ∀ l, PlaneFlavourNeutral D (col l) ∨ U l = 0)
    (α : Fin 2 → Fin 4) (q : Fin 2 → ℝ × ℝ)
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p α q i = 0)
    {κ ρ s r R : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hr : 0 < r)
    (hR : 0 ≤ R) (hu : ∀ i, momentumNorm (D.A (q i)) ≤ R)
    (hmass : nativeJetPlaneFamilyMass (m := 0) deg κ ρ s r dirs U < ⊤)
    (hsize : PlaneLabelSizeData D deg dirs U R)
    (c : ℂ) (hc : c ≠ 0) (K : JetKernel D.shell.p)
    (hRay : ∀ᶠ t : ℝ in 𝓝 0, HasSum (fun l =>
      c * planeLabelTerm D deg col dirs U 2 l α
        (fun i => t • q i)) (K.symbol 1 α (fun i => t • q i)))
    (hNeutralK : K.ReferenceFlavorNeutral) {κK ρK sK : ℝ} (hK : K.FiniteAt κK ρK sK)
    (hκK : 0 < κK) (hρK : 0 < ρK) (hsK : 0 < sK) :
    HasSum (fun l => c * planeLabelLoc D deg col dirs U 2 l
      α q)
      ((JetKernel.localize D.shell.p sK (K.localReadout sK)).symbol 1
        α q) := by
  classical
  let S : Set I := {l | deg l = 2 ∧ PlaneFlavourNeutral D (col l)}
  let col₂ (l : S) : Fin 2 → Bool × Bool := l.2.1 ▸ col l.1
  let dirs₂ (l : S) : Fin 2 → List (Fin 2) := l.2.1 ▸ dirs l.1
  let U₂ (l : S) : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ := l.2.1 ▸ U l.1
  have hCast (l : S) (p : Fin 2 → ℝ × ℝ) :=
    quadraticLabel_cast D l.2.1 (col l.1) (dirs l.1) (U l.1) κ ρ s r R α p
  let (l : S) : IsFiniteMeasure (U₂ l).variation := ((hCast l q).2.1).mpr (hsize.1 l)
  have hNeutral₂ (l : S) : PlaneFlavourNeutral D (col₂ l) := (hCast l q).1.mpr l.2.2
  have hMass₂ : nativeJetPlaneFamilyMass (m := 0) (fun _ : S => 2) κ ρ s r dirs₂ U₂ < ⊤ := by
    unfold nativeJetPlaneFamilyMass at hmass ⊢
    refine (le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective
      (f := (Subtype.val : S → I)) Subtype.val_injective _)).trans_lt hmass
    exact ENNReal.tsum_le_tsum fun l => (hCast l q).2.2.2.1.le
  have hSize₂ : PlaneLabelSizeData D (fun _ : S => 2) dirs₂ U₂ R := by
    refine ⟨fun l => inferInstance, fun N => ?_⟩
    by_cases hN : 2 = N
    · subst N
      have hinj : Function.Injective (Subtype.val : S → I) := Subtype.val_injective
      refine ((hsize.2 2).comp_injective hinj).congr ?_
      intro l
      simpa only [Function.comp_apply, l.2.1, ite_true] using
        ((hCast l q).2.2.1).symm
    · simp only [hN, ite_false]
      exact summable_zero
  have hSupportTerm (p : Fin 2 → ℝ × ℝ) :
      Function.support (fun l => c * planeLabelTerm D deg col dirs U 2 l α p) ⊆ S := by
    intro l hl
    by_contra hn
    apply hl
    by_cases hd : deg l = 2
    · have hz : U l = 0 := (hneut l).resolve_left (fun h => hn ⟨hd, h⟩)
      simp [planeLabelTerm_of_zero D deg col dirs U 2 l hz]
    · simp [planeLabelTerm, hd]
  have hRay₂ : ∀ᶠ t : ℝ in 𝓝 0, HasSum (fun l =>
      c * planeLabelTerm D (fun _ : S => 2) col₂ dirs₂ U₂ 2 l α (fun i => t • q i))
      (K.symbol 1 α (fun i => t • q i)) := by
    filter_upwards [hRay] with t ht
    exact ((hasSum_subtype_iff_of_support_subset (hSupportTerm (fun i => t • q i))).mpr ht).congr_fun
      (fun l => congrArg (c * ·) ((hCast l (fun i => t • q i)).2.2.2.2.1))
  have hseries : ∀ᶠ t : ℝ in 𝓝 0, HasSum (fun l =>
      planeLabelTerm D (fun _ : S => 2) col₂ dirs₂ U₂ 2 l α (fun i => t • q i))
      (c⁻¹ * K.symbol 1 α (fun i => t • q i)) := by
    filter_upwards [hRay₂] with t ht
    exact (ht.mul_left c⁻¹).congr_fun fun l => by
      rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  obtain ⟨d, hd, hread⟩ := canonicalQuadraticTaylor K hNeutralK hK hκK hρK hsK α q hcons
  have hLocal := (planeLabelLoc_hasSum_of_mixed_symbolLine D col₂ dirs₂ U₂ hNeutral₂
    α q hcons hκ hρ hs hr hR hu hMass₂ hSize₂ (fun t => c⁻¹ * K.symbol 1 α (fun i => t • q i))
    (c⁻¹ * d) (hd.const_mul c⁻¹) hseries).mul_left c
  rw [← mul_add, ← mul_assoc, mul_inv_cancel₀ hc, one_mul, hread] at hLocal
  have hSupportLoc :
      Function.support (fun l => c * planeLabelLoc D deg col dirs U 2 l α q) ⊆ S := by
    intro l hl
    by_contra hn
    apply hl
    by_cases hd : deg l = 2
    · have hz : U l = 0 := (hneut l).resolve_left (fun h => hn ⟨hd, h⟩)
      simp [planeLabelLoc_of_zero D deg col dirs U 2 l hz]
    · simp [planeLabelLoc, hd]
  apply (hasSum_subtype_iff_of_support_subset hSupportLoc).mp
  exact hLocal.congr_fun (fun l => congrArg (c * ·) ((hCast l q).2.2.2.2.2.symm))

end TiltedIsing.Impl.Reference.Packet7R1
