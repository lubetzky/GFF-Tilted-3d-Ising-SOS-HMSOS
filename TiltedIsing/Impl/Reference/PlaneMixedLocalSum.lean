-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneDifferentiatedSlopeSum
public import TiltedIsing.Impl.RG.CoefficientRgReferenceDirectionalSlope
import Mathlib.Tactic

/-! # The local quadratic sum for mixed retained derivative orders -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The signed sum of the local quadratic terms uses the spatial first moment
on the undifferentiated labels and the derivative multiplier on the remaining
labels. The common symbol is required only in a neighborhood of zero. -/
theorem planeLabelLoc_hasSum_of_mixed_symbolLine
    (D : AdaptedInfraredCutoffData) {I : Type*} [Countable I]
    (col : I → Fin 2 → Bool × Bool) (dirs : I → Fin 2 → List (Fin 2))
    (U : I → VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ l, IsFiniteMeasure (U l).variation]
    (hneut : ∀ l, PlaneFlavourNeutral D (col l))
    (β : Fin 2 → Fin 4) (u : Fin 2 → ℝ × ℝ)
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p β u i = 0)
    {κ ρ s r R : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hr : 0 < r)
    (hR : 0 ≤ R) (hu : ∀ i, momentumNorm (D.A (u i)) ≤ R)
    (hmass : nativeJetPlaneFamilyMass (m := 0) (fun _ : I => 2) κ ρ s r dirs U < ⊤)
    (hsize : PlaneLabelSizeData D (fun _ : I => 2) dirs U R)
    (F : ℝ → ℂ) (d : ℂ) (hF : HasDerivAt F d 0)
    (hseries : ∀ᶠ t : ℝ in 𝓝 0, HasSum (fun l =>
      planeLabelTerm D (fun _ : I => 2) col dirs U 2 l β (fun i => t • u i)) (F t)) :
    HasSum (fun l => planeLabelLoc D (fun _ : I => 2) col dirs U 2 l β u) (F 0 + d) := by
  classical
  let Z : Set I := {l | dirs l = fun _ => []}
  let Z₁ : Set I := Zᶜ
  let col₀ (l : Z) := col l.val
  let U₀ (l : Z) := U l.val
  let col₁ (l : Z₁) := col l.val
  let dirs₁ (l : Z₁) := dirs l.val
  let U₁ (l : Z₁) := U l.val
  have hmass₀ : nativeJetPlaneFamilyMass (m := 0) (fun _ : Z => 2) κ ρ s r
      (fun _ _ => []) U₀ < ⊤ := by
    apply lt_of_le_of_lt _ hmass
    let price (l : I) := ENNReal.ofReal
        (ρ^2 * (Real.sqrt s)^2 * s^(ordinaryJetOrder (dirs l) + 0) / s^2) *
      ∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂(U l).variation
    change _ ≤ ∑' l, price l
    calc
      _ = ∑' l : Z, price l.val := by
        apply tsum_congr
        intro l
        unfold price
        rw [show dirs l.val = (fun _ => []) from l.property]
      _ ≤ _ := ENNReal.summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
        (fun _ _ => zero_le) (fun _ => le_rfl) ENNReal.summable
  have hsize₁ : PlaneLabelSizeData D (fun _ : Z₁ => 2) dirs₁ U₁ R := by
    exact ⟨fun l => hsize.1 l.val, fun n => (hsize.2 n).comp_injective Subtype.val_injective⟩
  have hpos (l : Z₁) : 0 < ordinaryJetOrder (dirs₁ l) := by
    by_contra! h
    apply (show dirs l.val ≠ (fun _ => []) from l.property)
    funext i
    apply List.length_eq_zero_iff.mp
    exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum
      (f := fun k => (dirs₁ l k).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h)
  let f (l : I) (t : ℝ) := planeLabelTerm D (fun _ : I => 2) col dirs U 2 l β
    (fun i => t • u i)
  let df (l : Z) := planeLabelTermQuadraticDerivative D col₀ U₀ l β u
  let loc (l : I) := planeLabelLoc D (fun _ : I => 2) col dirs U 2 l β u
  obtain ⟨M, hM, hEnv⟩ := planeLabelTermDerivativeEnvelope_of_planeMass D col₀ U₀
    (fun l => hneut l.val) β u hcons R κ ρ s r hR hκ hρ hs hr hu hmass₀
  have hf₀ (l : Z) (t : ℝ) : HasDerivAt (f l.val) (df l t) t := by
    have he : dirs l.val = (fun _ => []) := l.property
    simpa [f, df, col₀, U₀, planeLabelTerm, he] using (hEnv l t).1
  have hsum0 := hseries.self_of_nhds
  have hValue₀ : Summable (fun l : Z => f l.val 0) :=
    hsum0.summable.comp_injective Subtype.val_injective
  have hDeriv₀ := hasDerivAt_tsum hM hf₀ (fun l t => (hEnv l t).2) hValue₀ 0
  obtain ⟨hLoc₁, hDeriv₁⟩ :=
    hasDerivAt_planeDifferentiatedLabel_sum D col₁ dirs₁ U₁ hpos β u hR hu hsize₁
  change Summable (fun l : Z₁ => loc l.val) at hLoc₁
  change HasDerivAt (fun t => ∑' l : Z₁, f l.val t) (∑' l : Z₁, loc l.val) 0 at hDeriv₁
  have hsplit : (fun t => (∑' l : Z, f l.val t) + ∑' l : Z₁, f l.val t) =ᶠ[𝓝 0] F := by
    filter_upwards [hseries] with t ht
    exact (ht.summable.tsum_subtype_add_tsum_subtype_compl Z).trans ht.tsum_eq
  have hd := ((hDeriv₀.add hDeriv₁).congr_of_eventuallyEq hsplit.symm).unique hF
  have hdfSum : Summable (fun l : Z => df l 0) :=
    hM.of_norm_bounded (fun l => (hEnv l 0).2)
  have hValue₁ (l : Z₁) : f l.val 0 = 0 := by
    have hh := norm_planeLabelTerm_le D (fun _ : I => 2) col dirs U 2 l.val β
      (fun _ => 0) (R := 0) le_rfl (fun _ => by simp [momentumNorm])
    have hn : (∑ x, (dirs l.val x).length) ≠ 0 := (hpos l).ne'
    simp only [ite_true, mul_zero, zero_pow hn, zero_mul, norm_le_zero_iff] at hh
    simpa [f] using hh
  have hval : (∑' l : Z, f l.val 0) = F 0 := by
    have h := hsplit.self_of_nhds
    change (∑' l : Z, f l.val 0) + (∑' l : Z₁, f l.val 0) = F 0 at h
    simpa [hValue₁] using h
  have hLoc₀ : HasSum (fun l : Z => loc l.val) ((∑' l : Z, f l.val 0) + ∑' l : Z, df l 0) := by
    apply (hValue₀.hasSum.add hdfSum.hasSum).congr_fun
    intro l
    have he : dirs l.val = (fun _ => []) := l.property
    simpa [f, loc, df, col₀, U₀, planeLabelTerm, planeLabelLoc, he] using
      (planeLabelTerm_zero_add_derivative_eq_planeLabelLoc D col₀ U₀
        (fun l => hneut l.val) β u hcons l).symm
  let e := Equiv.Set.sumCompl Z
  have hAll : HasSum (fun l : Z ⊕ Z₁ => loc (e l))
      (((∑' l : Z, f l.val 0) + ∑' l : Z, df l 0) + ∑' l : Z₁, loc l.val) := by
    exact HasSum.sum (f := fun l : Z ⊕ Z₁ => loc (e l)) hLoc₀ hLoc₁.hasSum
  have h : HasSum loc
      (((∑' l : Z, f l.val 0) + ∑' l : Z, df l 0) + ∑' l : Z₁, loc l.val) :=
    e.hasSum_iff.mp hAll
  rw [hval, add_assoc, hd] at h
  exact h

/-- The weighted mixed quadratic readout is the local symbol of the same
kernel whose untrimmed symbol the labels represent near zero momentum. -/
theorem planeLabelLoc_weighted_hasSum_localize_of_mixed
    (D : AdaptedInfraredCutoffData) {I : Type*} [Countable I]
    (col : I → Fin 2 → Bool × Bool) (dirs : I → Fin 2 → List (Fin 2))
    (U : I → VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ l, IsFiniteMeasure (U l).variation]
    (hneut : ∀ l, PlaneFlavourNeutral D (col l))
    (w : Fin 2) (q : ℝ × ℝ)
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p (jetQuadraticLabels w) (fun _ => q) i = 0)
    {κ ρ s r R : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hr : 0 < r)
    (hR : 0 ≤ R) (hu : momentumNorm (D.A q) ≤ R)
    (hmass : nativeJetPlaneFamilyMass (m := 0) (fun _ : I => 2) κ ρ s r dirs U < ⊤)
    (hsize : PlaneLabelSizeData D (fun _ : I => 2) dirs U R)
    (c : ℂ) (hc : c ≠ 0) (K : JetKernel D.shell.p) (j : ℕ)
    (hInv : PlaneLeafSymbolInv D (fun _ : I => 2) col dirs U j (fun _ => c) K)
    (hregion : ∀ᶠ t : ℝ in 𝓝 0,
      momentumNorm (D.A (t • q)) < 2 * infraredScale D.shell j)
    (hconsRay : ∀ t : ℝ, ∑ i, infraredPhysicalMomenta D.shell.p (jetQuadraticLabels w)
      (fun _ => t • q) i = 0)
    {κK ρK sK : ℝ} (hK : K.FiniteAt κK ρK sK)
    (hκK : 0 < κK) (hρK : 0 < ρK) (hsK : 0 < sK) :
    HasSum (fun l => c * planeLabelLoc D (fun _ : I => 2) col dirs U 2 l
      (jetQuadraticLabels w) (fun _ => q))
      ((JetKernel.localize D.shell.p sK (K.localReadout sK)).symbol 1
        (jetQuadraticLabels w) (fun _ => q)) := by
  let α := jetQuadraticLabels w
  let f (t : ℝ) := K.symbol 1 α (fun _ => t • q)
  let a := (q.1 : ℂ) * (K.localReadout sK).slope w 0 +
    (q.2 : ℂ) * (K.localReadout sK).slope w 1
  have hd := K.symbolLine_hasDerivAt_zero 1 α (fun _ => q)
    (fun m => hK.pinned_summable hκK.le hρK hsK 0 (fun i => (α i, m i)))
    (fun m => hK.fourier_moment_summable hκK hρK hsK 0 (fun i => (α i, m i)) (fun _ => q))
  have ha : deriv f 0 = a := hK.quadratic_symbolLine_deriv_eq_slope hκK hρK hsK w q
  have hf : HasDerivAt f a 0 := ha ▸ hd.differentiableAt.hasDerivAt
  have hseries : ∀ᶠ t : ℝ in 𝓝 0, HasSum (fun l =>
      planeLabelTerm D (fun _ : I => 2) col dirs U 2 l α (fun _ => t • q)) (c⁻¹ * f t) := by
    filter_upwards [hregion] with t ht
    apply ((hInv 0 α (fun _ => t • q) (fun _ => ht) (hconsRay t)).mul_left c⁻¹).congr_fun
    intro l
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  have h := (planeLabelLoc_hasSum_of_mixed_symbolLine D col dirs U hneut α
    (fun _ => q) hcons hκ hρ hs hr hR (fun _ => hu) hmass hsize (fun t => c⁻¹ * f t)
    (c⁻¹ * a) (hf.const_mul c⁻¹) hseries).mul_left c
  have hread : c * (c⁻¹ * f 0 + c⁻¹ * a) =
      (JetKernel.localize D.shell.p sK (K.localReadout sK)).symbol 1 α (fun _ => q) := by
    rw [← mul_add, ← mul_assoc, mul_inv_cancel₀ hc, one_mul,
      JetKernel.localize_quadratic_symbol, Fin.sum_univ_two]
    simp only [a, f, zero_smul, JetKernel.localReadout]
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hsK.ne')]
    simp [jetMomentumCoordinate, α]
    ac_rfl
  rwa [hread] at h

end TiltedIsing.Impl.Reference.Packet7R1
