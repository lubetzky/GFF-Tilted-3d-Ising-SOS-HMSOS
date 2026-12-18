-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneTrimLabel
public import TiltedIsing.Impl.Reference.PositionKineticAtoms
public import TiltedIsing.Impl.Reference.C3QuarticSeedPhysicalUnits
import TiltedIsing.Impl.Reference.PositionContactSlopeReadout
import TiltedIsing.Impl.Reference.PositionHistoryContactLimit
import Mathlib.Tactic

/-! # Signed readout of a quadratic plane contact in sampled momentum units -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

private theorem planeLinePairing_axisTwo (P : GMT20Parameters) {s : ℝ} (hs : 0 < s)
    (t : ℝ) (y : ℝ × ℝ) :
    planeLinePairing P hs (referenceWickCenterMomentum (P.chart (0, t))) y =
      (Complex.I * ((s⁻¹ * t : ℝ) : ℂ)) * (y.2 : ℂ) := by
  rw [planeLinePairing_eq, planeSpectrumEquiv_apply, referenceWickAngularMomentum_center,
    P.chartInv_chart]
  simp [momentumPairing, Complex.ofReal_mul]
  ring

private theorem planeChart_axisTwo_neg (P : GMT20Parameters) (t : ℝ) :
    P.chart (0, -t) = -P.chart (0, t) := by
  ext <;> simp [GMT20Parameters.chart]

/-- The signed quadratic local polynomial of a plane label has the native
second-slope contact as its coefficient on the sampled second momentum axis.
The physical two-leg factor cancels the inverse position width. -/
theorem planeLabelLoc_secondSlope_eq_nativeContact
    (D : AdaptedInfraredCutoffData) (w : Fin 2)
    (β : Fin 2 → Bool × Bool) (dirs : Fin 2 → List (Fin 2))
    (U : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation]
    (hU : U.Integrable (fun x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ =>
      ((x (.inl 1) - x (.inl 0)).2 : ℂ)))
    (tr : NativePositionTrim 2 0 dirs) (t : ℝ) :
    let P := packet7C3Parameters D
    let a := jetQuadraticLabels w
    let chi := (planeColourOfLabel D (jetWhiteLabel w)).1
    let loc (p : ℝ × ℝ) := planeLabelLoc D (fun _ : Unit => 2) (fun _ => β)
      (fun _ => dirs) (fun _ => U) 2 () a (fun _ => p)
    (packet7C3SeedPhysicalFactor D 2 : ℂ) * (loc (P.chart (0, t)) - loc 0) =
      -(Complex.I * (P.sqrtDisc : ℂ) * (t : ℂ)) *
        nativePositionContactAmplitude (m := 0) tr nativePositionTrimGeometryP β 1 U
          (nativePositionKineticLabel chi 1) := by
  classical
  intro P a chi loc
  let c : ℂ := Complex.I * (((packet7InitialRadius D / 2)⁻¹ * t : ℝ) : ℂ)
  let γ := nativePositionLocalPairColors chi
  let sw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let p (v : ℝ) := referenceWickCenterMomentum (P.chart (0, v))
  let μ (v : ℝ) : Fin 2 ⊕ Fin 0 → ReferenceSamplingPlane :=
    Sum.elim (![p (-v), p v] : Fin 2 → ReferenceSamplingPlane) Fin.elim0
  let sgn := nativePositionQuadraticContactSign β γ
  let d (i k : Fin 2) := nativePositionQuadraticContactDirs (some (i, k))
  have hca : (fun i => planeColourOfLabel D (a i)) = γ ∘ sw := by
    funext i
    fin_cases i <;> simp [a, γ, chi, sw, jetQuadraticLabels, planeColourOfLabel_white,
      planeColourOfLabel_black, nativePositionLocalPairColors]
  have hcb : (fun i => planeColourOfLabel D (a (sw i))) = γ := by
    change (fun i => planeColourOfLabel D (a i)) ∘ sw = γ
    rw [hca]
    funext i
    simp [sw]
  have hperm (π : Equiv.Perm (Fin 2)) : π = 1 ∨ π = sw := by
    have hne : π 0 ≠ π 1 := π.injective.ne (by decide)
    generalize h₀ : π 0 = x at hne
    generalize h₁ : π 1 = y at hne
    fin_cases x <;> fin_cases y
    · exact (hne rfl).elim
    · left
      exact Equiv.ext (fun i => by fin_cases i <;> assumption)
    · right
      exact Equiv.ext (fun i => by fin_cases i <;> simpa [sw])
    · exact (hne rfl).elim
  have hγ : γ ≠ γ ∘ sw := by
    intro h
    have he := congrFun h 0
    simp [γ, sw, nativePositionLocalPairColors] at he
  have hloc (v : ℝ) :
      loc (P.chart (0, v)) =
        (if β = γ ∘ sw then planeTrimLocal P (planeHalf_pos D) dirs U (μ (-v)) else 0) -
        (if β = γ then planeTrimLocal P (planeHalf_pos D) dirs U (μ v) else 0) := by
    unfold loc planeLabelLoc
    simp only [Fin.cast_eq_self, dite_true]
    rw [show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, sw} by
      ext π; simpa [Finset.mem_insert, Finset.mem_singleton] using hperm π]
    have hne : (1 : Equiv.Perm (Fin 2)) ≠ sw := by
      intro he
      have hh := Equiv.congr_fun he 0
      simp [sw] at hh
    rw [Finset.sum_insert (by simpa only [Finset.mem_singleton] using hne), Finset.sum_singleton]
    have hp : planeRetainedMomenta a (fun _ => P.chart (0, v)) = μ (-v) := by
      funext i
      rcases i with i | i
      · fin_cases i <;>
          simp [planeRetainedMomenta, a, jetQuadraticLabels, μ, p, planeChart_axisTwo_neg]
      · exact i.elim0
    have hps : planeRetainedMomenta (fun i => a (sw i)) (fun _ => P.chart (0, v)) = μ v := by
      funext i
      rcases i with i | i
      · fin_cases i <;>
          simp [planeRetainedMomenta, a, sw, jetQuadraticLabels, μ, p, planeChart_axisTwo_neg]
      · exact i.elim0
    have hc₁ : (∀ i, planeColourOfLabel D (a i) = β i) ↔ β = γ ∘ sw := by
      rw [← funext_iff, hca, eq_comm]
    have hc₂ : (∀ i, planeColourOfLabel D (a (sw i)) = β i) ↔ β = γ := by
      rw [← funext_iff, hcb, eq_comm]
    simp only [Equiv.Perm.one_apply, hp, hps, hc₁, hc₂, Equiv.Perm.sign_one,
      Units.val_one, Int.cast_one, one_mul]
    have hs : (Equiv.Perm.sign sw : ℂ) = -1 := by simp [sw]
    rw [hs, neg_one_mul, ← sub_eq_add_neg]
  have hpzero : P.chart (0, 0) = 0 := by ext <;> simp [GMT20Parameters.chart]
  have hpair (v : ℝ) (y : ℝ × ℝ) :
      planeLinePairing P (planeHalf_pos D) (p v) y =
        (Complex.I * (((packet7InitialRadius D / 2)⁻¹ * v : ℝ) : ℂ)) * (y.2 : ℂ) :=
    planeLinePairing_axisTwo P (planeHalf_pos D) v y
  have hcontact :
      nativePositionContactAmplitude (m := 0) tr nativePositionTrimGeometryP β 1 U
        (nativePositionKineticLabel chi 1) =
      ((tr.contactAmplitudes nativePositionTrimGeometryP U).map
        fun (dl, k) => sgn dl (d 1 1) * k).sum := by
    unfold nativePositionContactAmplitude
    have hdeg : nativePositionLocalWordLabels.degree 0 (nativePositionKineticLabel chi 1) = 2 := rfl
    simp only [hdeg, dite_true, inv_one, one_pow, one_mul]
    rfl
  have hscale : (packet7C3SeedPhysicalFactor D 2 : ℂ) * c =
      Complex.I * (P.sqrtDisc : ℂ) * (t : ℂ) := by
    rw [packet7C3SeedPhysicalFactor_two, Complex.ofReal_mul]
    unfold c
    push_cast
    have hR : (packet7InitialRadius D : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by linarith [planeHalf_pos D])
    field_simp [hR]
    exact mul_comm _ _
  rw [← hscale, hcontact, ← hpzero, hloc, hloc]
  have hsign2 (k : Fin 2) :
      sgn (d 1 k) (d 1 1) = if k = 1 then if β = γ ∨ β = γ ∘ sw then 1 else 0 else 0 := by
    unfold sgn d
    rw [nativePositionQuadraticContactSign_second]
    have hord : nativePositionLocalColorIndex (γ 0) ≤ nativePositionLocalColorIndex (γ 1) := by
      change nativePositionLocalColorIndex (nativePositionLocalPairColors chi 0) ≤
        nativePositionLocalColorIndex (nativePositionLocalPairColors chi 1)
      exact (show ∀ c : Bool, nativePositionLocalColorIndex (nativePositionLocalPairColors c 0) ≤
        nativePositionLocalColorIndex (nativePositionLocalPairColors c 1) by decide) chi
    have hswap : (fun i => β (Equiv.swap 0 1 i)) = γ ↔ β = γ ∘ sw := by
      constructor <;> intro h <;> funext i
      · simpa [sw] using congrFun h (sw i)
      · simpa [sw] using congrFun h (sw i)
    simp [hord, hswap, eq_comm]
  have hsign1 (k : Fin 2) : sgn (d 0 k) (d 1 1) = -sgn (d 1 k) (d 1 1) :=
    nativePositionQuadraticContactSign_first β γ k (some (1, 1))
  cases tr with
  | keep h =>
    simp only [NativePositionTrim.contactAmplitudes, List.map_nil, List.sum_nil, mul_zero]
    have h' (v : ℝ) := planeTrimLocal_of_keep P (planeHalf_pos D) dirs U (μ v) (by omega)
    simp [h']
  | quadratic _ _ h =>
    have hLoc (v : ℝ) : planeTrimLocal P (planeHalf_pos D) dirs U (μ v) =
        U Set.univ + (Complex.I * (((packet7InitialRadius D / 2)⁻¹ * v : ℝ) : ℂ)) *
          nativePositionQuadraticSlopeContact nativePositionTrimGeometryP U 1 := by
      simp only [planeTrimLocal, h, Nat.reduceEqDiff, false_and, true_and, ite_false, ite_true]
      congr 1
      simp only [planeFirstMoment, Nat.one_lt_two, dite_true]
      change (∫ᵛ x, planeLinePairing P (planeHalf_pos D) (p v) (x (.inl 1) - x (.inl 0))
        ∂[ContinuousLinearMap.mul ℝ ℂ; U]) = _
      simp_rw [hpair]
      rw [referenceUV_pair_const_mul _ _ hU, nativePositionQuadraticSlopeContact_plane_eq]
      · rfl
      · exact hU
    have hnil := nativePositionQuadraticContactSign_nil_some β γ (1, 1)
    simp only [NativePositionTrim.contactAmplitudes, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, ← show d 1 0 = nativePositionQuadraticContactDirs (some (1, 0)) from rfl,
      ← show d 1 1 = nativePositionQuadraticContactDirs (some (1, 1)) from rfl, hsign2, hLoc]
    change sgn (nativePositionQuadraticContactDirs none) (d 1 1) = 0 at hnil
    rw [hnil]
    by_cases hb : β = γ <;> by_cases hs : β = γ ∘ sw <;>
      simp [hb, hs, hγ, Ne.symm hγ, c, Complex.ofReal_mul] <;> ring
  | slope _ _ h =>
    have hD : ∃ i k : Fin 2, dirs = d i k := by
      have hl : (dirs 0).length + (dirs 1).length = 1 := by
        simpa [ordinaryJetOrder, Fin.sum_univ_two] using h
      generalize h0 : dirs 0 = l0 at *
      generalize h1 : dirs 1 = l1 at *
      cases l0 <;> cases l1 <;> simp only [List.length_nil, List.length_cons] at hl
      · omega
      · rename_i k l
        have : l = [] := List.length_eq_zero_iff.mp (by omega)
        subst l
        exact ⟨1, k, by ext j; fin_cases j <;> simp [d, nativePositionQuadraticContactDirs, h0, h1]⟩
      · rename_i k l
        have : l = [] := List.length_eq_zero_iff.mp (by omega)
        subst l
        exact ⟨0, k, by ext j; fin_cases j <;> simp [d, nativePositionQuadraticContactDirs, h0, h1]⟩
      · omega
    obtain ⟨i, k, rfl⟩ := hD
    simp only [NativePositionTrim.contactAmplitudes, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, planeTrimLocal, h, Nat.reduceEqDiff, false_and, true_and, ite_false,
      ite_true, Fin.prod_univ_two]
    rw [nativePositionQuadraticContact_plane_eq, vectorMeasure_integral_one]
    fin_cases i <;> fin_cases k <;> by_cases hb : β = γ <;> by_cases hs : β = γ ∘ sw <;>
      simp [hb, hs, hγ, Ne.symm hγ, d, nativePositionQuadraticContactDirs, planeDerivFactor, planeUnit, μ,
        hsign1, hsign2, c, hpair, Complex.ofReal_mul] <;> ring
  | quartic hf _ _ => omega
  | marked _ hm _ => omega

end TiltedIsing.Impl.Reference.Packet7R1
